# linear_complexity.py: checks for Remarks 30 and 31 of long/hp17-long.pdf (needs numpy).
# usage: python linear_complexity.py WORDSDIR
# 1. For real one-wildcard upcycles u (length N = a^(n-1)): the lift s(i + tN) = u_i at letters,
#    = t at wildcards, is a span-n de Bruijn sequence, and s(i+N) - s(i) is the indicator of the
#    wildcard residue class mod n.
# 2. Linear complexity over F_p (Berlekamp-Massey on two periods) of sequences of that shape:
#    period p^n, s(i+N) - s(i) = [i = r mod n], n a power of p. Expected: exactly p^(n-1) + n.
#    The sequences need not be de Bruijn (random letters), since the claim does not use it.
import sys, random, time
import numpy as np

def bm(s, p):
    n = len(s)
    s = np.array(s, dtype=np.int64)
    C = np.zeros(2 * n + 4, dtype=np.int64); C[0] = 1
    B = np.zeros(2 * n + 4, dtype=np.int64); B[0] = 1
    L, m, b = 0, 1, 1
    for i in range(n):
        d = int((s[i] + (C[1:L + 1] * s[i - L:i][::-1]).sum()) % p) if L > 0 else int(s[i] % p)
        if d == 0:
            m += 1
            continue
        coef = (d * pow(b, p - 2, p)) % p
        if 2 * L <= i:
            T = C.copy()
            C[m:m + L + 2] = (C[m:m + L + 2] - coef * B[:L + 2]) % p
            L, B, b, m = i + 1 - L, T, d, 1
        else:
            C[m:m + L + 2] = (C[m:m + L + 2] - coef * B[:L + 2]) % p
            m += 1
    return L

def lift(u, a):
    N = len(u)
    return [(u[i] if u[i] >= 0 else t) for t in range(a) for i in range(N)]

def load(path):
    return [(-1 if ch == '*' else int(ch)) for ch in open(path).read() if ch == '*' or ch.isdigit()]

def main():
    t0 = time.time()
    w = sys.argv[1]
    bad = []
    for path, n, a in ((w + "/control_4_2_1.txt", 4, 2), (w + "/control_8_2_1.txt", 8, 2),
                       (w + "/control_4_4_1.txt", 4, 4), (w + "/control_4_6_1.txt", 4, 6)):
        u = load(path)
        N = len(u)
        s = lift(u, a)
        P = len(s)
        wins = set(tuple(s[(i + j) % P] for j in range(n)) for i in range(P))
        diff = [(s[(i + N) % P] - s[i]) % a for i in range(P)]
        star = [1 if u[i % N] < 0 else 0 for i in range(P)]
        msg = f"{path.split('/')[-1]}: N={N} period={P} distinct windows={len(wins)} of {a ** n} " \
              f"de Bruijn={len(wins) == a ** n == P} shift-difference is the wildcard indicator={diff == star}"
        if not (len(wins) == a ** n == P and diff == star):
            bad.append(path.split('/')[-1])
        if a == 2:
            lc2 = bm(s + s, 2)
            msg += f" LC over F_2={lc2} expected {N + n}"
            if lc2 != N + n:
                bad.append(path.split('/')[-1] + " LC")
        print(msg)
    random.seed(14)
    for p, n, reps in ((2, 4, 20), (2, 8, 5), (2, 16, 1), (3, 3, 20), (3, 9, 2), (5, 5, 3), (7, 7, 0)):
        N = p ** (n - 1)
        for _ in range(reps):
            r = random.randrange(n)
            u = [(-1 if i % n == r else random.randrange(p)) for i in range(N)]
            c = random.randrange(p)
            s = [(u[i] if u[i] >= 0 else (t + c) % p) for t in range(p) for i in range(N)]
            lc = bm(s + s, p)
            print(f"p={p} n={n} random shape r={r}: LC={lc} expected {N + n} ok={lc == N + n}")
            if lc != N + n:
                bad.append(f"random p={p} n={n}")
            if time.time() - t0 > 600:
                print("linear_complexity: FAIL (timeout)"); return 1
    # sequences with a general n-periodic shift difference d: LC = N + n - ord_(x-1)(d)
    for p, n in ((3, 3), (5, 5)):
        N = p ** (n - 1)
        for dvec in ([1] * n, [1, p - 1] + [0] * (n - 2), [1, 1] + [0] * (n - 2)):
            base = [random.randrange(p) for _ in range(N)]
            s = [(base[i] + t * dvec[i % n]) % p for t in range(p) for i in range(N)]
            lc = bm(s + s, p)
            print(f"p={p} n={n} shift difference {dvec}: LC={lc} (N+n={N + n}, sum of d mod p={sum(dvec) % p})")
            if sum(dvec) % p != 0 and lc != N + n:
                bad.append(f"difference {dvec}")
    print(f"done {time.time() - t0:.1f}s")
    if bad:
        print("linear_complexity: FAIL (" + ", ".join(bad) + ")"); return 1
    print("linear_complexity: PASS (lifts of 4 one-wildcard upcycles are de Bruijn with the stated shift difference; "
          "LC = N+n in every case with nonzero difference sum, e.g. 12, 136, and 630 over F_5 for 11000)")
    return 0

sys.exit(main())
