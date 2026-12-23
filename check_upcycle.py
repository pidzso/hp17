# check_upcycle.py: direct check of the upcycle definition, standard library only.
# usage: python check_upcycle.py FILE n a [--he]
# Reads a cyclic word over digits 0..a-1 and '*'. Checks from the definition:
#  - every length-n window (cyclic) has the same number d of wildcards;
#  - the wildcard set is invariant under the shift by n (and reports its least period);
#  - every word of Z_a^n is covered by exactly one window (full count array of size a^n).
# With --he (binary, n = 4d): tests whether the windows belong to the column-parity window family
# of He (Zenodo 25147450, Section 4.1) taken at a = 2.
import sys, itertools

def load(path):
    s = open(path).read()
    return [(-1 if ch == '*' else int(ch)) for ch in s if ch == '*' or ch.isdigit()]

def main():
    path, n, a = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    u = load(path)
    L = len(u)
    assert all(x < a for x in u), "letter outside alphabet"
    letters = sorted(set(x for x in u if x >= 0))
    stars = [i for i in range(L) if u[i] < 0]
    ds = set(sum(1 for j in range(n) if u[(i + j) % L] < 0) for i in range(L))
    sset = set(stars)
    shift_inv = all(((i + n) % L) in sset for i in stars)
    per = min(p for p in range(1, L + 1) if L % p == 0 and all(((i + p) % L) in sset for i in stars))
    print(f"file={path} L={L} n={n} a={a} letters={letters} wildcards={len(stars)} "
          f"wildcards-per-window={sorted(ds)} invariant-under-shift-n={shift_inv} least-period={per} "
          f"residues={sorted(set(i % per for i in stars))}")
    if len(ds) != 1:
        print("check_upcycle: FAIL (number of wildcards per window is not constant)"); return 1
    d = ds.pop()
    print(f"d={d} a^(n-d)={a ** (n - d)} L==a^(n-d): {L == a ** (n - d)}  n|L: {L % n == 0}")
    cnt = bytearray(a ** n)
    over = 0
    for i in range(L):
        win = [u[(i + j) % L] for j in range(n)]
        free = [j for j in range(n) if win[j] < 0]
        base = 0
        for j in range(n):
            base = base * a + (win[j] if win[j] >= 0 else 0)
        wts = [a ** (n - 1 - j) for j in free]
        for fill in itertools.product(range(a), repeat=len(free)):
            idx = base + sum(f * w for f, w in zip(fill, wts))
            if cnt[idx] >= 1:
                over += 1
            cnt[idx] = min(255, cnt[idx] + 1)
    zero = sum(1 for c in cnt if c == 0)
    one = sum(1 for c in cnt if c == 1)
    print(f"words={a ** n} covered-once={one} uncovered={zero} extra-coverings={over}")
    ok = (zero == 0 and over == 0 and one == a ** n and shift_inv)
    print("UPCYCLE: YES" if ok else "UPCYCLE: NO")
    if "--he" in sys.argv and a == 2 and n % 4 == 0:
        dd = n // 4
        base8 = {"001*", "01*1", "1*11", "*110", "110*", "10*0", "0*00", "*001"}
        inside = 0
        mixed = 0
        for i in range(L):
            win = [u[(i + j) % L] for j in range(n)]
            pat = ""
            for c in range(4):
                col = [win[4 * r + c] for r in range(dd)]
                if all(x < 0 for x in col):
                    pat += "*"
                elif all(x >= 0 for x in col):
                    pat += str(sum(col) % 2)
                else:
                    pat += "?"
            if "?" in pat:
                mixed += 1
            elif pat in base8:
                inside += 1
        print(f"He column-parity family at a=2: windows inside={inside} of {L}, mixed columns={mixed}")
    if ok:
        print(f"check_upcycle: PASS ({path}: length {L}, {d} wildcards in every window, wildcard residues "
              f"{sorted(set(i % per for i in stars))} mod {per}, all {a ** n} words covered exactly once)")
        return 0
    print(f"check_upcycle: FAIL ({path}: covered once {one}, uncovered {zero}, extra coverings {over}, "
          f"wildcards invariant under shift by n: {shift_inv})")
    return 1

sys.exit(main())
