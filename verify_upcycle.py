# verify_upcycle.py : test a cyclic partial word against the definition of an (n,a,d) upcycle, definition only.
# usage: python verify_upcycle.py n a d file [mut]
#   mut = number of corrupted copies to test as well (0 = none). Corrupted copies must be REJECTED.
# Definition tested: every cyclic window of length n has exactly d wildcards, and every word of Z_a^n is covered by exactly one window.
# Coverage is counted in a uint8 array of a^n counters (mod 256); with (number of windows) * a^d == a^n,
# "every counter == 1 mod 256" forces every word covered at least once, hence exactly once.
import sys, os, itertools, random, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
_s = importlib.util.spec_from_file_location("limits", os.path.join(HERE, "limits.py"))
lim = importlib.util.module_from_spec(_s); _s.loader.exec_module(lim)
import numpy as np


def check(word, n, a, d, verbose=False):
    N = len(word)
    if N < n:
        return False, "shorter than n"
    star = np.frombuffer(word.encode("ascii"), dtype=np.uint8) == ord("*")
    let = np.frombuffer(word.encode("ascii"), dtype=np.uint8).astype(np.int64) - ord("0")
    let[star] = 0
    if (let < 0).any() or (let >= a).any():
        return False, "letter outside alphabet"
    val = np.zeros(N, dtype=np.int64); msk = np.zeros(N, dtype=np.int64); nst = np.zeros(N, dtype=np.int64)
    for j in range(n):
        lj = np.roll(let, -j); sj = np.roll(star, -j)       # entry i is the symbol at position i+j
        val += lj * (a ** (n - 1 - j)); msk += sj.astype(np.int64) << (n - 1 - j); nst += sj
        lim.tick()
    if not (nst == d).all():
        return False, "a window has %d wildcards, not %d" % (int(nst[nst != d][0]), d)
    if N * a ** d != a ** n:
        return False, "length %d: windows cover %d words with multiplicity, not a^n=%d" % (N, N * a ** d, a ** n)
    cnt = np.zeros(a ** n, dtype=np.uint8)
    masks = np.unique(msk)
    for m in masks:
        grp = val[msk == m]
        places = [j for j in range(n) if (int(m) >> (n - 1 - j)) & 1]
        wts = [a ** (n - 1 - j) for j in places]
        for fill in itertools.product(range(a), repeat=d):
            add = sum(f * w for f, w in zip(fill, wts))
            np.add.at(cnt, grp + add, 1)
            lim.tick()
    bad = 0; first = -1
    for lo in range(0, cnt.size, 1 << 24):                   # chunked, to keep temporaries small
        b = np.flatnonzero(cnt[lo:lo + (1 << 24)] != 1)
        if b.size:
            bad += int(b.size)
            if first < 0:
                first = lo + int(b[0])
        lim.tick()
    if bad:
        return False, "%d words not covered exactly once (e.g. word index %d has count %d mod 256)" % (bad, first, int(cnt[first]))
    info = ""
    if verbose:
        sp = np.flatnonzero(star)
        per = sorted(set((sp % n).tolist()))
        counts = [int(((let == c) & ~star).sum()) for c in range(a)]
        frames = []
        for c in (0, a - 1):
            target = sum(c * a ** (n - 1 - j) for j in range(n))
            # the window covering c^n: its letters are all c
            for m in masks:
                places = [j for j in range(n) if (int(m) >> (n - 1 - j)) & 1]
                tm = target - sum(c * a ** (n - 1 - j) for j in places)
                idx = np.flatnonzero((msk == m) & (val == tm))
                for i in idx:
                    frames.append("%d^n at window %d, wildcard places %s" % (c, int(i), places))
        info = " | wildcards: %d, positions mod n = %s, mod 4 = %s | letter counts %s | %s" % (
            len(sp), per, sorted(set((sp % 4).tolist())), counts, "; ".join(frames))
    return True, "every window has %d wildcards; all %d words covered exactly once by %d windows%s" % (d, a ** n, N, info)


def main():
    n, a, d = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); path = sys.argv[4]
    mut = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    lim.apply()
    word = open(path).read().strip()
    ok, msg = check(word, n, a, d, verbose=True)
    print("%s n=%d a=%d d=%d len=%d: %s: %s  [%.1f s]" % (os.path.basename(path), n, a, d, len(word), "ACCEPT" if ok else "REJECT", msg, lim.elapsed()), flush=True)
    rc = 0 if ok else 1
    nbad = 0; nctl = 0
    if mut:
        rng = random.Random(1800 + n)
        N = len(word); w = list(word)
        letters = [i for i in range(N) if w[i] != "*"]
        tests = []
        for _ in range(mut):                                  # one letter changed
            i = rng.choice(letters); x = w[:]; x[i] = str((int(x[i]) + 1) % a); tests.append(("letter changed at %d" % i, "".join(x)))
        i = rng.choice([i for i in range(N - 1) if (w[i] == "*") != (w[i + 1] == "*")])   # wildcard moved by one place
        x = w[:]; x[i], x[i + 1] = x[i + 1], x[i]; tests.append(("wildcard swapped with neighbour at %d" % i, "".join(x)))
        while True:                                           # two different letters exchanged
            i, j = rng.choice(letters), rng.choice(letters)
            if w[i] != w[j]:
                break
        x = w[:]; x[i], x[j] = x[j], x[i]; tests.append(("letters at %d and %d exchanged" % (i, j), "".join(x)))
        tests.append(("first symbol deleted", word[1:]))
        for name, x in tests:
            ok2, msg2 = check(x, n, a, d)
            print("  corrupted copy (%s): %s: %s  [%.1f s]" % (name, "ACCEPT" if ok2 else "REJECT", msg2, lim.elapsed()), flush=True)
            nctl += 1
            if ok2:
                rc = 2; nbad += 1
        # positive controls: rotation and reversal of an upcycle are upcycles
        for name, x in (("rotated by 1", word[1:] + word[:1]), ("reversed", word[::-1])):
            ok2, msg2 = check(x, n, a, d)
            print("  control (%s): %s  [%.1f s]" % (name, "ACCEPT" if ok2 else "REJECT: " + msg2, lim.elapsed()), flush=True)
            nctl += 1
            if not ok2:
                rc = 2; nbad += 1
    name = os.path.basename(path)
    if rc == 0:
        print("verify_upcycle: PASS (%s is an (%d,%d,%d) upcycle of length %d; %d controls as expected)" % (name, n, a, d, len(word), nctl))
        sys.exit(0)
    if not ok:
        print("verify_upcycle: FAIL (%s is not an (%d,%d,%d) upcycle: %s)" % (name, n, a, d, msg))
    else:
        print("verify_upcycle: FAIL (%s: %d of %d controls gave the wrong answer)" % (name, nbad, nctl))
    sys.exit(1)


main()
