# search_n8.py : exhaustive search for binary upcycles with window length n and d wildcards per window, every frame.
# usage: python search_n8.py n d                exhaustive over all d-subsets F of Z_n (standard library only)
#        python search_n8.py replay n d file    control: the same search forced along a known upcycle must accept it
# Reduction used (only rotation): d wildcards in every window forces wildcard positions to be n-periodic, so the wildcard set is
# {p : p mod n in F0}. Rotate the cycle so that the window covering 0^n starts at position 0; the frame becomes F = F0 - i0, again a
# d-subset of Z_n. So it is enough to search, for EVERY d-subset F, the words whose window at 0 has all letters 0.
# Search: positions n, n+1, ..., L-1 in order (L = 2^(n-d)); when position p is set the window starting at p-n+1 is complete; its 2^d
# covered words must be new (bitmask of 2^n words). At the end the n-1 wrap-around windows are checked. Exact cover then follows by counting.
import sys, os, itertools, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
_s = importlib.util.spec_from_file_location("limits", os.path.join(HERE, "limits.py"))
lim = importlib.util.module_from_spec(_s); _s.loader.exec_module(lim)
sys.setrecursionlimit(100000)


def is_upcycle(sym, n):
    # sym: list of 0,1,'*'. plain definition, python sets
    L = len(sym); seen = set(); total = 0
    for i in range(L):
        w = [sym[(i + j) % L] for j in range(n)]
        st = [j for j in range(n) if w[j] == "*"]
        for fill in itertools.product((0, 1), repeat=len(st)):
            x = w[:]
            for j, f in zip(st, fill):
                x[j] = f
            seen.add(tuple(x)); total += 1
    return total == 2 ** n and len(seen) == 2 ** n


def search(n, d, F, guide=None):
    L = 2 ** (n - d); M = (1 << n) - 1
    star = [(p % n) in F for p in range(L)]
    for p in range(L):                       # frame must be consistent around the cycle
        if star[p] != (((p + L) % n) in F):
            return None
    fills = []                               # fills[r] = or-masks of the wildcard places of a window starting at residue r
    for r in range(n):
        bits = [n - 1 - j for j in range(n) if ((r + j) % n) in F]
        fl = []
        for sub in itertools.product((0, 1), repeat=len(bits)):
            fl.append(sum(s << b for s, b in zip(sub, bits)))
        fills.append(fl)
    stat = {"nodes": 0, "maxdepth": 0, "sols": []}
    seq = [0] * L
    def wordbits(cur, r):
        wb = 0
        for f in fills[r]:
            wb |= 1 << (cur | f)
        return wb
    def rec(p, cur, used):
        stat["nodes"] += 1
        if not (stat["nodes"] & 4095):
            lim.tick()
        if p > stat["maxdepth"]:
            stat["maxdepth"] = p
        if p == L:
            c = cur; u = used
            for k in range(n - 1):           # wrap-around windows, starting at L-n+1+k; symbol k is letter 0 or a wildcard (stored 0)
                c = (c << 1) & M
                wb = wordbits(c, (L - n + 1 + k) % n)
                if wb & u:
                    return
                u |= wb
            stat["sols"].append(["*" if star[q] else seq[q] for q in range(L)])
            return
        if star[p]:
            opts = (0,)
        elif guide is not None:
            opts = (guide[p],)
        else:
            opts = (0, 1)
        r = (p - n + 1) % n
        for b in opts:
            c = ((cur << 1) | b) & M
            wb = wordbits(c, r)
            if wb & used:
                continue
            seq[p] = b
            rec(p + 1, c, used | wb)
        seq[p] = 0
    if guide is not None:
        for p in range(n):
            if not star[p] and guide[p] != 0:
                raise SystemExit("guide does not start with the window covering 0^n")
    rec(n, 0, wordbits(0, 0))
    return stat


def main():
    lim.apply()
    if sys.argv[1] == "replay":
        n, d = int(sys.argv[2]), int(sys.argv[3])
        w = open(sys.argv[4]).read().strip()
        L = len(w)
        assert L == 2 ** (n - d)
        # rotate so that window 0 covers 0^n
        i0 = [i for i in range(L) if all(w[(i + j) % L] in "0*" for j in range(n))]
        assert len(i0) == 1
        w = w[i0[0]:] + w[:i0[0]]
        F = frozenset(p % n for p in range(L) if w[p] == "*")
        guide = [0 if c == "*" else int(c) for c in w]
        st = search(n, d, F, guide)
        ok = st is not None and len(st["sols"]) == 1 and "".join(map(str, st["sols"][0])) == w
        print("replay n=%d d=%d frame %s rotation %d: %s (nodes %d, depth %d)  [%.1f s]" % (n, d, sorted(F), i0[0], "ACCEPTED along the whole word" if ok else "FAILED", st["nodes"], st["maxdepth"], lim.elapsed()))
        # negative control: a guide with one letter changed must be cut
        cuts = 0
        for q in (L // 3, L // 2 + 1):
            while w[q] == "*" or q < n:
                q += 1
            g2 = guide[:]; g2[q] ^= 1
            st2 = search(n, d, F, g2)
            print("  replay with letter %d changed: %s (depth reached %d of %d)" % (q, "cut" if not st2["sols"] else "NOT CUT", st2["maxdepth"], L))
            cuts += not st2["sols"]
        if ok and cuts == 2:
            print("search_n8: PASS (replay of %s: accepted along the whole word, both changed copies cut)" % os.path.basename(sys.argv[4]))
            sys.exit(0)
        print("search_n8: FAIL (replay of %s: accepted=%s, changed copies cut=%d of 2)" % (os.path.basename(sys.argv[4]), ok, cuts))
        sys.exit(1)
    n, d = int(sys.argv[1]), int(sys.argv[2])
    L = 2 ** (n - d)
    total = 0; allnodes = 0; errors = 0; agrees = True
    print("exhaustive search: binary, n=%d, d=%d, length %d, all %d-subsets F of Z_%d, window at 0 covers 0^n" % (n, d, L, d, n))
    for F in itertools.combinations(range(n), d):
        st = search(n, d, frozenset(F))
        if st is None:
            print("  F=%s: frame inconsistent with length %d, impossible" % (list(F), L)); continue
        good = 0
        for s in st["sols"]:
            if is_upcycle(s, n):
                good += 1
            else:
                print("  INTERNAL ERROR: search returned a non-upcycle"); errors += 1
        total += good; allnodes += st["nodes"]
        print("  F=%s: nodes %d, deepest position %d of %d, upcycles %d%s  [%.1f s]" % (list(F), st["nodes"], st["maxdepth"], L, good, (" e.g. " + "".join(map(str, st["sols"][0]))) if st["sols"] else "", lim.elapsed()), flush=True)
    print("TOTAL n=%d d=%d: %d upcycles with window 0 covering 0^n, %d nodes, COMPLETE  [%.1f s]" % (n, d, total, allnodes, lim.elapsed()))
    if n <= 4:
        # brute force cross-check of the whole search on tiny cases
        bf = 0
        for F in itertools.combinations(range(n), d):
            letters = [p for p in range(L) if (p % n) not in F]
            for bitsv in itertools.product((0, 1), repeat=len(letters)):
                s = ["*"] * L
                for p, b in zip(letters, bitsv):
                    s[p] = b
                if all(s[p] in (0, "*") for p in range(n)) and is_upcycle(s, n):
                    bf += 1
        print("brute force over all words (tiny case): %d upcycles with window 0 covering 0^n -> %s" % (bf, "AGREES" if bf == total else "DISAGREES"))
        agrees = bf == total
    if errors or not agrees:
        print("search_n8: FAIL (n=%d d=%d: %d internal errors, brute force agrees=%s)" % (n, d, errors, agrees)); sys.exit(1)
    print("search_n8: PASS (n=%d d=%d: search complete over all %d frames, %d upcycles with the window at 0 covering 0^n%s)"
          % (n, d, len(list(itertools.combinations(range(n), d))), total, ", brute force agrees" if n <= 4 else ""))


main()
