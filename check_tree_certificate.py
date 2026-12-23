# check_tree_certificate.py: search-free checker of an anchored-tree certificate (Section 5 of the paper), standard library only.
# usage: python check_tree_certificate.py n d CERTFILE [SPANCAP]
# Do not run it with python -O, which removes the assert statements that carry the checks.
# It walks the whole anchored tree itself (every d-subset of Z_n as frame; anchor window at 0..n-1
# with letter 0; positions filled right, left, right, ...; a new letter is an old label or the next
# new one) and at every node looks for a certificate line. A node with a line is a leaf and its
# witness is verified; a node without a line is expanded. No search is done here.
#   C i j : the windows starting at i and j are different and agree wherever both have a letter.
#   W w b0..b(n-1) : w uses only labels present, no complete window covers w, and for every class r
#   the complete window starting at b_r agrees with w on every offset that is a letter in both the
#   class-r pattern and that window.
import sys, itertools, time

n, d = int(sys.argv[1]), int(sys.argv[2])
cap = int(sys.argv[4]) if len(sys.argv) > 4 else 4 * n
cert = {}
for line in open(sys.argv[3]):
    t = line.split()
    cert[(t[0], int(t[1]), t[2])] = t[3:]
used = set()
stats = {"C": 0, "W": 0, "inner": 0, "span": 0, "labels": 0}
t0 = time.time()

def win(s, lo, st):
    return s[st - lo: st - lo + n]

def leaf(F, lo, s, wit):
    hi = lo + len(s) - 1
    if wit[0] == "C":
        i, j = int(wit[1]), int(wit[2])
        assert i != j and lo <= i and i + n - 1 <= hi and lo <= j and j + n - 1 <= hi
        assert all(x == "*" or y == "*" or x == y for x, y in zip(win(s, lo, i), win(s, lo, j)))
    else:
        assert wit[0] == "W"
        w, bl = wit[1], [int(x) for x in wit[2:]]
        assert len(w) == n and len(bl) == n and set(w) <= set(s) - {"*"}
        for st in range(lo, hi - n + 2):
            assert not all(x == "*" or x == y for x, y in zip(win(s, lo, st), w)), "w is covered"
        for r in range(n):
            st = bl[r]
            assert lo <= st and st + n - 1 <= hi
            x = win(s, lo, st)
            assert all(F[(r + j) % n] == "*" or x[j] == "*" or x[j] == w[j] for j in range(n))
    stats[wit[0]] += 1
    stats["span"] = max(stats["span"], len(s))
    stats["labels"] = max(stats["labels"], len(set(s) - {"*"}))

def walk(F, lo, s, step):
    assert time.time() - t0 < 1100, "time cap"
    assert len(s) < cap, "span cap reached without a certificate: tree not closed"
    stats["inner"] += 1
    right = step % 2 == 0
    p = lo + len(s) if right else lo - 1
    if F[p % n] == "*":
        opts = ["*"]
    else:
        K = len(set(s) - {"*"})
        opts = [chr(48 + c) for c in range(K + 1)]
    for c in opts:
        s2, lo2 = (s + c, lo) if right else (c + s, lo - 1)
        key = (F, lo2, s2)
        if key in cert:
            leaf(F, lo2, s2, cert[key])
            used.add(key)
        else:
            walk(F, lo2, s2, step + 1)

frames = 0
try:
    for comb in itertools.combinations(range(n), d):
        F = "".join("*" if j in comb else "." for j in range(n))
        frames += 1
        walk(F, 0, "".join("*" if ch == "*" else "0" for ch in F), 0)
except AssertionError as e:
    print(f"check_tree_certificate: FAIL ({sys.argv[3]}, frame number {frames}: {str(e) or 'a witness does not hold'})")
    sys.exit(1)
print(f"n={n} d={d}: frames={frames} all branches end in a verified certificate line; "
      f"C leaves={stats['C']} W leaves={stats['W']} inner nodes={stats['inner']} max span={stats['span']} "
      f"max labels={stats['labels']} certificate lines={len(cert)} unused={len(cert) - len(used)} {time.time() - t0:.1f}s")
print(f"check_tree_certificate: PASS (n={n} d={d}: {frames} frames, {len(used)} certified nodes verified, "
      f"span {stats['span']}, every branch closed)")
