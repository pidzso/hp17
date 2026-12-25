# build_binary_upcycle.py : (4d,2,d) upcycle from the complemented cycling register (Sections 3 and 4 of long/hp17-long.pdf).
# usage: python build_binary_upcycle.py d [seed]      writes out/phi_d<d>.txt and out/binary_d<d>.txt
# Conventions: a d-bit word x_1..x_d is an int with x_1 the most significant bit. Left shift register.
# 0v / 1v = prepend a bit to v (d-1 bits); v0 / v1 = append.
import sys, os, math, random, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
_s = importlib.util.spec_from_file_location("limits", os.path.join(HERE, "limits.py"))
lim = importlib.util.module_from_spec(_s); _s.loader.exec_module(lim)

BASE = "*100*011"


def make_phi(d, seed):
    n = 1 << d; top = 1 << (d - 1); mask = n - 1
    def P(x):
        return ((x << 1) & mask) | (1 ^ (x >> (d - 1)))
    cyc = [-1] * n; pos = [0] * n; clen = []
    for x in range(n):
        if cyc[x] < 0:
            c = len(clen); y = x; i = 0
            while cyc[y] < 0:
                cyc[y] = c; pos[y] = i; i += 1; y = P(y)
            assert y == x
            assert i % 2 == 0, "odd CCR cycle"
            clen.append(i)
    ncyc = len(clen)
    # cycle graph: one edge per v with 0v, 1v on different cycles. spanning tree by union-find, own order.
    order = list(range(top))
    random.Random(seed).shuffle(order)
    forced = None
    if d % 2 == 0:
        v = 1 << (d - 2)  # v = 1 0^(d-2)
        assert cyc[v | top] == cyc[0] and cyc[v] == cyc[2] and cyc[0] != cyc[2]
        assert clen[cyc[0]] == 2 * d and clen[cyc[2]] == 2 * d
        order.remove(v); order.insert(0, v); forced = v
    par = list(range(ncyc))
    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    adj = [[] for _ in range(ncyc)]
    tree = []
    for v in order:
        a, b = find(cyc[v]), find(cyc[v | top])
        if a != b:
            par[a] = b; tree.append(v)
            adj[cyc[v]].append((cyc[v | top], v)); adj[cyc[v | top]].append((cyc[v], v))
    assert len(tree) == ncyc - 1, "cycle graph not connected"
    off = [None] * ncyc; off[0] = 0; stack = [0]
    while stack:
        c = stack.pop()
        for (c2, v) in adj[c]:
            if off[c2] is None:
                x, y = (v, v | top) if cyc[v] == c else (v | top, v)   # x on c, y on c2
                off[c2] = (off[c] + pos[x] + pos[y]) & 1               # makes phi(x) == phi(y)
                stack.append(c2)
    phi = [(off[cyc[x]] + pos[x]) & 1 for x in range(n)]
    for x in range(n):
        assert phi[P(x)] == 1 - phi[x]
    for v in tree:
        assert phi[v] == phi[v | top]
    return phi, ncyc, sorted(clen), forced


def check_phi(d, phi):
    # independent of the construction: (star), strong connectivity and period of G_phi
    n = 1 << d; top = 1 << (d - 1); mask = n - 1
    for v in range(top):
        if phi[v] + phi[v | top] + phi[v << 1] + phi[(v << 1) | 1] != 2:
            return False, "star fails at v=%d" % v
    succ = [[y for y in (((w << 1) & mask), ((w << 1) & mask) | 1) if phi[y] != phi[w]] for w in range(n)]
    pred = [[] for _ in range(n)]
    for w in range(n):
        for y in succ[w]:
            pred[y].append(w)
    lev = [-1] * n; lev[0] = 0; q = [0]
    for w in q:
        for y in succ[w]:
            if lev[y] < 0:
                lev[y] = lev[w] + 1; q.append(y)
    if len(q) != n:
        return False, "not strongly connected (forward)"
    seen = [False] * n; seen[0] = True; q2 = [0]
    for w in q2:
        for y in pred[w]:
            if not seen[y]:
                seen[y] = True; q2.append(y)
    if len(q2) != n:
        return False, "not strongly connected (backward)"
    g = 0
    for w in range(n):
        for y in succ[w]:
            g = math.gcd(g, lev[w] + 1 - lev[y])
    if g != 2:
        return False, "period %d" % g
    return True, "star ok, strongly connected, period 2, |phi^-1(1)|=%d" % sum(phi)


def euler_word(d, phi):
    top = 1 << (d - 1); dm = (1 << d) - 1; lowm = top - 1
    N = len(BASE)
    bwin = set()
    for i in range(N):
        bwin.add(tuple(BASE[(i + j) % N] for j in range(4)))
    # req[e][f0f1f2] = the phi-value the new row-3 word must have (e = 0,1,2), or -1; for e = 3: 1 if the star edge exists
    req = [[-1] * 8 for _ in range(4)]
    for e in range(4):
        for f in range(8):
            fb = [str((f >> 2) & 1), str((f >> 1) & 1), str(f & 1)]
            if e == 3:
                req[e][f] = 1 if (fb[0], fb[1], fb[2], "*") in bwin else -1
            else:
                fb[e] = "*"
                for t in "01":
                    if (fb[0], fb[1], fb[2], t) in bwin:
                        assert req[e][f] == -1
                        req[e][f] = int(t)
    sh0 = 3 * d - 1; sh1 = 2 * d - 1; sh2 = d - 1; she = 4 * d - 1
    def outs(code):
        e = code >> she
        r0 = (code >> sh0) & dm; r1 = (code >> sh1) & dm; r2 = (code >> sh2) & dm; r3 = code & lowm
        f = (phi[r0] << 2) | (phi[r1] << 1) | phi[r2]
        t = req[e][f]
        base = (((e - 1) & 3) << she) | (r1 << sh0) | (r2 << sh1) | (r0 & lowm)
        if t < 0:
            return ()
        if e == 3:
            return (base,)                     # star appended, new row 2 is the star row (stored as 0)
        res = []
        for s in (0, 1):
            w = (r3 << 1) | s
            if phi[w] == t:
                res.append(base | (w << sh2))
        return res
    # start: prefix of the type-0 pattern with rows r1,r2,r3 of phi-values 1,0,0
    one = phi.index(1); zero = phi.index(0)
    start = (0 << she) | (0 << sh0) | (one << sh1) | (zero << sh2) | (zero >> 1)
    used = {}
    stack = [start]; out = []
    it = 0
    while stack:
        it += 1
        if not (it & 8191):
            lim.tick()
        v = stack[-1]
        lst = outs(v)
        k = used.get(v, 0)
        if k < len(lst):
            used[v] = k + 1
            stack.append(lst[k])
        else:
            out.append(stack.pop())
    out.reverse()
    L = len(out) - 1
    closed = out[0] == out[-1]
    chars = []
    for v in out[:-1]:
        e = v >> she
        chars.append("*" if e == 0 else str(((v >> sh0) & dm) >> (d - 1)))
    return "".join(chars), L, closed


def main():
    d = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 18
    lim.apply()
    phi, ncyc, clens, forced = make_phi(d, seed)
    ok, msg = check_phi(d, phi)
    print("d=%d seed=%d: %d CCR cycles, lengths %s, forced tree edge v=%s" % (d, seed, ncyc, sorted(set(clens)), forced))
    print("phi check:", ok, msg)
    if not ok:
        print("build_binary_upcycle: FAIL (phi check failed for d=%d: %s)" % (d, msg)); sys.exit(1)
    os.makedirs(os.path.join(HERE, "out"), exist_ok=True)
    with open(os.path.join(HERE, "out", "phi_d%d.txt" % d), "w") as f:
        f.write("".join(map(str, phi)))
    word, L, closed = euler_word(d, phi)
    print("Euler trail: %d edges, closed=%s, expected %d; build time %.1f s" % (L, closed, 1 << (3 * d), lim.elapsed()))
    if L != 1 << (3 * d) or not closed:
        print("build_binary_upcycle: FAIL (Euler trail for d=%d is not a closed trail of %d edges)" % (d, 1 << (3 * d))); sys.exit(1)
    with open(os.path.join(HERE, "out", "binary_d%d.txt" % d), "w") as f:
        f.write(word)
    print("build_binary_upcycle: PASS (d=%d: phi admissible, closed Euler trail, wrote out/binary_d%d.txt with %d symbols, %d wildcards)" % (d, d, len(word), word.count("*")))


if __name__ == "__main__":
    main()
