# sat_n8.py : second method for "no binary upcycle with n=8, d=2": a SAT encoding with no symmetry breaking. Needs python-sat.
# usage: python sat_n8.py
# Encoding (exact): a cyclic word of length L = 2^(n-d) with wildcards at positions p with p mod n in F is an upcycle iff no two windows
# cover a common word (then the L * 2^d covered words are distinct, hence all 2^n). Two windows cover a common word iff they agree at every
# place where both have a letter. Variables x_p for letter positions; for a pair of positions {a,b} an auxiliary D_ab with D_ab -> (x_a != x_b);
# for every pair of windows i<j the clause OR_t D_(i+t),(j+t) over the places t where both have letters.
import sys, os, itertools, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
_s = importlib.util.spec_from_file_location("limits", os.path.join(HERE, "limits.py"))
lim = importlib.util.module_from_spec(_s); _s.loader.exec_module(lim)
from pysat.solvers import Glucose4, Minisat22


def encode(n, d, F):
    L = 2 ** (n - d)
    star = [(p % n) in F for p in range(L)]
    assert all(star[p] == (((p + L) % n) in F) for p in range(L))
    x = {}
    for p in range(L):
        if not star[p]:
            x[p] = len(x) + 1
    nv = len(x); D = {}; cls = []
    for i in range(L):
        for j in range(i + 1, L):
            c = []
            for t in range(n):
                a, b = (i + t) % L, (j + t) % L
                if star[a] or star[b]:
                    continue
                key = (min(a, b), max(a, b))
                if key not in D:
                    nv += 1; D[key] = nv
                    cls.append([-nv, x[a], x[b]]); cls.append([-nv, -x[a], -x[b]])
                c.append(D[key])
            cls.append(c)
    return L, star, x, cls


def solve(cls, solver_cls, assumptions=(), budget_rounds=400):
    s = solver_cls(bootstrap_with=cls)
    res = None
    for _ in range(budget_rounds):
        s.conf_budget(20000)
        res = s.solve_limited(assumptions=list(assumptions))
        lim.tick()
        if res is not None:
            break
    model = s.get_model() if res else None
    s.delete()
    return res, model


def is_upcycle(sym, n):
    L = len(sym); seen = set(); total = 0
    for i in range(L):
        w = [sym[(i + j) % L] for j in range(n)]
        st = [j for j in range(n) if w[j] == "*"]
        for fill in itertools.product("01", repeat=len(st)):
            y = w[:]
            for j, f in zip(st, fill):
                y[j] = f
            seen.add("".join(y)); total += 1
    return total == 2 ** n and len(seen) == 2 ** n


def main():
    lim.apply()
    bad = []
    # control 1: n=4, d=1, every frame: must be SAT and the model must be an upcycle
    for F in ((0,), (1,), (2,), (3,)):
        L, star, x, cls = encode(4, 1, set(F))
        res, model = solve(cls, Glucose4)
        word = "".join("*" if star[p] else ("1" if model[x[p] - 1] > 0 else "0") for p in range(L)) if res else None
        print("control n=4 d=1 F=%s: %s %s %s" % (list(F), "SAT" if res else "UNSAT", word, "(checked: upcycle)" if res and is_upcycle(list(word), 4) else "(NOT an upcycle)" if res else ""))
        if not (res and is_upcycle(list(word), 4)):
            bad.append("control n=4 F=%s" % list(F))
    # control 2: n=12, d=3, F={0,4,8}: the encoding must accept the word words/binary_d3.txt and reject corrupted copies
    w = open(os.path.join(HERE, "words", "binary_d3.txt")).read().strip()
    L, star, x, cls = encode(12, 3, {0, 4, 8})
    assert L == len(w) and all((w[p] == "*") == star[p] for p in range(L))
    asm = [x[p] if w[p] == "1" else -x[p] for p in range(L) if not star[p]]
    res, _ = solve(cls, Glucose4, asm)
    print("control n=12 d=3: verified word as assumptions: %s (expected SAT); %d clauses" % ("SAT" if res else "UNSAT", len(cls)))
    if not res:
        bad.append("control n=12 verified word")
    for k in (5, 201, 333):
        asm2 = asm[:]; asm2[k] = -asm2[k]
        res, _ = solve(cls, Glucose4, asm2)
        print("control n=12 d=3: word with letter #%d changed: %s (expected UNSAT)" % (k, "SAT" if res else "UNSAT"))
        if res is not False:
            bad.append("control n=12 changed letter %d" % k)
    # main: n=8, d=2, all 28 frames, no symmetry breaking, two solvers
    out = {}
    for F in itertools.combinations(range(8), 2):
        L, star, x, cls = encode(8, 2, set(F))
        r = []
        for sc in (Glucose4, Minisat22):
            res, model = solve(cls, sc)
            r.append("UNSAT" if res is False else "SAT" if res else "UNKNOWN")
        out[F] = r
        print("n=8 d=2 F=%s: %d vars+aux clauses %d: Glucose4 %s, Minisat22 %s  [%.1f s]" % (list(F), len(x), len(cls), r[0], r[1], lim.elapsed()), flush=True)
    allunsat = all(v == ["UNSAT", "UNSAT"] for v in out.values())
    print("RESULT n=8 d=2: %s  [%.1f s]" % ("UNSAT for all 28 frames with both solvers" if allunsat else "NOT all UNSAT", lim.elapsed()))
    if not allunsat:
        bad.append("not all 28 frames UNSAT with both solvers")
    if bad:
        print("sat_n8: FAIL (%s)" % "; ".join(bad)); sys.exit(1)
    print("sat_n8: PASS (n=8 d=2: all 28 frames UNSAT with Glucose 4 and MiniSat 2.2; 8 controls as expected)")


main()
