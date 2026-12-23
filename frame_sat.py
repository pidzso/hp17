"""SAT encoding of the existence of an (n,a,d) upcycle with a given frame (projection encoding).
python frame_sat.py n a residues [timeout_s] [--word OUT]   solve with CaDiCaL 1.5.3 (needs python-sat); --word writes a found cycle
python frame_sat.py n a residues --cnf OUT                  write the formula in DIMACS format and stop (standard library only)
python frame_sat.py n a residues [timeout_s] --proof OUT [--solver NAME]
                                                            solve with a proof-producing solver of python-sat (default glucose4)
                                                            and write its DRUP refutation to OUT (the formula is the one --cnf writes)
Variables: x[p,c] letter c at letter position p; y[s,q] window s has letter string q;
z[r,q] some window of class r (= s mod n) has letter string q.
Constraints: one letter per position; y[s,q] <-> AND_j x[pos_j(s), q_j]; z[r,q] <-> OR_s y[s,q];
at most one window per (r,q); for every word w exactly one r with z[r, w restricted to P_r]
(P_r = letter coordinates of class r). Only symmetry breaking: the window covering 0^n starts in [0,n)
(rotation by a multiple of n). Prints SAT (with a cycle) or UNSAT.
The formula is built by the same code in both modes; the at-most-one constraints use the sequential counter
encoding (Sinz), written out below so that --cnf needs no python-sat."""
import sys, itertools, time, threading, hashlib, os


class IDPool:
    # the variable numbering of pysat.formula.IDPool: consecutive integers from 1 in order of first request
    def __init__(self):
        self.top = 0; self._ids = {}

    def id(self, key=None):
        if key is None or key not in self._ids:
            self.top += 1
            if key is None:
                return self.top
            self._ids[key] = self.top
        return self._ids[key]


def atmost1_seqcounter(lits, pool):
    # sequential counter for sum(lits) <= 1, clause for clause as pysat.card.CardEnc.atmost(..., bound=1,
    # encoding=EncType.seqcounter) produces it
    k = len(lits)
    if k <= 1:
        return []
    if k == 2:
        return [[-lits[0], -lits[1]]]
    s = [pool.id() for _ in range(k - 1)]
    cls = [[-lits[0], s[0]]]
    for i in range(1, k - 1):
        cls.append([-s[i - 1], s[i]])
        cls.append([-lits[i], -s[i - 1]])
        cls.append([-lits[i], s[i]])
    cls.append([-lits[k - 1], -s[k - 2]])
    return cls


opts = {}
args = []
_i = 1
while _i < len(sys.argv):
    if sys.argv[_i] in ("--cnf", "--word", "--proof", "--solver"):
        opts[sys.argv[_i]] = sys.argv[_i + 1]; _i += 2
    else:
        args.append(sys.argv[_i]); _i += 1
sys.argv = [sys.argv[0]] + args
n, a = int(sys.argv[1]), int(sys.argv[2])
F = {int(v) for v in sys.argv[3].split(",")}
tlim = float(sys.argv[4]) if len(sys.argv) > 4 else 1500
d = len(F)
L = a ** (n - d)
assert L % n == 0
pool = IDPool()
cl = []
isD = [(p % n) in F for p in range(L)]
X = lambda p, c: pool.id(("x", p, c))
for p in range(L):
    if not isD[p]:
        lits = [X(p, c) for c in range(a)]
        cl.append(lits)
        cl += [[-u, -v] for u, v in itertools.combinations(lits, 2)]
Q = list(itertools.product(range(a), repeat=n - d))
P = [[k for k in range(n) if ((r + k) % n) not in F] for r in range(n)]
for s in range(L):
    r = s % n
    pos = [(s + k) % L for k in P[r]]
    for q in Q:
        y = pool.id(("y", s, q))
        for p, c in zip(pos, q):
            cl.append([-y, X(p, c)])
        cl.append([y] + [-X(p, c) for p, c in zip(pos, q)])
for r in range(n):
    for q in Q:
        z = pool.id(("z", r, q))
        ys = [pool.id(("y", s, q)) for s in range(r, L, n)]
        cl.append([-z] + ys)
        for y in ys:
            cl.append([-y, z])
        cl += atmost1_seqcounter(ys, pool)
for w in itertools.product(range(a), repeat=n):
    zs = [pool.id(("z", r, tuple(w[k] for k in P[r]))) for r in range(n)]
    cl.append(zs)
    cl += [[-u, -v] for u, v in itertools.combinations(zs, 2)]
zero = tuple([0] * (n - d))
cl.append([pool.id(("y", s, zero)) for s in range(n)])
print(f"n={n} a={a} frame={sorted(F)} L={L} vars={pool.top} clauses={len(cl)}", flush=True)
if "--cnf" in opts:
    h = hashlib.sha256()
    with open(opts["--cnf"], "w", newline="\n") as fh:
        head = f"p cnf {pool.top} {len(cl)}\n"
        fh.write(head); h.update(head.encode())
        for c in cl:
            line = " ".join(map(str, c)) + " 0\n"
            fh.write(line); h.update(line.encode())
    print(f"frame_sat: PASS (wrote {opts['--cnf']}: {pool.top} variables, {len(cl)} clauses, sha256 {h.hexdigest()})")
    sys.exit(0)
t0 = time.time()
if "--proof" in opts:
    from pysat.solvers import Solver
    S = Solver(name=opts.get("--solver", "glucose4"), bootstrap_with=cl, with_proof=True)
else:
    from pysat.solvers import Cadical153
    S = Cadical153(bootstrap_with=cl)
timer = threading.Timer(tlim, lambda: S.interrupt())
timer.start()
res = S.solve_limited(expect_interrupt=True)
timer.cancel()
el = time.time() - t0
if res is True:
    m = set(v for v in S.get_model() if v > 0)
    u = "".join("*" if isD[p] else str(next(c for c in range(a) if X(p, c) in m)) for p in range(L))
    print(f"SAT {el:.1f}s\n{u}")
    if "--word" in opts:
        with open(opts["--word"], "w", newline="\n") as fh:
            fh.write(u + "\n")
    print(f"frame_sat: PASS (n={n} a={a} frame={sorted(F)}: SAT in {el:.1f}s" + (f", cycle written to {opts['--word']})" if "--word" in opts else ")"))
elif res is False:
    print(f"UNSAT {el:.1f}s")
    if "--proof" in opts:
        pr = S.get_proof()
        with open(opts["--proof"], "w", newline="\n") as fh:
            for line in pr:
                fh.write(line.rstrip("\n") + "\n")
        print(f"proof lines={len(pr)} -> {opts['--proof']} (solver {opts.get('--solver', 'glucose4')})")
        print(f"frame_sat: PASS (n={n} a={a} frame={sorted(F)}: UNSAT in {el:.1f}s, DRUP proof of {len(pr)} lines written)")
    else:
        print(f"frame_sat: PASS (n={n} a={a} frame={sorted(F)}: UNSAT in {el:.1f}s)")
else:
    print(f"UNKNOWN (interrupted) {el:.1f}s")
    print(f"frame_sat: FAIL (n={n} a={a} frame={sorted(F)}: no answer within {tlim:.0f}s)")
    sys.exit(1)
