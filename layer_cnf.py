# layer_cnf.py: the layer system of a one-wildcard upcycle (Proposition 11 of the paper) as a CNF with no
# auxiliary variables.
#
# Variables: x[k][f], k = 0..n-1 (place of the wildcard in the window), f in Z_a^(n-1)
# (the letters of the window, wildcard deleted). x[k][f] = 1 iff the upcycle has a window with its
# wildcard at place k and letters f.  var id = 1 + k*M + index(f), M = a^(n-1), index = base-a value.
# (a) cover: for every w in Z_a^n exactly one k has x[k][w without place k] = 1.
#     Clauses: one clause of n literals, and n(n-1)/2 binary clauses.
# (b) balance: for k = 1..n-1 and m in Z_a^(n-2):
#     #{c : x[k][c m] = 1} = #{c : x[k-1][m c] = 1}
#     (the window after a window with wildcard at place k has its wildcard at place k-1 and its
#     letters are the old letters without the first, plus one new last letter).
#     Clauses, direct: for j = 0..a-1, every (j+1)-subset S of one side and (a-j)-subset T of the
#     other side: not(all of S) or (some of T). 2*C(2a, a-1) clauses of a+1 literals per equation.
# Every clause is a consequence of (a) or (b) alone, so UNSAT of the CNF proves that the system
# (a)+(b) has no solution.
#
# usage:
#   python layer_cnf.py gen n a OUT.cnf                    (standard library only)
#   python layer_cnf.py eval n a OUT.cnf UPCYCLE.txt       (all clauses true on a real upcycle's layers? standard library only)
#   python layer_cnf.py solve CNF SOLVER SECS [PROOF.drup] (needs python-sat; runs the solver in a child, parent watches the clock)
import sys, itertools, time, subprocess, os

def var(n, a, k, f):
    M = a ** (n - 1)
    idx = 0
    for c in f:
        idx = idx * a + c
    return 1 + k * M + idx

def gen(n, a):
    cls = []
    for w in itertools.product(range(a), repeat=n):
        lits = [var(n, a, k, w[:k] + w[k + 1:]) for k in range(n)]
        cls.append(lits)
        for i in range(n):
            for j in range(i + 1, n):
                cls.append([-lits[i], -lits[j]])
    for k in range(1, n):
        for m in itertools.product(range(a), repeat=n - 2):
            A = [var(n, a, k, (c,) + m) for c in range(a)]
            B = [var(n, a, k - 1, m + (c,)) for c in range(a)]
            for X, Y in ((A, B), (B, A)):
                for j in range(a):
                    for S in itertools.combinations(X, j + 1):
                        for T in itertools.combinations(Y, a - j):
                            cls.append([-s for s in S] + list(T))
    return cls

def write_cnf(path, nv, cls):
    with open(path, "w", newline="\n") as fh:
        fh.write(f"p cnf {nv} {len(cls)}\n")
        for c in cls:
            fh.write(" ".join(map(str, c)) + " 0\n")

def read_cnf(path):
    cls = []
    nv = 0
    with open(path) as fh:
        for line in fh:
            if line.startswith("p"):
                nv = int(line.split()[2])
            elif line and line[0] not in "c\n":
                cls.append([int(t) for t in line.split()[:-1]])
    return nv, cls

def main():
    cmd = sys.argv[1]
    if cmd == "gen":
        n, a, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
        cls = gen(n, a)
        nv = n * a ** (n - 1)
        write_cnf(out, nv, cls)
        print(f"gen n={n} a={a}: vars={nv} clauses={len(cls)} -> {out}")
        print(f"layer_cnf: PASS (wrote {out}: {nv} variables, {len(cls)} clauses)")
    elif cmd == "eval":
        n, a, cnf, up = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
        s = open(up).read()
        u = [(-1 if ch == '*' else int(ch)) for ch in s if ch == '*' or ch.isdigit()]
        L = len(u)
        true = set()
        for i in range(L):
            win = [u[(i + j) % L] for j in range(n)]
            ks = [j for j in range(n) if win[j] < 0]
            assert len(ks) == 1, "not one wildcard per window"
            k = ks[0]
            true.add(var(n, a, k, tuple(win[:k] + win[k + 1:])))
        nv, cls = read_cnf(cnf)
        bad = sum(1 for c in cls if not any((l > 0 and l in true) or (l < 0 and -l not in true) for l in c))
        print(f"eval {up}: L={L} true vars={len(true)} clauses={len(cls)} falsified={bad}")
        if bad:
            print(f"layer_cnf: FAIL ({bad} clauses of {cnf} are false on the layers of {up})")
            return 1
        print(f"layer_cnf: PASS (the layers of {up} satisfy all {len(cls)} clauses of {cnf})")
    elif cmd == "solve":
        cnf, solver, secs = sys.argv[2], sys.argv[3], float(sys.argv[4])
        proof = sys.argv[5] if len(sys.argv) > 5 else ""
        t0 = time.time()
        child = subprocess.Popen([sys.executable, sys.argv[0], "child", cnf, solver, proof])
        while child.poll() is None:
            if time.time() - t0 > secs:
                child.kill()
                print(f"layer_cnf: FAIL (timeout after {secs}s, child killed)")
                return 1
            time.sleep(0.5)
        print(f"solve wall time {time.time() - t0:.1f}s exit={child.returncode}")
        if child.returncode != 0:
            print(f"layer_cnf: FAIL (solver child exit code {child.returncode})")
            return 1
        print(f"layer_cnf: PASS (solver finished on {cnf}; its verdict is printed above)")
    elif cmd == "child":
        cnf, solver, proof = sys.argv[2], sys.argv[3], sys.argv[4]
        from pysat.solvers import Solver
        nv, cls = read_cnf(cnf)
        t0 = time.time()
        s = Solver(name=solver, bootstrap_with=cls, with_proof=bool(proof))
        res = s.solve()
        print(f"{solver} on {os.path.basename(cnf)}: {'SAT' if res else 'UNSAT'} in {time.time() - t0:.1f}s "
              f"(vars={nv} clauses={len(cls)})")
        if res:
            model = set(l for l in s.get_model() if l > 0)
            bad = sum(1 for c in cls if not any((l > 0 and l in model) or (l < 0 and -l not in model) for l in c))
            print(f"model true vars={len(model)} falsified clauses={bad}")
        elif proof:
            pr = s.get_proof()
            with open(proof, "w", newline="\n") as fh:
                for line in pr:
                    fh.write(line.rstrip("\n") + "\n")
            print(f"proof lines={len(pr)} -> {proof}")
        s.delete()

if __name__ == "__main__":
    sys.exit(main())
