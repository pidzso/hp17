# check_register_functions.py : the register construction for d = 3..dmax with several spanning trees each, tested by check_phi
# (admissibility, the hypothesis of the lift: (S), G_phi strongly connected, period 2). Controls: functions that must fail.
# Also the functions printed in Examples 24 and 25 of long/hp17-long.pdf, and the number of admissible functions on d bits
# for d = 1..4, by testing all 2^(2^d) functions. Standard library only.
# usage: python check_register_functions.py dmax seeds
import sys, os, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
_b = importlib.util.spec_from_file_location("build_binary_upcycle", os.path.join(HERE, "build_binary_upcycle.py"))
B = importlib.util.module_from_spec(_b); _b.loader.exec_module(B)
lim = B.lim


def main():
    dmax, seeds = int(sys.argv[1]), int(sys.argv[2]); lim.apply()
    bad = []; counts = {}
    for d in range(3, dmax + 1):
        good = 0; distinct = set()
        for seed in range(seeds):
            phi, ncyc, clens, forced = B.make_phi(d, seed)
            ok, msg = B.check_phi(d, phi)
            good += ok; distinct.add(tuple(phi)); lim.tick()
        if good != seeds:
            bad.append("d=%d: %d of %d trees fail" % (d, seeds - good, seeds))
        print("d=%d: %d CCR cycles, %d/%d trees give (star) + strongly connected + period 2, %d distinct phi  [%.1f s]" % (d, ncyc, good, seeds, len(distinct), lim.elapsed()), flush=True)
    # controls that must fail
    controls = []
    for d in (2, 3, 4, 5):
        par = [bin(x).count("1") & 1 for x in range(1 << d)]
        controls.append(("parity d=%d" % d, B.check_phi(d, par)))
    controls.append(("d=2 phi=1001", B.check_phi(2, [1, 0, 0, 1])))
    controls.append(("d=3 constant-on-halves phi=00001111", B.check_phi(3, [0, 0, 0, 0, 1, 1, 1, 1])))
    for name, res in controls:
        print("control %s: %s" % (name, res))
        if res[0]:
            bad.append("control %s accepted" % name)
    # the functions printed in Examples 24 (d=3) and 25 (d=4), values at 0...0, ..., 1...1 (x_1 most significant)
    for name, tt in (("Example 24", "10110010"), ("Example 25", "1011100000011101")):
        res = B.check_phi(len(tt).bit_length() - 1, [int(c) for c in tt])
        print("%s phi=%s: %s" % (name, tt, res))
        if not res[0]:
            bad.append("%s not admissible" % name)
    # exhaustive d=2,3,4: how many phi satisfy the hypothesis at all
    for d in (1, 2, 3, 4):
        n = 1 << d; cnt = 0
        for code in range(1 << n):
            phi = [(code >> i) & 1 for i in range(n)]
            if B.check_phi(d, phi)[0]:
                cnt += 1
            if not (code & 1023):
                lim.tick()
        print("all Boolean functions on %d bits: %d satisfy the hypothesis of the lift" % (d, cnt))
        counts[d] = cnt
    if counts[2] != 0 or counts[1] == 0 or counts[3] == 0 or counts[4] == 0:
        bad.append("admissible counts %s contradict Proposition 22" % counts)
    if bad:
        print("check_register_functions: FAIL (%s)" % "; ".join(bad)); sys.exit(1)
    print("check_register_functions: PASS (all trees admissible for d=3..%d, %d controls rejected, Examples 24 and 25 admissible, admissible functions on d=1..4 bits: %s)"
          % (dmax, len(controls), ", ".join(str(counts[d]) for d in (1, 2, 3, 4))))


main()
