# build_8_4_2.py : an (8,4,2) upcycle, i.e. n = 8, four letters, two wildcards in every window. Standard library only.
# usage: python build_8_4_2.py out/example_8_4_2.txt
# A window of length 8 is read as two rows of length 4. Its columns (x,y) are coloured by the bit ((x+y) mod 4) // 2, and the
# windows whose colour word is one of the eight windows of the cycle 001*110* are taken as the edges of a digraph on words of
# length 7. An Euler circuit of that digraph spells the cyclic word. Test the result with check_upcycle.py or verify_upcycle.py.
import itertools, sys
from collections import defaultdict


def main(path):
    cols = {b: [(x, y) for x in range(4) for y in range(4) if ((x + y) % 4) // 2 == b] for b in (0, 1)}
    cycle = "001*110*"
    edges = set()
    for i in range(8):
        for ch in itertools.product(*[[("*", "*")] if c == "*" else cols[int(c)] for c in (cycle * 2)[i:i + 4]]):
            edges.add(tuple(str(t[0]) for t in ch) + tuple(str(t[1]) for t in ch))
    out, indeg = defaultdict(list), defaultdict(int)
    for e in sorted(edges):
        out[e[:-1]].append(e)
        indeg[e[1:]] += 1
    if any(len(out.get(v, [])) != indeg.get(v, 0) for v in set(out) | set(indeg)):
        print("build_8_4_2: FAIL (the digraph is not balanced)")
        return 1
    stack, circuit = [(min(out), None)], []
    while stack:
        v, e = stack[-1]
        if out.get(v):
            f = out[v].pop()
            stack.append((f[1:], f))
        else:
            stack.pop()
            circuit.append(e)
    circuit = [e for e in reversed(circuit) if e is not None]
    if len(circuit) != len(edges) or len(edges) != 4 ** 6:
        print("build_8_4_2: FAIL (no Euler circuit through all %d edges)" % len(edges))
        return 1
    with open(path, "w", newline="\n") as fh:
        fh.write("".join(e[0] for e in circuit) + "\n")
    print("build_8_4_2: PASS (Euler circuit through all %d edges, word written to %s)" % (len(edges), path))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
