# frame_classes.py : the classes of d-subsets of Z_n under rotation and reflection, and a check that a list of
# frames contains exactly one member of every class. Standard library only.
# usage: python frame_classes.py n d [F1 F2 ...]       each F is a comma-separated list of residues, e.g. 0,1,2
import itertools, sys


def orbit(F, n):
    return {tuple(sorted((sign * x + s) % n for x in F)) for s in range(n) for sign in (1, -1)}


def main():
    n, d = int(sys.argv[1]), int(sys.argv[2])
    given = [tuple(sorted(int(x) for x in a.split(","))) for a in sys.argv[3:]]
    seen = set(); classes = []
    for F in itertools.combinations(range(n), d):
        if F not in seen:
            o = orbit(F, n); seen |= o; classes.append((F, len(o), o))
    total = sum(sz for _, sz, _ in classes)
    for F, sz, _ in classes:
        print("class of %s: %d frames" % (list(F), sz))
    print("%d classes, %d frames in all (C(%d,%d) = %d)" % (len(classes), total, n, d, len(list(itertools.combinations(range(n), d)))))
    if given:
        hits = [sum(1 for G in given if G in o) for _, _, o in classes]
        if any(h != 1 for h in hits) or len(given) != len(classes):
            print("frame_classes: FAIL (the %d given frames do not meet every class exactly once: %s)" % (len(given), hits)); return 1
        print("frame_classes: PASS (n=%d d=%d: %d classes; the %d given frames meet each class exactly once)" % (n, d, len(classes), len(given)))
        return 0
    print("frame_classes: PASS (n=%d d=%d: %d classes)" % (n, d, len(classes)))
    return 0


sys.exit(main())
