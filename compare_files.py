# compare_files.py : byte-for-byte comparison of files, standard library only.
# usage: python compare_files.py A B                 A and B must be identical
#        python compare_files.py --manifest M DIR    every "sha256  name" line of M must match the file DIR/name
import hashlib, os, sys


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for block in iter(lambda: fh.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def main():
    if sys.argv[1] == "--manifest":
        man, d = sys.argv[2], sys.argv[3]
        bad = []; n = 0
        for line in open(man):
            if not line.strip():
                continue
            h, name = line.split()
            p = os.path.join(d, name)
            got = sha(p) if os.path.exists(p) else "missing"
            print("%s %s %s" % (name, got, "ok" if got == h else "MISMATCH (expected %s)" % h))
            n += 1
            if got != h:
                bad.append(name)
        if bad:
            print("compare_files: FAIL (%d of %d files do not match %s: %s)" % (len(bad), n, man, ", ".join(bad))); return 1
        print("compare_files: PASS (all %d files listed in %s match their SHA-256)" % (n, man)); return 0
    a, b = sys.argv[1], sys.argv[2]
    ha, hb = sha(a), sha(b)
    print("%s %d bytes sha256 %s" % (a, os.path.getsize(a), ha))
    print("%s %d bytes sha256 %s" % (b, os.path.getsize(b), hb))
    if ha != hb:
        print("compare_files: FAIL (%s and %s differ)" % (a, b)); return 1
    print("compare_files: PASS (%s and %s are identical)" % (a, b)); return 0


sys.exit(main())
