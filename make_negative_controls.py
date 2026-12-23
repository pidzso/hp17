# make_negative_controls.py : writes corrupted copies of shipped files into out/controls/, for the negative controls of the
# README (each must be rejected by its checker). Standard library only.
#   tree_7_3_line_removed.txt     certificates/tree_7_3.txt without line 23 (the fourth line of Table 1)
#   tree_7_3_wrong_witness.txt    line 23 with the window position b_0 = 1 replaced by -1
#   layer_5_5_truncated.drup      the first 20000 lines of certificates/layer_5_5.drup
#   layer_5_5_empty.drup          an empty proof
#   example_12_2_3_changed.txt    words/example_12_2_3.txt with the letter at position 1 changed
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "out", "controls")


def rd(*p):
    return open(os.path.join(HERE, *p), newline="").read()


def wr(name, text):
    with open(os.path.join(OUT, name), "w", newline="") as fh:
        fh.write(text)
    print("wrote out/controls/%s (%d bytes)" % (name, len(text)))


def main():
    os.makedirs(OUT, exist_ok=True)
    lines = rd("certificates", "tree_7_3.txt").splitlines(keepends=True)
    target = ".*.**.. -2 110*0**001* W 0100001 1 -2 0 1 0 0 2\n"
    if lines[22] != target:
        print("make_negative_controls: FAIL (line 23 of tree_7_3.txt is not the expected Table 1 line)"); return 1
    wr("tree_7_3_line_removed.txt", "".join(lines[:22] + lines[23:]))
    wr("tree_7_3_wrong_witness.txt", "".join(lines[:22] + [target.replace("W 0100001 1 -2", "W 0100001 -1 -2")] + lines[23:]))
    proof = rd("certificates", "layer_5_5.drup").splitlines(keepends=True)
    wr("layer_5_5_truncated.drup", "".join(proof[:20000]))
    wr("layer_5_5_empty.drup", "")
    w = rd("words", "example_12_2_3.txt").strip()
    if w[1] not in "01":
        print("make_negative_controls: FAIL (position 1 of the example word is not a letter)"); return 1
    wr("example_12_2_3_changed.txt", w[0] + ("1" if w[1] == "0" else "0") + w[2:] + "\n")
    print("make_negative_controls: PASS (5 corrupted copies written to out/controls)")
    return 0


sys.exit(main())
