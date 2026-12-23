# check_example24_data.py: the word and its packed form in lean/HP17/Example24.lean are the shipped word.
# usage (from the package folder): python lean/check_example24_data.py words/example_12_2_3.txt lean/HP17/Example24.lean
# The Lean file holds the word twice: as the string `exampleWord` and as the number `W` with two bits per
# symbol (0, 1, and 2 for the wildcard *), symbol k at bits 2k and 2k+1. Lean proves `W = encode exampleWord`;
# this program checks that both equal the content of the word file. Standard library only.
import re, sys

word = open(sys.argv[1]).read().strip()
lean = open(sys.argv[2], encoding="utf-8").read()
m1 = re.search(r'def exampleWord : String :=\s*"([^"]*)"', lean)
m2 = re.search(r"def W : ℕ := (\d+)", lean)
ok = bool(m1 and m2)
if ok:
    packed = sum({"*": 2, "0": 0, "1": 1}[c] << (2 * k) for k, c in enumerate(word))
    ok = m1.group(1) == word and int(m2.group(1)) == packed and len(word) == 512
if ok:
    print(f"check_example24_data: PASS (exampleWord and W in {sys.argv[2]} equal {sys.argv[1]}, {len(word)} symbols)")
    sys.exit(0)
print(f"check_example24_data: FAIL ({sys.argv[2]} does not hold the word of {sys.argv[1]})")
sys.exit(1)
