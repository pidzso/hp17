# check_paper_word.py : the (12,2,3) word printed in Example 24 of long/hp17-long.pdf equals a word file.
# usage: python check_paper_word.py long/hp17-long.tex words/example_12_2_3.txt
# Reads the 128 triples x1x2x3 printed in the center environment of Example 24 (label ex:12) of the LaTeX source,
# forms the cyclic word *x1x2x3*x1x2x3..., and compares it with the file symbol by symbol. Standard library only.
import re, sys


def main():
    tex, path = sys.argv[1], sys.argv[2]
    src = open(tex, encoding="utf-8").read()
    k = src.find("\\label{ex:12}")
    if k < 0:
        print("check_paper_word: FAIL (label ex:12 not found in %s)" % tex); return 1
    a = src.find("\\begin{center}", k); b = src.find("\\end{center}", a)
    block = src[a:b]
    triples = []
    for t in re.findall(r"\\texttt\{([^}]*)\}", block):
        triples += t.split()
    bad = [t for t in triples if not re.fullmatch("[01]{3}", t)]
    if bad or len(triples) != 128:
        print("check_paper_word: FAIL (%d triples read, %d malformed)" % (len(triples), len(bad))); return 1
    printed = "".join("*" + t for t in triples)
    word = open(path).read().strip()
    print("printed word: %d triples, %d symbols, starts %s" % (len(triples), len(printed), printed[:24]))
    print("file %s: %d symbols, starts %s" % (path, len(word), word[:24]))
    if printed != word:
        diff = next((i for i in range(min(len(printed), len(word))) if printed[i] != word[i]), min(len(printed), len(word)))
        print("check_paper_word: FAIL (the printed word and %s differ first at position %d)" % (path, diff)); return 1
    print("check_paper_word: PASS (the word printed in Example 24 equals %s, 512 symbols)" % path)
    return 0


sys.exit(main())
