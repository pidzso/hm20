"""Mutation tests.  Usage: python mutate.py N IN.lean OUT.lean
Writes a copy of IN.lean with mutation N; the copy must not compile."""
import sys

MUT = {
    "1": [("(0, 3), (1, 4), (2, 5)]", "(0, 3), (1, 4), (2, 4)]"),
          ("(2, 3), (2, 4), (2, 5)]", "(2, 3), (2, 4), (0, 1)]"),
          ("(1, 2), (1, 3), (2, 3)]\n\ndef prism", "(1, 2), (1, 3)]\n\ndef prism")],
    "2": [("s(b, q), s(c, r)} : Finset (Sym2 V))) :\n      IsKlee",
           "s(b, q), s(c, q)} : Finset (Sym2 V))) :\n      IsKlee")],
}
n, src, dst = sys.argv[1:]
text = open(src, encoding="utf-8").read()
for old, new in MUT[n]:
    assert text.count(old) == 1, (text.count(old), old)
    text = text.replace(old, new)
    print("mutation", n, ":", old.replace("\n", " "), "->", new.replace("\n", " "))
open(dst, "w", encoding="utf-8", newline="\n").write(text)
