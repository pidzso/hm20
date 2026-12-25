# Supplementary programs for "Graphs with all degrees odd and exactly three hamiltonian cycles"

This folder belongs to the paper `hm20.tex`, `hm20.pdf`. A 3H graph is a cubic graph with exactly three hamiltonian cycles; an odd 3H graph is a graph with all degrees odd and exactly three hamiltonian cycles, and its hc-union C is the graph formed by their edges. The paper proves that an odd 3H graph equals C if C is a Klee-graph, or more generally if C - y has exactly one hamiltonian cycle for every vertex y (Theorem A(a)), and if C is obtained from copies of K4 and of the generalized Petersen graphs GP(6m+3,2) by merging (Theorem A(b)); that if the graph is not cubic, then C has vertices y, x, x' with no hamiltonian path from y to x or x' in C and none from x to x' in C - y (Theorem B); that mergers of 3H graphs without null pairs create neither null pairs nor new bad pairs, and that a smallest 3H graph with a bad pair or a null pair has no non-trivial 3-edge-cut and at least 34 vertices (Theorem C); and that no cubic graph of girth 4 with 34 vertices has exactly three hamiltonian cycles (Theorem D). It also describes the hamiltonian paths of the two sides of a 4-edge-cut of a 3H graph (Propositions 7.2 and 7.3). Only Proposition 5.1 (GP(6m+3,2) has no null pair and no bad pair) rests on a computation of the paper; Theorem A(b), the bound in Theorem C(b) and Corollary 5.2 use it, the last two together with an enumeration cited there. The programs here do this computation, and they check the numbers of Example 2.6 and Figure 2. All other statements are proved by hand in the paper or cited there, and there is no program for them.

Requirements: Python 3 (the runs below used 3.14.11; standard library only) and Go 1.27 (1.27.5; standard library only). Run every command from this folder. Every program computes in one thread (the Go compiler and runtime may use more). The last line of the output is `PASS` (exit status 0) or `FAIL` (exit status 1; `go run` adds the line `exit status 1`). A command passes if its output has the expected text. The commands marked "control" must end with `FAIL`.

## Proposition 5.1 (used in Theorem A(b), Theorem C(b), Corollary 5.2)

By Proposition 2.3, a null pair (y,x) is one for which the numbers pi_e(y,x) of hamiltonian paths from y to x with last edge e and the numbers l_e(y,x) of spanning lollipops with end y and branch vertex x that arrive at x by e, for the three edges e at x, are all even; a bad pair is one for which the three numbers pi_e(y,x) are 0. The programs print these six numbers in one line for each pair, for example `six n=9 y=u0 x=v4 pi v2:0 u4:2 v6:4 l v2:1 u4:3 v6:3`, where e is given by its end other than x. The numbers of null pairs and bad pairs are the numbers of vertices x, for the given y.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 5.1, last paragraph of the proof: n = 9, 15, 21 | the six numbers for y = u_0, v_0 and all x, edges processed one after the other | `python edge_sweep.py gp 9 15 21` | six lines `GP(n,2) y=...: ... vertices x, null pairs 0, bad pairs 0`, then `PASS` | 18 s |
| control: null pairs and bad pairs must be found | the same for GP(8,2) and GP(10,2) | `python edge_sweep.py gp 8 10` | null pairs 7, 15, 19, 19 and bad pairs 0, 1, 6, 6 (n = 8, y = u0, v0; n = 10, y = u0, v0), then `FAIL` | 7 s |
| Proposition 5.1, n = 9, 15, 21; Section 8, Verification | the six numbers by listing the hamiltonian paths from y one by one | `go -C path_list run . 9 15 21` | six lines with `null pairs 0, bad pairs 0`, then `PASS` | 4 s |
| control: null pairs and bad pairs must be found | the same for GP(8,2) and GP(10,2) | `go -C path_list run . 8 10` | null pairs 7, 15, 19, 19 and bad pairs 0, 1, 6, 6, then `FAIL` | 1 s |
| Section 8, Verification: the two programs agree | runs both programs and compares their six numbers for all 242 pairs (y,x) with n = 8, 9, 10, 15, 21 | `python compare.py 8 9 10 15 21` | `pairs (y,x): 242 expected, 242 from edge_sweep.py, 242 from path_list; 0 differ`, then `PASS` | 22 s |
| control: a changed number must be found | the same after one number of the first program is increased by 1 | `python compare.py --change 8 9 10 15 21` | one line `different: ...`, then `...; 1 differ` and `FAIL` | 22 s |
| Proposition 5.1, first paragraph of the proof: the strips | the states of the strips of lengths 2 and 8 modulo 2, and the supports for lengths 5 and 11, edges processed one after the other | `python edge_sweep.py strip 6` | `states of lengths 2 and 8 equal modulo 2: True`, `supports of lengths 5 and 11 equal: True`, `PASS` | 1 s |
| control: 5 is not a period | the same for lengths 2 and 7, 5 and 10 | `python edge_sweep.py strip 5` | both lines with `False`, then `FAIL` | 3 s |
| Proposition 5.1, the strips; Section 8, Verification | the same, vertices processed one after the other | `python vertex_sweep.py 6` | `states of lengths 2 and 8 equal modulo 2: True`, `supports of lengths 5 and 11 equal: True`, `PASS` | 2 s |
| control: 5 is not a period | the same for lengths 2 and 7, 5 and 10 | `python vertex_sweep.py 5` | both lines with `False`, then `FAIL` | 1 s |

`edge_sweep.py`, `path_list` and `vertex_sweep.py` share no code. They differ in method: `edge_sweep.py` decides for one edge after the other whether it is used and keeps the number of ways to reach each situation; `path_list` lists the hamiltonian paths themselves, finds S_y by listing the hamiltonian cycles of GP(n,2) - y, and counts null pairs by the definition with S_y; `vertex_sweep.py` chooses at one vertex after the other the edge that is not used and keeps the pairs of open edges that are joined. For each strip, `edge_sweep.py` and `vertex_sweep.py` also print the number of path systems and the numbers of patterns with a positive and with an odd number, in the same words.

## Example 2.6 and Figure 2

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Example 2.6, Figure 2 | C = GP(9,2), y = u_0: number of hamiltonian cycles of C - y, the edges of S_y, the vertices that S_y misses, the numbers l_e(y,v_4) | `go -C path_list run . example u0` | 3 hamiltonian cycles; `S_y has 15 edges, one cycle: true`; the 15 edges; `S_y is the set of thick edges of Figure 2: true`; missed vertices `[v4 v5]`; `l_e(y,v4): e=v4v2: 1, e=v4u4: 3, e=v4v6: 3`; `PASS` | 3 s |
| control: another vertex | the same for y = v_0 | `go -C path_list run . example v0` | 5 hamiltonian cycles, `one cycle: false`, another set of edges, then `FAIL` | 2 s |

## Folders and files

`hm20.tex` and `hm20.pdf`: the paper. `edge_sweep.py`, `vertex_sweep.py`: the two Python programs above. `path_list/`: the Go program (`main.go`, `go.mod`). `compare.py`: runs `edge_sweep.py` and `path_list` and compares their output. `lean/`: the Lean files.

## Lean formalization

`lean/HamCycles.lean` contains Lean 4 proofs, with Mathlib, of Lemma 2.1 (for simple graphs), the second sentence of Proposition 2.2, Proposition 2.3, Lemma 2.4, the first sentence of Lemma 2.7(a), Proposition 3.1, Theorem A(a), statement (1) of Section 2, Lemma 6.1 and the first paragraph of Theorem B. `lean/README.md` explains the definitions, lists every theorem with its statement in the paper, says what is not formalized and how to check the file, and describes the two scripts in `lean/gen/`.

## Exact arithmetic

All programs count with exact integers. No floating-point number is used.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The paper is not covered by it.
