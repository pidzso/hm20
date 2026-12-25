# Lean 4 formalization: graphs with odd degrees and exactly three hamiltonian cycles

One Lean 4 file, `HamCycles.lean`, written by hand; it imports Mathlib only. It contains no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `opaque`, and each of its `#print axioms` lines lists only `propext`, `Classical.choice` and `Quot.sound`. No theorem has a hypothesis that stands for an unproved step.

This README is ASCII: `!=`, `<=`, `in`, `and`, `or`, `exists`, `forall` stand for the logical symbols, `univ` is the set of all vertices, `#A` the number of elements of a finite set A.

## The definitions, clause by clause

- Graph: `G : SimpleGraph V` with `V` a finite type (`Fintype V`), so graphs are finite and simple. "All degrees are odd" is `forall v, Odd (G.degree v)` with Mathlib's degree; "cubic" is `forall v, G.degree v = 3`.
- Subgraphs on a vertex set: paths and cycles are taken relative to a finite set `S` of vertices, so that G - y needs no new vertex type: S = `univ.erase y` (all vertices but y). A hamiltonian path or cycle of the subgraph induced on S is the same as a path or cycle of G whose vertex set is exactly S.
- Hamiltonian cycle: `IsHamCycle G S E` says that E is the edge set of a closed walk of G that is a cycle (Mathlib's `SimpleGraph.Walk.IsCycle`: no repeated edge, no repeated vertex but the common first and last one, not empty) and visits exactly the vertices of S. `hamCycles G S` is the finite set of all such E. A cycle is determined by its edge set, and the edge set does not depend on the starting point or the direction, so `#(hamCycles G S)` is the usual number of hamiltonian cycles, undirected and without a root. `mem_hamCycles_univ` proves that for S = `univ` these are the edge sets of Mathlib's `IsHamiltonianCycle` walks, and `mem_hamCycles_iff_induce` that for every S they are the edge sets of the `IsHamiltonianCycle` walks of Mathlib's induced graph `G.induce S`.
- Hamiltonian path from u to v: `IsHamPath G S u v l` says that the list l has no repetition, its members are exactly the elements of S, consecutive members are adjacent, the first is u and the last is v. `hamPaths G S u v` is the finite set of these lists. The ends are fixed and ordered, so for u != v a path is counted once. `mem_hamPaths_univ` proves that for S = `univ` these are the vertex lists of Mathlib's `IsHamiltonian` walks from u to v. "The last edge is wx" is `[w, x] <:+ l`: the list ends with w, x.
- Union of the hamiltonian cycles: `hcUnion G` is the graph on the same vertex set whose edges are the edges of the hamiltonian cycles of G (so it is spanning by definition).
- Klee-graph: `IsKlee C S` is an inductive definition for graphs C with vertex set S inside V (all edges are inside S). Clause `k4`: S has 4 elements and any two are adjacent. Clause `triangle`: C' is a Klee-graph on S, t is in S with the three neighbours p, q, r, and b, c are two new vertices; C has the edges of C' that do not contain t, the triangle t, b, c, and the edges tp, bq, cr; its vertex set is S with b and c added. Here the name t of the replaced vertex is used again for the triangle vertex joined to p; this is only a choice of names, since each vertex of a new triangle can be given the name of the vertex it replaces. A Klee-graph on the whole vertex set is `IsKlee C univ`. The condition that p, q, r are distinct always holds, as Klee-graphs are cubic.
- Internal: `degOn G S u` is the number of neighbours of u in S, the degree in the induced subgraph; `degOn_univ` says that it is `G.degree u` for S = `univ`.
- On S_y: `OnS C y x` says that x has a neighbour w != y such that the edge xw lies on an odd number of hamiltonian cycles of C - y. Since S_y is the set of edges on an odd number of these cycles, this is "x is on S_y".

## Theorems (all in namespace HM20)

| Lean name | Paper | Meaning |
|---|---|---|
| `even_paths_to_even` | Lemma 2.1, for simple graphs (Theorem 0' of Cameron and Edmonds) | In the subgraph induced on a set of at least 2 vertices, the number of hamiltonian paths that start at r and end at a vertex of even degree is even. Proved by the rotation of paths, no hypothesis on the degrees. |
| `hamPath_parity` | Proposition 2.3 | All degrees of G odd, y != x, xw an edge, w != y: the number of hamiltonian y-x paths with last edge wx is congruent mod 2 to the number of hamiltonian cycles of G - y through xw. |
| `hamConnected_of_deleted_unique` | Step in the proofs of Proposition 3.1 and Theorem A(a) | All degrees of C odd and C - y has exactly one hamiltonian cycle: y is joined to every other vertex by a hamiltonian path of C. |
| `hcUnion_cubic` | Proposition 2.2, second sentence, the properties of C | All degrees of G odd and exactly three hamiltonian cycles: `hcUnion G` is a subgraph of G, every degree in it is 3, and its hamiltonian cycles are exactly those of G. |
| `hcUnion_extra_edge` | Proposition 2.2, second sentence, the edges outside C | An edge yx of G that is not in `hcUnion G` joins two vertices with no hamiltonian path of `hcUnion G` between them. Holds for every G. |
| `eq_hcUnion_of_deleted_unique` | Theorem A(a), first sentence | All degrees of G odd, exactly three hamiltonian cycles, C their union, and C - y has exactly one hamiltonian cycle for every vertex y: G = C, and G is cubic. |
| `klee_cubic` | Proposition 3.1, C is a 3H graph | A Klee-graph is cubic and has exactly three hamiltonian cycles. |
| `klee_deleted_unique` | Proposition 3.1, h(C-y) = 1 | In a Klee-graph C, any two distinct edges at a vertex lie together on exactly one hamiltonian cycle, and C - y has exactly one hamiltonian cycle for every vertex y. |
| `klee_hamConnected` | Proposition 3.1, C is hamilton-connected | Every Klee-graph is hamilton-connected. |
| `eq_hcUnion_of_klee` | Theorem A(a), Klee-graphs | If the union C of the hamiltonian cycles of G is a Klee-graph, then G = C, and G is cubic. No assumption on the degrees of G. |
| `cubic_pair_parity` | Lemma 2.4, first sentence | G cubic, vn1 and vn2 two edges at v: the number of hamiltonian cycles of G through both is congruent mod 2 to the number of all hamiltonian cycles of G. |
| `cubic_deleted_parity` | Lemma 2.4, second sentence (Corollary 1.5 of Thomason) | G cubic: the number of hamiltonian cycles of G - y is congruent mod 2 to that of G, for every vertex y. |
| `threeH_pair_unique` | Lemma 2.7(a), first sentence | G cubic with exactly three hamiltonian cycles: two edges with a common end lie together on exactly one hamiltonian cycle, and every edge lies on exactly two. |
| `hamPath_of_onS` | Statement (1) in Section 2 | All degrees of C odd, y != x, x on S_y: C has a hamiltonian path from y to x. |
| `onS_of_near` | Lemma 6.1(a), first sentence | C cubic with an odd number of hamiltonian cycles, w a neighbour of y: w is on S_y, and so is every neighbour x != y of w. With `hamPath_of_onS` this gives the second sentence. |
| `two_paths_of_not_onS` | Lemma 6.1(b) | C cubic with an odd number of hamiltonian cycles, x != y not on S_y, x' a neighbour of x: C - y has at least two hamiltonian paths from x to x'. |
| `three_vertex_pattern` | Theorem B, first paragraph | All degrees of G odd, exactly three hamiltonian cycles, C their union, y a vertex whose degree in G is not 3: there are x != x', both joined to y in G, such that C has no hamiltonian path from y to x or to x', C - y has none from x to x', x and x' are not adjacent in C, and neither is adjacent in C to y or to a neighbour of y in C (distance at least 3 from y). |
| `mem_hamPaths`, `mem_hamPaths_univ`, `mem_hamCycles`, `mem_hamCycles_univ`, `mem_hamCycles_iff_induce` | none | The definitions agree with Mathlib's, see above. |
| `K4_three`, `prism_three`, `K33_six` | none | Checks by the kernel (`decide +kernel`): K4 has 3 hamiltonian cycles, the prism 3, K_{3,3} 6. |
| `K4_isKlee`, `prism_isKlee` | none | K4 and the prism (K4 with one vertex replaced by a triangle) satisfy `IsKlee`, checked by the kernel. |

## Hypotheses that stand for unformalized steps

None.

## Not formalized

- Theorems A(b), C and D, the second paragraph of Theorem B (it uses two cited results on h(3,2k+1)), and the statements of Sections 2 and 4 to 7 that are not in the table. Of Lemma 2.7 only the first sentence of (a) is formalized.
- Lemma 2.1 for multigraphs; the paper uses it in this generality in Lemma 7.1 only.
- That `IsKlee` does not depend on the names of the vertices; this is the remark on names in the definition of a Klee-graph above.

## How to check

Versions: Lean 4.36.0 (`leanprover/lean4:v4.36.0`), Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a Lake project that depends on that Mathlib, copy this folder to `R/hm20` and run `lake env lean R/hm20/HamCycles.lean` from the project root. The expected output is 27 lines, one for each `#print axioms` command, each of the form `'HM20.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, with no error and no warning; the exit status is 0. Run time: about 3 minutes; several GB of memory are needed.

Mutation tests: `python gen/mutate.py N IN.lean OUT.lean` writes a copy with mutation N, and the copy must fail to compile. N = 1 changes one edge in the prism and in K_{3,3} and deletes one edge of K4: the five kernel checks fail. N = 2 joins the triangle vertex c to q in place of r in the definition of a Klee-graph: the kernel finds that the prism does not satisfy the changed definition (`prism_isKlee`), and the induction over Klee-graphs no longer fits its lemma, so `klee_cubic`, `klee_deleted_unique`, `klee_hamConnected` and `eq_hcUnion_of_klee` lose their proofs.

Brute-force check: `python gen/check_small.py` (standard library only, a few seconds) counts the hamiltonian cycles of the three small graphs by brute force and tests the statement of `hamPath_parity` on all 1024 labelled graphs of order 6 with odd degrees (61440 cases, no violation; a sample of graphs with even degrees violates it, as a control).
