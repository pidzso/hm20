import Mathlib

/-!
Graphs in which every vertex has odd degree and which have exactly three hamiltonian cycles.
All graphs are simple graphs on a finite type `V`.  To speak about vertex-deleted subgraphs
without changing the vertex type, paths and cycles are taken relative to a vertex set `S`:
a hamiltonian path or cycle of the subgraph induced on `S` is a path or cycle of `G` whose
vertex set is exactly `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace HM20

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Definitions -/

/-- `l` lists, in order, the vertices of a hamiltonian path from `u` to `v` of the subgraph of `G`
induced on `S`: no repetition, the members are exactly the elements of `S`, consecutive vertices
are adjacent, the first vertex is `u`, the last one is `v`. -/
structure IsHamPath (G : SimpleGraph V) (S : Finset V) (u v : V) (l : List V) : Prop where
  nodup : l.Nodup
  mem : ∀ w, w ∈ l ↔ w ∈ S
  chain : l.IsChain G.Adj
  head : l.head? = some u
  last : l.getLast? = some v

open Classical in
/-- The finite set of the hamiltonian paths from `u` to `v` of the subgraph induced on `S`. -/
noncomputable def hamPaths (G : SimpleGraph V) (S : Finset V) (u v : V) : Finset (List V) :=
  {l ∈ S.toList.permutations.toFinset | IsHamPath G S u v l}

/-- `E` is the edge set of a hamiltonian cycle of the subgraph of `G` induced on `S`: the edge set
of a cycle of `G` (Mathlib's `SimpleGraph.Walk.IsCycle`) whose vertex set is `S`. -/
def IsHamCycle (G : SimpleGraph V) (S : Finset V) (E : Finset (Sym2 V)) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ (∀ w, w ∈ p.support ↔ w ∈ S) ∧ E = p.edges.toFinset

open Classical in
/-- The finite set of the hamiltonian cycles of the subgraph induced on `S`, each given by its
edge set, so that neither the starting point nor the direction counts. -/
noncomputable def hamCycles (G : SimpleGraph V) (S : Finset V) : Finset (Finset (Sym2 V)) :=
  {E | IsHamCycle G S E}

/-- The union of the hamiltonian cycles of `G`, as a spanning subgraph. -/
def hcUnion (G : SimpleGraph V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ E ∈ hamCycles G univ, e ∈ E}

theorem mem_hamPaths {G : SimpleGraph V} {S : Finset V} {u v : V} {l : List V} :
    l ∈ hamPaths G S u v ↔ IsHamPath G S u v l := by
  classical
  simp only [hamPaths, mem_filter, List.mem_toFinset, List.mem_permutations, and_iff_right_iff_imp]
  intro h
  rw [List.perm_ext_iff_of_nodup h.nodup S.nodup_toList]
  simpa using h.mem

theorem mem_hamCycles {G : SimpleGraph V} {S : Finset V} {E : Finset (Sym2 V)} :
    E ∈ hamCycles G S ↔ IsHamCycle G S E := by
  classical simp [hamCycles]

/-- For `S` the whole vertex set the cycles are Mathlib's hamiltonian cycles. -/
theorem mem_hamCycles_univ {G : SimpleGraph V} {E : Finset (Sym2 V)} :
    E ∈ hamCycles G univ ↔
      ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧ E = p.edges.toFinset := by
  rw [mem_hamCycles]
  constructor
  · rintro ⟨u, p, hp, hS, hE⟩
    exact ⟨u, p, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2
      ⟨hp, fun w => (hS w).2 (mem_univ w)⟩, hE⟩
  · rintro ⟨u, p, hp, hE⟩
    exact ⟨u, p, hp.isCycle, fun w => by simp [hp.mem_support w], hE⟩

/-- For any `S` the cycles are Mathlib's hamiltonian cycles of the induced subgraph `G.induce S`,
with their edges read as edges of `G`. -/
theorem mem_hamCycles_iff_induce {G : SimpleGraph V} {S : Finset V} {E : Finset (Sym2 V)} :
    E ∈ hamCycles G S ↔
      ∃ (u : (S : Set V)) (p : (G.induce (S : Set V)).Walk u u), p.IsHamiltonianCycle ∧
        E = (p.edges.map (Sym2.map Subtype.val)).toFinset := by
  rw [mem_hamCycles]
  have he : ∀ (a b : (S : Set V)) (q : (G.induce (S : Set V)).Walk a b),
      (q.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).edges =
        q.edges.map (Sym2.map Subtype.val) := fun _ _ _ => SimpleGraph.Walk.edges_map ..
  have hs : ∀ (a b : (S : Set V)) (q : (G.induce (S : Set V)).Walk a b),
      (q.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).support =
        q.support.map Subtype.val := fun _ _ _ => SimpleGraph.Walk.support_map ..
  constructor
  · rintro ⟨u, p, hp, hS, hE⟩
    have hw : ∀ x ∈ p.support, x ∈ (S : Set V) := fun x hx => (hS x).1 hx
    have hm := p.map_induce hw
    refine ⟨_, p.induce _ hw, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
      constructor
      · rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective
          (f := (SimpleGraph.Embedding.induce (S : Set V)).toHom) Subtype.val_injective, hm]
        exact hp
      · intro w
        rw [SimpleGraph.Walk.support_induce, List.mem_attachWith]
        exact (hS w).2 w.2
    · exact hE.trans (congrArg List.toFinset
        ((congrArg SimpleGraph.Walk.edges hm).symm.trans (he _ _ _)))
  · rintro ⟨u, p, hp, hE⟩
    refine ⟨u, p.map (SimpleGraph.Embedding.induce (S : Set V)).toHom,
      hp.isCycle.map Subtype.val_injective, fun w => ?_, ?_⟩
    · refine (iff_of_eq (congrArg (w ∈ ·) (hs _ _ p))).trans ?_
      rw [List.mem_map]
      constructor
      · rintro ⟨x, -, rfl⟩
        exact x.2
      · exact fun hw => ⟨⟨w, hw⟩, hp.mem_support _, rfl⟩
    · exact hE.trans (congrArg List.toFinset (he _ _ p).symm)

/-! ### Edges of a vertex list -/

/-- The set of the edges between consecutive members of a list. -/
def pathEdges : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: l => insert s(a, b) (pathEdges (b :: l))

omit [Fintype V] in
theorem mem_of_mem_pathEdges {l : List V} {e : Sym2 V} (he : e ∈ pathEdges l) :
    ∀ w ∈ e, w ∈ l := by
  induction l with
  | nil => simp [pathEdges] at he
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges] at he
    | cons b l =>
      simp only [pathEdges, mem_insert] at he
      rcases he with rfl | he
      · intro w hw
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> simp
      · intro w hw
        exact List.mem_cons_of_mem _ (ih he w hw)

omit [Fintype V] in
theorem pathEdges_concat (l : List V) (a b : V) :
    pathEdges (l ++ [a, b]) = insert s(a, b) (pathEdges (l ++ [a])) := by
  induction l with
  | nil => simp [pathEdges]
  | cons c l ih =>
    cases l with
    | nil => simpa [pathEdges] using Finset.pair_comm _ _
    | cons d l =>
      simp only [List.cons_append, pathEdges] at ih ⊢
      rw [ih, Finset.insert_comm]

omit [Fintype V] in
theorem pathEdges_reverse (l : List V) : pathEdges l.reverse = pathEdges l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have : (a :: b :: l).reverse = l.reverse ++ [b, a] := by simp
      rw [this, pathEdges_concat, pathEdges, ← ih, List.reverse_cons, Sym2.eq_swap]

omit [Fintype V] in
theorem pathEdges_inj {x : V} {l l' : List V} (h : (x :: l).Nodup) (h' : (x :: l').Nodup)
    (he : pathEdges (x :: l) = pathEdges (x :: l')) : l = l' := by
  induction l generalizing x l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b l' =>
      have : s(x, b) ∈ pathEdges (x :: b :: l') := by simp [pathEdges]
      rw [← he] at this
      simp [pathEdges] at this
  | cons a l ih =>
    cases l' with
    | nil =>
      have : s(x, a) ∈ pathEdges (x :: a :: l) := by simp [pathEdges]
      rw [he] at this
      simp [pathEdges] at this
    | cons b l' =>
      have hx : x ∉ a :: l := (List.nodup_cons.1 h).1
      have hx' : x ∉ b :: l' := (List.nodup_cons.1 h').1
      have n1 : ∀ c, s(x, c) ∉ pathEdges (a :: l) := fun c hc =>
        hx (mem_of_mem_pathEdges hc x (by simp))
      have n2 : ∀ c, s(x, c) ∉ pathEdges (b :: l') := fun c hc =>
        hx' (mem_of_mem_pathEdges hc x (by simp))
      have hab : a = b := by
        have : s(x, a) ∈ pathEdges (x :: b :: l') := by rw [← he]; simp [pathEdges]
        simp only [pathEdges, mem_insert, n2, or_false] at this
        have hxa : x ≠ a := fun hc => hx (by simp [hc])
        have hxb : x ≠ b := fun hc => hx' (by simp [hc])
        simp only [Sym2.eq_iff] at this
        rcases this with h1 | h1
        · exact h1.2
        · exact absurd h1.2.symm hxa
      subst hab
      have : pathEdges (a :: l) = pathEdges (a :: l') := by
        simp only [pathEdges] at he
        rw [← Finset.erase_insert (n1 a), he, Finset.erase_insert (n2 a)]
      rw [ih (List.nodup_cons.1 h).2 (List.nodup_cons.1 h').2 this]

omit [Fintype V] in
theorem walk_edges {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.edges.toFinset = pathEdges p.support := by
  induction p with
  | nil => simp [pathEdges]
  | cons h p ih =>
    cases p with
    | nil => simp [pathEdges]
    | cons h' p =>
      rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, ih]
      simp [SimpleGraph.Walk.support_cons, pathEdges]

omit [Fintype V] [DecidableEq V] in
theorem exists_walk {G : SimpleGraph V} {l : List V} {u v : V} (hc : l.IsChain G.Adj)
    (hu : l.head? = some u) (hv : l.getLast? = some v) : ∃ p : G.Walk u v, p.support = l := by
  induction l generalizing u with
  | nil => simp at hu
  | cons a l ih =>
    obtain rfl : a = u := by simpa using hu
    cases l with
    | nil =>
      obtain rfl : a = v := by simpa using hv
      exact ⟨.nil, rfl⟩
    | cons b l =>
      rw [List.isChain_cons_cons] at hc
      obtain ⟨p, hp⟩ := ih hc.2 rfl (by simpa using hv)
      exact ⟨.cons hc.1 p, by simp [hp]⟩

omit [Fintype V] [DecidableEq V] in
theorem walk_head {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : p.support.head? = some u := by
  cases p <;> simp

omit [Fintype V] [DecidableEq V] in
theorem walk_last {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.getLast? = some v := by
  rw [List.getLast?_eq_some_getLast p.support_ne_nil, SimpleGraph.Walk.getLast_support]

/-- For `S` the whole vertex set the path lists are the supports of Mathlib's hamiltonian paths. -/
theorem mem_hamPaths_univ {G : SimpleGraph V} {u v : V} {l : List V} :
    l ∈ hamPaths G univ u v ↔ ∃ p : G.Walk u v, p.IsHamiltonian ∧ p.support = l := by
  rw [mem_hamPaths]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk h.chain h.head h.last
    refine ⟨p, ?_, hp⟩
    rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support,
      SimpleGraph.Walk.isPath_def, hp]
    exact ⟨h.nodup, fun w => (h.mem w).2 (mem_univ w)⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.isPath.support_nodup, fun w => by simp [hp.mem_support w],
      p.isChain_adj_support, walk_head p, walk_last p⟩

/-! ### Cutting a cycle open at a vertex -/

/-- The hamiltonian cycles on `W + v` are the hamiltonian paths on `W` between two distinct
neighbours of `v`, closed through `v`. -/
theorem rooted {G : SimpleGraph V} {W : Finset V} {v : V} (hv : v ∉ W) {E : Finset (Sym2 V)} :
    IsHamCycle G (insert v W) E ↔ ∃ h e m, h ≠ e ∧ IsHamPath G W h e m ∧ G.Adj v h ∧ G.Adj v e ∧
      E = insert s(v, h) (insert s(v, e) (pathEdges m)) := by
  constructor
  · rintro ⟨u, p, hp, hS, rfl⟩
    have hvp : v ∈ p.support := (hS v).2 (mem_insert_self _ _)
    have hE : p.edges.toFinset = (p.rotate v hvp).edges.toFinset := by
      ext e
      simp only [List.mem_toFinset]
      exact (p.rotate_edges v hvp).mem_iff.symm
    have hq := hp.rotate hvp
    have hS' : ∀ w, w ∈ (p.rotate v hvp).support ↔ w ∈ insert v W := fun w => by
      rw [SimpleGraph.Walk.mem_support_rotate_iff, hS]
    rw [hE]
    generalize p.rotate v hvp = q at hq hS'
    clear hE hvp hS hp p
    cases q with
    | nil => simp at hq
    | @cons _ h _ hadj q =>
      rw [SimpleGraph.Walk.cons_isCycle_iff] at hq
      obtain ⟨hq, hne⟩ := hq
      rcases List.eq_nil_or_concat q.support with h0 | ⟨m, z, hm⟩
      · exact absurd h0 q.support_ne_nil
      rw [List.concat_eq_append] at hm
      have hz : z = v := by
        have := walk_last q
        rw [hm] at this
        simpa using this
      subst hz
      have hnd := hq.support_nodup
      rw [hm] at hnd
      have hzm : z ∉ m := by
        intro hc
        exact (List.disjoint_of_nodup_append hnd) hc (by simp)
      have hch := q.isChain_adj_support
      rw [hm] at hch
      rcases List.eq_nil_or_concat m with rfl | ⟨m', e, hm'⟩
      · have := walk_head q
        rw [hm] at this
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
        exact absurd hadj (by rw [this]; exact G.loopless.irrefl _)
      rw [List.concat_eq_append] at hm'
      have hed : q.edges.toFinset = insert s(z, e) (pathEdges m) := by
        rw [walk_edges, hm, hm', List.append_assoc]
        exact (pathEdges_concat m' e z).trans (by rw [Sym2.eq_swap])
      have hhead : m.head? = some h := by
        have := walk_head q
        rw [hm] at this
        rw [hm'] at this ⊢
        cases m' <;> simpa using this
      have hlast : m.getLast? = some e := by rw [hm']; simp
      refine ⟨h, e, m, ?_, ⟨(List.nodup_append.1 hnd).1, ?_, ?_, hhead, hlast⟩, hadj, ?_, ?_⟩
      · rintro rfl
        apply hne
        rw [← List.mem_toFinset, hed]
        simp
      · intro w
        have := hS' w
        rw [SimpleGraph.Walk.support_cons, hm] at this
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, mem_insert] at this
        by_cases hw : w = z
        · subst hw; exact ⟨fun h => absurd h hzm, fun h => absurd h hv⟩
        · simpa [hw] using this
      · exact (List.isChain_append.1 hch).1
      · exact ((List.isChain_append.1 hch).2.2 e (by rw [hlast]; rfl) z (by simp)).symm
      · rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, hed]
  · rintro ⟨h, e, m, hne, hm, hh, he, rfl⟩
    have hvm : v ∉ m := fun hc => hv ((hm.mem v).1 hc)
    have hch : (m ++ [v]).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hm.chain, by simp, ?_⟩
      intro x hx y hy
      rw [hm.last] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx; subst hy
      exact he.symm
    have hhd : (m ++ [v]).head? = some h := by
      have := hm.head
      cases m with
      | nil => simp at this
      | cons a m => simpa using this
    obtain ⟨q, hq⟩ := exists_walk hch hhd (by simp : (m ++ [v]).getLast? = some v)
    have hed : q.edges.toFinset = insert s(v, e) (pathEdges m) := by
      obtain ⟨m', hm'⟩ : ∃ m', m = m' ++ [e] := by
        have := hm.last
        rw [List.getLast?_eq_some_iff] at this
        exact this
      rw [walk_edges, hq, hm', List.append_assoc]
      exact (pathEdges_concat m' e v).trans (by rw [Sym2.eq_swap])
    refine ⟨v, .cons hh q, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def, hq]
      refine ⟨?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hm.nodup, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        rintro rfl
        exact hvm ha
      · rw [← List.mem_toFinset, hed, mem_insert, not_or]
        refine ⟨?_, fun hc => hvm (mem_of_mem_pathEdges hc v (by simp))⟩
        intro hc
        simp only [Sym2.eq_iff] at hc
        rcases hc with h1 | h1
        · exact hne h1.2
        · exact hne (h1.2.trans h1.1)
    · intro w
      rw [SimpleGraph.Walk.support_cons, hq]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, mem_insert, hm.mem w]
      tauto
    · rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, hed]

/-! ### Hamiltonian paths with one fixed end: the rotation argument -/

open Classical in
/-- The degree of `u` in the subgraph of `G` induced on `S` (for `u ∈ S`). -/
noncomputable def degOn (G : SimpleGraph V) (S : Finset V) (u : V) : ℕ := #{w ∈ S | G.Adj u w}

/-- Reverse the part of the list after the first occurrence of `v`. -/
def rot (v : V) : List V → List V
  | [] => []
  | a :: l => if a = v then a :: l.reverse else a :: rot v l

omit [Fintype V] in
theorem rot_rot (v : V) (l : List V) : rot v (rot v l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = v
    · simp [rot, h]
    · simp [rot, h, ih]

omit [Fintype V] in
theorem rot_perm (v : V) (l : List V) : (rot v l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    by_cases h : a = v
    · simp only [rot, h, ite_true]
      exact (List.reverse_perm l).cons _
    · simp only [rot, h, ite_false]
      exact ih.cons _

omit [Fintype V] in
theorem rot_head (v : V) (l : List V) : (rot v l).head? = l.head? := by
  cases l with
  | nil => rfl
  | cons a l => by_cases h : a = v <;> simp [rot, h]

omit [Fintype V] in
theorem rot_split {v : V} {l₁ : List V} (l₂ : List V) (h : v ∉ l₁) :
    rot v (l₁ ++ v :: l₂) = l₁ ++ v :: l₂.reverse := by
  induction l₁ with
  | nil => simp [rot]
  | cons a l₁ ih =>
    simp only [List.mem_cons, not_or] at h
    simp [rot, Ne.symm h.1, ih h.2]

theorem split_at {G : SimpleGraph V} {W : Finset V} {r e v : V} {l : List V}
    (h : IsHamPath G W r e l) (hv : v ∈ W) (hadj : G.Adj e v) :
    ∃ l₁ x l₂, v ∉ l₁ ∧ l = l₁ ++ v :: x :: l₂ := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((h.mem v).2 hv)
  have hn := h.nodup
  rw [List.nodup_append] at hn
  have h1 : v ∉ l₁ := fun hc => hn.2.2 v hc v (by simp) rfl
  cases l₂ with
  | nil =>
    have := h.last
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at this
    subst this
    exact absurd hadj (G.loopless.irrefl _)
  | cons x l₂ => exact ⟨l₁, x, l₂, h1, rfl⟩

theorem rot_isHamPath {G : SimpleGraph V} {W : Finset V} {r e v : V} {l : List V}
    (h : IsHamPath G W r e l) (hv : v ∈ W) (hadj : G.Adj e v) :
    ∃ e', IsHamPath G W r e' (rot v l) ∧ G.Adj e' v := by
  obtain ⟨l₁, x, l₂, h1, rfl⟩ := split_at h hv hadj
  have hp := rot_perm v (l₁ ++ v :: x :: l₂)
  have hc := h.chain
  rw [List.isChain_append_cons_cons] at hc
  have hr := rot_split (x :: l₂) h1
  refine ⟨x, ⟨hp.nodup_iff.2 h.nodup, fun w => by rw [hp.mem_iff, h.mem], ?_, ?_, ?_⟩, hc.2.1.symm⟩
  · rw [hr, List.isChain_split]
    refine ⟨hc.1, ?_⟩
    rw [List.isChain_cons]
    constructor
    · intro y hy
      have hl := h.last
      simp only [List.head?_reverse, Option.mem_def] at hy
      rw [List.getLast?_append, List.getLast?_cons_cons, hy] at hl
      simp only [Option.some_or, Option.some.injEq] at hl
      subst hl
      exact hadj.symm
    · rw [List.isChain_reverse]
      exact hc.2.2.imp fun _ _ h => h.symm
  · rw [rot_head]; exact h.head
  · rw [hr]
    exact List.getLast?_eq_some_iff.2 ⟨l₁ ++ v :: l₂.reverse, by simp⟩

theorem rot_fixed {G : SimpleGraph V} {W : Finset V} {r e : V} {l : List V}
    (h : IsHamPath G W r e l) (hW : 2 ≤ #W) :
    ∃ a ∈ W, ∀ v ∈ W, (G.Adj e v ∧ rot v l = l) ↔ v = a := by
  have hlen : l.length = #W := by
    rw [← List.toFinset_card_of_nodup h.nodup]
    congr 1
    ext w
    simp [h.mem]
  obtain ⟨m, rfl⟩ := List.getLast?_eq_some_iff.1 h.last
  rcases List.eq_nil_or_concat m with rfl | ⟨m, a, rfl⟩
  · simp at hlen; omega
  rw [List.concat_eq_append] at h hlen ⊢
  have he : m ++ [a] ++ [e] = m ++ a :: [e] := by simp
  rw [he] at h ⊢
  have hn := h.nodup
  rw [List.nodup_append] at hn
  have ham : a ∉ m := fun hc => hn.2.2 a hc a (by simp) rfl
  have hc := h.chain
  rw [List.isChain_append_cons_cons] at hc
  refine ⟨a, (h.mem a).1 (by simp), fun v hv => ⟨?_, ?_⟩⟩
  · rintro ⟨hadj, hf⟩
    obtain ⟨l₁, x, l₂, h1, hl⟩ := split_at h hv hadj
    rw [hl, rot_split _ h1] at hf
    have hf := List.append_cancel_left hf
    simp only [List.cons.injEq, true_and] at hf
    have hn2 := h.nodup
    rw [hl, List.nodup_append] at hn2
    have hn3 := (List.nodup_cons.1 (List.nodup_cons.1 hn2.2.1).2).1
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₃, z, rfl⟩
    · have := congrArg List.reverse hl
      simp at this
      exact this.2.1.symm
    · exfalso
      rw [List.concat_eq_append] at hf hn3
      simp at hf hn3
      exact hn3.2 hf.1.symm
  · rintro rfl
    exact ⟨hc.2.1.symm, by rw [rot_split _ ham]; rfl⟩

/-- Theorem 0' of Cameron and Edmonds for the subgraph induced on `W`, `|W| ≥ 2`: the number of
hamiltonian paths that start at `r` and end at a vertex of even degree is even. -/
theorem even_paths_to_even (G : SimpleGraph V) {W : Finset V} (hW : 2 ≤ #W) (r : V)
    [DecidablePred fun u => Even (degOn G W u)] :
    Even (∑ u ∈ W with Even (degOn G W u), #(hamPaths G W r u)) := by
  classical
  let P : Finset (List V) := W.biUnion fun e => hamPaths G W r e
  have hP : ∀ l, l ∈ P ↔ ∃ e, IsHamPath G W r e l := by
    intro l
    simp only [P, mem_biUnion, mem_hamPaths]
    constructor
    · rintro ⟨e, -, h⟩; exact ⟨e, h⟩
    · rintro ⟨e, h⟩
      exact ⟨e, (h.mem e).1 (List.mem_of_getLast? h.last), h⟩
  let A : List V → V → Prop := fun l v => ∃ e, l.getLast? = some e ∧ G.Adj e v
  let F : List V → ℕ := fun l => #{v ∈ W | A l v ∧ rot v l ≠ l}
  have hF : ∀ l e, IsHamPath G W r e l → F l + 1 = degOn G W e := by
    intro l e h
    obtain ⟨a, ha, hu⟩ := rot_fixed h hW
    have hA : ∀ v, A l v ↔ G.Adj e v := fun v => by simp [A, h.last]
    have h1 : ({v ∈ W | A l v ∧ rot v l ≠ l} : Finset V) = ({w ∈ W | G.Adj e w} : Finset V).erase a := by
      ext v
      simp only [mem_filter, mem_erase, hA]
      constructor
      · rintro ⟨hv, h2, h3⟩
        exact ⟨fun hc => h3 ((hu v hv).2 hc).2, hv, h2⟩
      · rintro ⟨h1, hv, h2⟩
        exact ⟨hv, h2, fun hc => h1 ((hu v hv).1 ⟨h2, hc⟩)⟩
    have h2 : a ∈ ({w ∈ W | G.Adj e w} : Finset V) := mem_filter.2 ⟨ha, ((hu a ha).2 rfl).1⟩
    change #{v ∈ W | A l v ∧ rot v l ≠ l} + 1 = _
    rw [h1, card_erase_add_one h2]
    unfold degOn
    congr
  let D : Finset (List V × V) := {x ∈ P ×ˢ W | A x.1 x.2 ∧ rot x.2 x.1 ≠ x.1}
  have hD : Even (#D) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun x _ => (rot x.2 x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x _; decide
    · intro x hx _ hc
      exact (mem_filter.1 hx).2.2 (congrArg Prod.fst hc)
    · intro x hx
      obtain ⟨hx1, ⟨e, he, hadj⟩, hx3⟩ := mem_filter.1 hx
      obtain ⟨hl, hv⟩ := mem_product.1 hx1
      obtain ⟨e', h'⟩ := (hP _).1 hl
      obtain rfl : e' = e := by
        have := h'.last
        rw [he] at this
        simpa using this.symm
      obtain ⟨f, hf, hfa⟩ := rot_isHamPath h' hv hadj
      refine mem_filter.2 ⟨mem_product.2 ⟨(hP _).2 ⟨f, hf⟩, hv⟩, ⟨f, hf.last, hfa⟩, ?_⟩
      simp only [rot_rot]
      exact fun hc => hx3 hc.symm
    · intro x _
      simp [rot_rot]
  have hDF : #D = ∑ l ∈ P, F l := by
    simp only [D, F, card_filter, sum_product]
  rw [hDF, Finset.even_sum_iff_even_card_odd] at hD
  have hset : ({l ∈ P | Odd (F l)} : Finset (List V)) =
      ({u ∈ W | Even (degOn G W u)} : Finset V).biUnion fun u => hamPaths G W r u := by
    ext l
    simp only [mem_filter, mem_biUnion, mem_hamPaths, hP]
    constructor
    · rintro ⟨⟨e, h⟩, ho⟩
      refine ⟨e, ⟨(h.mem e).1 (List.mem_of_getLast? h.last), ?_⟩, h⟩
      rw [← hF l e h]
      exact ho.add_one
    · rintro ⟨e, ⟨-, he⟩, h⟩
      refine ⟨⟨e, h⟩, ?_⟩
      rw [← hF l e h] at he
      rcases Nat.even_or_odd (F l) with h' | h'
      · exact absurd he (Nat.not_even_iff_odd.2 h'.add_one)
      · exact h'
  rw [hset, card_biUnion] at hD
  · convert hD
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    have h1 := (mem_hamPaths.1 h1).last
    rw [(mem_hamPaths.1 h2).last] at h1
    exact hab (by simpa using h1.symm)

/-! ### Numbers of paths and cycles -/

theorem IsHamPath.first_mem {G : SimpleGraph V} {W : Finset V} {u v : V} {l : List V}
    (h : IsHamPath G W u v l) : u ∈ W :=
  (h.mem u).1 (List.mem_of_head? h.head)

theorem IsHamPath.last_mem {G : SimpleGraph V} {W : Finset V} {u v : V} {l : List V}
    (h : IsHamPath G W u v l) : v ∈ W :=
  (h.mem v).1 (List.mem_of_getLast? h.last)

theorem IsHamPath.reverse {G : SimpleGraph V} {W : Finset V} {u v : V} {l : List V}
    (h : IsHamPath G W u v l) : IsHamPath G W v u l.reverse where
  nodup := List.nodup_reverse.2 h.nodup
  mem := fun w => by rw [List.mem_reverse, h.mem]
  chain := by
    rw [List.isChain_reverse]
    exact h.chain.imp fun _ _ h => h.symm
  head := by rw [List.head?_reverse, h.last]
  last := by rw [List.getLast?_reverse, h.head]

theorem card_hamPaths_symm (G : SimpleGraph V) (W : Finset V) (u v : V) :
    #(hamPaths G W u v) = #(hamPaths G W v u) :=
  Finset.card_nbij' List.reverse List.reverse
    (fun _ hl => mem_hamPaths.2 (mem_hamPaths.1 hl).reverse)
    (fun _ hl => mem_hamPaths.2 (mem_hamPaths.1 hl).reverse)
    (fun l _ => l.reverse_reverse) (fun l _ => l.reverse_reverse)

theorem hamPaths_eq_empty_of_notMem {G : SimpleGraph V} {W : Finset V} {u v : V} (h : u ∉ W) :
    hamPaths G W u v = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hl => h (mem_hamPaths.1 hl).first_mem

theorem IsHamPath.length_eq {G : SimpleGraph V} {W : Finset V} {u v : V} {l : List V}
    (h : IsHamPath G W u v l) : l.length = #W := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  congr 1
  ext w
  simp [h.mem]

theorem hamPaths_self {G : SimpleGraph V} {W : Finset V} (hW : 2 ≤ #W) (u : V) :
    hamPaths G W u u = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
  have h := mem_hamPaths.1 hl
  have hlen := h.length_eq
  match l, h, hlen with
  | [], h, _ => simpa using h.head
  | [a], _, hlen => simp at hlen; omega
  | a :: b :: l, h, _ =>
    have h1 : a = u := by simpa using h.head
    have h2 := h.last
    rw [List.getLast?_cons_cons] at h2
    have h3 := List.mem_of_getLast? h2
    rw [← h1] at h3
    exact (List.nodup_cons.1 h.nodup).1 h3

/-- The edges at `v` of the cycle obtained by closing a path through `v`. -/
theorem edge_mem_close {G : SimpleGraph V} {W : Finset V} {v h e : V} {m : List V} (hv : v ∉ W)
    (hm : IsHamPath G W h e m) (w : V) :
    s(v, w) ∈ insert s(v, h) (insert s(v, e) (pathEdges m)) ↔ w = h ∨ w = e := by
  have h1 : s(v, w) ∉ pathEdges m := fun hc =>
    hv ((hm.mem v).1 (mem_of_mem_pathEdges hc v (by simp)))
  have hh : v ≠ h := fun hc => hv (hc ▸ hm.first_mem)
  have he : v ≠ e := fun hc => hv (hc ▸ hm.last_mem)
  simp only [mem_insert, h1, or_false, Sym2.eq_iff, true_and]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · exact absurd h.1 hh
    · exact Or.inr h
    · exact absurd h.1 he
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

theorem card_cycles_through_pair (G : SimpleGraph V) {W : Finset V} {v n₁ n₂ : V} (hv : v ∉ W)
    (hn : n₁ ≠ n₂) (h₁ : G.Adj v n₁) (h₂ : G.Adj v n₂) :
    #{E ∈ hamCycles G (insert v W) | s(v, n₁) ∈ E ∧ s(v, n₂) ∈ E} = #(hamPaths G W n₁ n₂) := by
  symm
  refine Finset.card_bij (fun m _ => insert s(v, n₁) (insert s(v, n₂) (pathEdges m))) ?_ ?_ ?_
  · intro m hm
    have hm := mem_hamPaths.1 hm
    rw [mem_filter, mem_hamCycles, rooted hv]
    exact ⟨⟨n₁, n₂, m, hn, hm, h₁, h₂, rfl⟩, by simp, by simp⟩
  · intro m hm m' hm' heq
    have hm := mem_hamPaths.1 hm
    have hm' := mem_hamPaths.1 hm'
    have key : ∀ k, IsHamPath G W n₁ n₂ k → pathEdges k =
        {e ∈ insert s(v, n₁) (insert s(v, n₂) (pathEdges k)) | v ∉ e} := by
      intro k hk
      ext e
      simp only [mem_filter, mem_insert]
      constructor
      · intro he
        exact ⟨Or.inr (Or.inr he), fun hc => hv ((hk.mem v).1 (mem_of_mem_pathEdges he v hc))⟩
      · rintro ⟨h | h | h, hc⟩
        · exact absurd (by rw [h]; simp) hc
        · exact absurd (by rw [h]; simp) hc
        · exact h
    have hp : pathEdges m = pathEdges m' := by
      rw [key m hm, key m' hm']
      rw [heq]
    have c1 := hm.head
    have c2 := hm'.head
    have d1 := hm.nodup
    have d2 := hm'.nodup
    cases m with
    | nil => simp at c1
    | cons a m =>
      cases m' with
      | nil => simp at c2
      | cons b m' =>
        obtain rfl : a = n₁ := by simpa using c1
        obtain rfl : b = a := by simpa using c2
        rw [pathEdges_inj d1 d2 hp]
  · intro E hE
    rw [mem_filter, mem_hamCycles, rooted hv] at hE
    obtain ⟨⟨h, e, m, hne, hm, hh, he, rfl⟩, h1, h2⟩ := hE
    rw [edge_mem_close hv hm] at h1 h2
    rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · exact absurd rfl hn
      · exact ⟨m, mem_hamPaths.2 hm, rfl⟩
    · rcases h2 with rfl | rfl
      · exact ⟨m.reverse, mem_hamPaths.2 hm.reverse, by rw [pathEdges_reverse, Finset.insert_comm]⟩
      · exact absurd rfl hn

/-- A hamiltonian cycle uses exactly two edges at `v`. -/
theorem two_edges_at {G : SimpleGraph V} {W : Finset V} {v : V} (hv : v ∉ W)
    {E : Finset (Sym2 V)} (hE : E ∈ hamCycles G (insert v W)) :
    ∃ h e, h ≠ e ∧ h ∈ W ∧ e ∈ W ∧ G.Adj v h ∧ G.Adj v e ∧ ∀ w, s(v, w) ∈ E ↔ w = h ∨ w = e := by
  rw [mem_hamCycles, rooted hv] at hE
  obtain ⟨h, e, m, hne, hm, hh, he, rfl⟩ := hE
  exact ⟨h, e, hne, hm.first_mem, hm.last_mem, hh, he, edge_mem_close hv hm⟩

open Classical in
theorem card_cycles_through_edge (G : SimpleGraph V) {W : Finset V} {v n : V} (hv : v ∉ W)
    (hW : 2 ≤ #W) (hn : G.Adj v n) :
    #{E ∈ hamCycles G (insert v W) | s(v, n) ∈ E} =
      ∑ e ∈ W with G.Adj v e, #(hamPaths G W n e) := by
  rw [← Finset.sum_erase (a := n) _ (by rw [hamPaths_self hW]; rfl)]
  have : ({E ∈ hamCycles G (insert v W) | s(v, n) ∈ E} : Finset (Finset (Sym2 V))) =
      (({e ∈ W | G.Adj v e} : Finset V).erase n).biUnion fun e =>
        {E ∈ hamCycles G (insert v W) | s(v, n) ∈ E ∧ s(v, e) ∈ E} := by
    ext E
    simp only [mem_filter, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨hE, h1⟩
      obtain ⟨h, e, hne, hhW, heW, hh, he, hw⟩ := two_edges_at hv hE
      rcases (hw n).1 h1 with rfl | rfl
      · exact ⟨e, ⟨hne.symm, heW, he⟩, hE, h1, (hw e).2 (Or.inr rfl)⟩
      · exact ⟨h, ⟨hne, hhW, hh⟩, hE, h1, (hw h).2 (Or.inl rfl)⟩
    · rintro ⟨e, -, hE, h1, -⟩
      exact ⟨hE, h1⟩
  rw [this, card_biUnion]
  · refine Finset.sum_congr rfl fun e he => ?_
    simp only [mem_filter, mem_erase] at he
    exact card_cycles_through_pair G hv he.1.symm hn he.2.2
  · intro a ha b hb hab
    simp only [coe_erase, coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at ha hb
    rw [Function.onFun, Finset.disjoint_left]
    intro E h1 h2
    simp only [mem_filter] at h1 h2
    obtain ⟨h, e, hne, -, -, -, -, hw⟩ := two_edges_at hv h1.1
    have e1 := (hw n).1 h1.2.1
    have e2 := (hw a).1 h1.2.2
    have e3 := (hw b).1 h2.2.2
    have ha' := ha.2
    have hb' := hb.2
    grind

theorem degOn_insert (G : SimpleGraph V) [DecidableRel G.Adj] {W : Finset V} {s : V} (hs : s ∉ W)
    (u : V) : degOn G (insert s W) u = degOn G W u + if G.Adj u s then 1 else 0 := by
  classical
  unfold degOn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hs])]
  · simp

theorem degOn_univ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degOn G univ v = G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  unfold degOn
  congr 1
  ext w
  simp

/-- If all degrees are odd, every edge lies on an even number of hamiltonian cycles. -/
theorem even_cycles_through_edge (G : SimpleGraph V) {W : Finset V} {v n : V} (hv : v ∉ W)
    (hW : 2 ≤ #W) (hn : G.Adj v n) (hodd : ∀ u ∈ W, Odd (degOn G (insert v W) u)) :
    Even #{E ∈ hamCycles G (insert v W) | s(v, n) ∈ E} := by
  classical
  rw [card_cycles_through_edge G hv hW hn]
  convert even_paths_to_even G hW n using 1
  refine Finset.sum_congr (Finset.filter_congr fun u hu => ?_) fun _ _ => rfl
  have h := hodd u hu
  rw [degOn_insert G hv] at h
  rw [G.adj_comm]
  by_cases ha : G.Adj u v
  · simp only [ha, ite_true, true_iff] at h ⊢
    rcases Nat.even_or_odd (degOn G W u) with h' | h'
    · exact h'
    · exact absurd h'.add_one (Nat.not_even_iff_odd.2 h)
  · simp only [ha, ite_false, false_iff, add_zero] at h ⊢
    exact Nat.not_even_iff_odd.2 h

/-! ### The parity of the number of hamiltonian paths with a given last edge -/

open Classical in
theorem card_paths_last_edge (G : SimpleGraph V) {W : Finset V} {x y w : V} (hy : y ∉ insert x W)
    (hx : x ∉ W) (hw : w ∈ W) (hxw : G.Adj x w) :
    #{l ∈ hamPaths G (insert y (insert x W)) y x | [w, x] <:+ l} =
      ∑ e ∈ W with G.Adj y e, #(hamPaths G W w e) := by
  have hyx : y ≠ x := fun h => hy (by simp [h])
  have hyW : y ∉ W := fun h => hy (by simp [h])
  have hinj : Function.Injective fun m : List V => y :: (m.reverse ++ [x]) := by
    intro m m' h
    simpa using h
  have : ({l ∈ hamPaths G (insert y (insert x W)) y x | [w, x] <:+ l} : Finset (List V)) =
      ({e ∈ W | G.Adj y e} : Finset V).biUnion fun e =>
        (hamPaths G W w e).image fun m => y :: (m.reverse ++ [x]) := by
    ext l
    simp only [mem_filter, mem_biUnion, mem_image, mem_hamPaths]
    constructor
    · rintro ⟨h, k, rfl⟩
      cases k with
      | nil =>
        have := h.head
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
        exact absurd (this ▸ hw) hyW
      | cons a k =>
        obtain rfl : a = y := by simpa using h.head
        have hn := h.nodup
        have hc := h.chain
        have hm := h.mem
        have he : a :: k ++ [w, x] = a :: ((k ++ [w]) ++ [x]) := by simp
        rw [he] at hn hc hm ⊢
        rw [List.nodup_cons, List.nodup_append] at hn
        rw [List.isChain_cons, List.isChain_append] at hc
        obtain ⟨e, hhe⟩ : ∃ e, (k ++ [w]).head? = some e := by cases k <;> simp
        have hp : IsHamPath G W e w (k ++ [w]) := by
          refine ⟨hn.2.1, fun z => ?_, hc.2.1, hhe, by simp⟩
          have hz := hm z
          constructor
          · intro h1
            have h2 := hz.1 (List.mem_cons_of_mem _ (List.mem_append_left _ h1))
            rw [mem_insert, mem_insert] at h2
            rcases h2 with rfl | rfl | h2
            · exact absurd (List.mem_append_left _ h1) hn.1
            · exact absurd rfl (hn.2.2.2 _ h1 z (by simp))
            · exact h2
          · intro h1
            have h2 := hz.2 (by simp [h1])
            rw [List.mem_cons, List.mem_append] at h2
            rcases h2 with rfl | h2 | h2
            · exact absurd h1 hyW
            · exact h2
            · rw [List.mem_singleton] at h2
              exact absurd (h2 ▸ h1) hx
        refine ⟨e, ⟨hp.first_mem, hc.1 e ?_⟩, (k ++ [w]).reverse, hp.reverse, ?_⟩
        · rw [List.head?_append, hhe]; rfl
        · rw [List.reverse_reverse]
    · rintro ⟨e, ⟨he, hye⟩, m, hm, rfl⟩
      have hr := hm.reverse
      refine ⟨⟨?_, ?_, ?_, rfl, ?_⟩, ?_⟩
      · rw [List.nodup_cons, List.nodup_append]
        refine ⟨?_, hr.nodup, by simp, ?_⟩
        · rw [List.mem_append, hr.mem, List.mem_singleton]
          tauto
        · intro a ha b hb hab
          rw [List.mem_singleton] at hb
          rw [hr.mem, hab, hb] at ha
          exact hx ha
      · intro z
        rw [List.mem_cons, List.mem_append, hr.mem, List.mem_singleton, mem_insert, mem_insert]
        tauto
      · rw [List.isChain_cons, List.isChain_append]
        refine ⟨?_, hr.chain, by simp, ?_⟩
        · intro z hz
          rw [List.head?_append, hr.head] at hz
          simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hz
          exact hz ▸ hye
        · intro a ha b hb
          rw [hr.last] at ha
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
          subst ha; subst hb
          exact hxw.symm
      · exact List.getLast?_eq_some_iff.2 ⟨y :: m.reverse, by simp⟩
      · obtain ⟨k, hk⟩ := List.getLast?_eq_some_iff.1 hr.last
        exact ⟨y :: k, by rw [hk]; simp⟩
  rw [this, card_biUnion]
  · exact Finset.sum_congr rfl fun e _ => Finset.card_image_of_injective _ hinj
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [mem_image, mem_hamPaths] at h1 h2
    obtain ⟨m, hm, rfl⟩ := h1
    obtain ⟨m', hm', h⟩ := h2
    have := hinj h
    subst this
    have h3 := hm.last
    rw [hm'.last] at h3
    exact hab (by simpa using h3.symm)

theorem hamPath_parity_on (G : SimpleGraph V) {W : Finset V} {x y w : V} (hy : y ∉ insert x W)
    (hx : x ∉ W) (hW : 2 ≤ #W) (hw : w ∈ W) (hxw : G.Adj x w)
    (hodd : ∀ u ∈ W, Odd (degOn G (insert y (insert x W)) u)) :
    #{l ∈ hamPaths G (insert y (insert x W)) y x | [w, x] <:+ l} ≡
      #{E ∈ hamCycles G (insert x W) | s(x, w) ∈ E} [MOD 2] := by
  classical
  rw [card_paths_last_edge G hy hx hw hxw, card_cycles_through_edge G hx hW hxw]
  have hev := even_paths_to_even G hW w
  have hfil : ∀ u ∈ W, Even (degOn G W u) ↔ ¬(G.Adj y u ↔ G.Adj x u) := by
    intro u hu
    have h := hodd u hu
    rw [degOn_insert G hy, degOn_insert G hx] at h
    rw [G.adj_comm y, G.adj_comm x]
    by_cases h1 : G.Adj u y <;> by_cases h2 : G.Adj u x <;>
      simp only [h1, h2, ite_true, ite_false, not_true_eq_false, iff_false, iff_true, iff_self,
        not_false_eq_true] at h ⊢ <;>
      simp only [Nat.odd_iff, Nat.even_iff] at h ⊢ <;> omega
  rw [Finset.filter_congr hfil] at hev
  have hsum : (∑ e ∈ W with G.Adj y e, #(hamPaths G W w e)) +
      ∑ e ∈ W with G.Adj x e, #(hamPaths G W w e) =
      (∑ e ∈ W with ¬(G.Adj y e ↔ G.Adj x e), #(hamPaths G W w e)) +
        2 * ∑ e ∈ W with (G.Adj y e ∧ G.Adj x e), #(hamPaths G W w e) := by
    simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : G.Adj y u <;> by_cases h2 : G.Adj x u <;> simp [h1, h2, two_mul]
  rw [Nat.even_iff] at hev
  unfold Nat.ModEq
  omega

/-- Let all degrees of `G` be odd, `y ≠ x`, and `xw` an edge with `w ≠ y`.  The number of
hamiltonian paths of `G` from `y` to `x` whose last edge is `wx` is congruent mod 2 to the number
of hamiltonian cycles of `G - y` that contain the edge `xw`. -/
theorem hamPath_parity (G : SimpleGraph V) [DecidableRel G.Adj] (hodd : ∀ v, Odd (G.degree v))
    {x y w : V} (hyx : y ≠ x) (hxw : G.Adj x w) (hwy : w ≠ y) :
    #{l ∈ hamPaths G univ y x | [w, x] <:+ l} ≡
      #{E ∈ hamCycles G (univ.erase y) | s(x, w) ∈ E} [MOD 2] := by
  have h1 : insert x ((univ.erase y).erase x) = univ.erase y :=
    Finset.insert_erase (by simp [hyx.symm])
  have h2 : insert y (univ.erase y) = (univ : Finset V) := Finset.insert_erase (mem_univ y)
  have hw : w ∈ (univ.erase y).erase x := by simp [hwy, hxw.ne']
  have hW : 2 ≤ #((univ.erase y).erase x) := by
    have e1 := Finset.card_erase_add_one (mem_univ y)
    have e2 := Finset.card_erase_add_one (show x ∈ univ.erase y by simp [hyx.symm])
    have e3 : 0 < #((univ.erase y).erase x) := Finset.card_pos.2 ⟨w, hw⟩
    have e4 := G.even_card_odd_degree_vertices
    rw [Finset.filter_true_of_mem fun v _ => hodd v, Nat.even_iff] at e4
    omega
  have := hamPath_parity_on G (W := (univ.erase y).erase x) (x := x) (y := y) (w := w)
    (by rw [h1]; simp) (by simp) hW hw hxw
    (fun u _ => by rw [h1, h2, degOn_univ]; exact hodd u)
  rwa [h1, h2] at this

/-! ### Graphs with odd degrees and exactly three hamiltonian cycles -/

theorem IsHamCycle.transfer {G H : SimpleGraph V} {S : Finset V} {E : Finset (Sym2 V)}
    (h : IsHamCycle G S E) (hE : ∀ e ∈ E, e ∈ H.edgeSet) : IsHamCycle H S E := by
  obtain ⟨u, p, hp, hS, rfl⟩ := h
  have h' : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => hE e (List.mem_toFinset.2 he)
  exact ⟨u, p.transfer H h', hp.transfer h', fun w => by rw [SimpleGraph.Walk.support_transfer, hS],
    by rw [SimpleGraph.Walk.edges_transfer]⟩

theorem IsHamCycle.subset_edgeSet {G : SimpleGraph V} {S : Finset V} {E : Finset (Sym2 V)}
    (h : IsHamCycle G S E) : ∀ e ∈ E, e ∈ G.edgeSet := by
  obtain ⟨u, p, hp, hS, rfl⟩ := h
  exact fun e he => p.edges_subset_edgeSet (List.mem_toFinset.1 he)

theorem hcUnion_adj {G : SimpleGraph V} {u v : V} :
    (hcUnion G).Adj u v ↔ ∃ E ∈ hamCycles G univ, s(u, v) ∈ E := by
  unfold hcUnion
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · exact fun h => h.1
  · rintro ⟨E, hE, he⟩
    have : G.Adj u v := (mem_hamCycles.1 hE).subset_edgeSet _ he
    exact ⟨⟨E, hE, he⟩, this.ne⟩

theorem hcUnion_le (G : SimpleGraph V) : hcUnion G ≤ G := by
  intro u v h
  obtain ⟨E, hE, he⟩ := hcUnion_adj.1 h
  exact (mem_hamCycles.1 hE).subset_edgeSet _ he

/-- The union of the hamiltonian cycles of `G` has the same hamiltonian cycles as `G`. -/
theorem hamCycles_hcUnion (G : SimpleGraph V) :
    hamCycles (hcUnion G) univ = hamCycles G univ := by
  ext E
  constructor
  · intro h
    have h := mem_hamCycles.1 h
    exact mem_hamCycles.2 (h.transfer fun e he =>
      SimpleGraph.edgeSet_mono (hcUnion_le G) (h.subset_edgeSet e he))
  · intro h
    refine mem_hamCycles.2 ((mem_hamCycles.1 h).transfer fun e he => ?_)
    induction e using Sym2.ind with
    | _ a b => exact hcUnion_adj.2 ⟨E, h, he⟩

theorem two_le_card_of_hamCycle {G : SimpleGraph V} {W : Finset V} {v : V} (hv : v ∉ W)
    (h : 0 < #(hamCycles G (insert v W))) : 2 ≤ #W := by
  obtain ⟨E, hE⟩ := Finset.card_pos.1 h
  obtain ⟨a, b, hab, ha, hb, -⟩ := two_edges_at hv hE
  exact Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩

open Classical in
/-- With odd degrees and exactly three hamiltonian cycles, exactly three edges at each vertex lie
on a hamiltonian cycle. -/
theorem three_used_edges (G : SimpleGraph V) {W : Finset V} {v : V} (hv : v ∉ W)
    (h3 : #(hamCycles G (insert v W)) = 3) (hodd : ∀ u ∈ W, Odd (degOn G (insert v W) u)) :
    #{n ∈ W | ∃ E ∈ hamCycles G (insert v W), s(v, n) ∈ E} = 3 := by
  have hW : 2 ≤ #W := two_le_card_of_hamCycle (G := G) hv (by rw [h3]; norm_num)
  let c : V → ℕ := fun n => #{E ∈ hamCycles G (insert v W) | s(v, n) ∈ E}
  have hsum : ∑ n ∈ W, c n = 6 := by
    have h1 : ∑ n ∈ W, c n = ∑ E ∈ hamCycles G (insert v W), #{n ∈ W | s(v, n) ∈ E} := by
      simp only [c, Finset.card_filter]
      exact Finset.sum_comm
    have h2 : ∀ E ∈ hamCycles G (insert v W), #{n ∈ W | s(v, n) ∈ E} = 2 := by
      intro E hE
      obtain ⟨a, b, hab, ha, hb, -, -, hw⟩ := two_edges_at hv hE
      have : ({n ∈ W | s(v, n) ∈ E} : Finset V) = {a, b} := by
        ext n
        simp only [mem_filter, hw, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨ha, Or.inl rfl⟩
          · exact ⟨hb, Or.inr rfl⟩
      rw [this, Finset.card_pair hab]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, h3]
    rfl
  have hc : ∀ n ∈ W, (∃ E ∈ hamCycles G (insert v W), s(v, n) ∈ E) → c n = 2 := by
    rintro n hn ⟨E, hE, he⟩
    have hadj : G.Adj v n := (mem_hamCycles.1 hE).subset_edgeSet _ he
    have h1 : 0 < c n := Finset.card_pos.2 ⟨E, mem_filter.2 ⟨hE, he⟩⟩
    have h2 : c n ≤ 3 := h3 ▸ Finset.card_filter_le _ _
    have h4 := even_cycles_through_edge G hv hW hadj hodd
    change Even (c n) at h4
    rw [Nat.even_iff] at h4
    omega
  have hc0 : ∀ n ∈ W, ¬(∃ E ∈ hamCycles G (insert v W), s(v, n) ∈ E) → c n = 0 := by
    intro n hn h
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun E hE => h ?_)
    exact ⟨E, (mem_filter.1 hE).1, (mem_filter.1 hE).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not W
    (fun n => ∃ E ∈ hamCycles G (insert v W), s(v, n) ∈ E),
    Finset.sum_congr rfl (fun n hn => hc n (mem_filter.1 hn).1 (mem_filter.1 hn).2),
    Finset.sum_congr rfl (fun n hn => hc0 n (mem_filter.1 hn).1 (mem_filter.1 hn).2)] at hsum
  simp only [Finset.sum_const, smul_eq_mul, mul_zero, add_zero] at hsum
  omega

/-- If all degrees of `G` are odd and `G` has exactly three hamiltonian cycles, the union of these
cycles is a cubic spanning subgraph, and its hamiltonian cycles are exactly those of `G`. -/
theorem hcUnion_cubic (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (hcUnion G).Adj]
    (hodd : ∀ v, Odd (G.degree v)) (h3 : #(hamCycles G univ) = 3) :
    hcUnion G ≤ G ∧ (∀ v, (hcUnion G).degree v = 3) ∧
      hamCycles (hcUnion G) univ = hamCycles G univ := by
  classical
  refine ⟨hcUnion_le G, fun v => ?_, hamCycles_hcUnion G⟩
  have hi : insert v (univ.erase v) = (univ : Finset V) := Finset.insert_erase (mem_univ v)
  have h := three_used_edges G (W := univ.erase v) (v := v) (by simp) (by rw [hi]; exact h3)
    (fun u _ => by rw [hi, degOn_univ]; exact hodd u)
  rw [hi] at h
  rw [← h, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext n
  simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_erase, mem_univ, and_true]
  rw [← hcUnion_adj]
  exact ⟨fun h => ⟨h.ne', h⟩, fun h => h.2⟩

/-- Adding an edge that joins the ends of a hamiltonian path closes a hamiltonian cycle: an edge
of `G` outside the union of the hamiltonian cycles joins two vertices with no hamiltonian path
between them in that union. -/
theorem hcUnion_extra_edge (G : SimpleGraph V) {x y : V} (hG : G.Adj y x)
    (hn : ¬(hcUnion G).Adj y x) : hamPaths (hcUnion G) univ y x = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun l hl => hn ?_
  have h := mem_hamPaths.1 hl
  have hle := hcUnion_le G
  match l, h with
  | [], h => simpa using h.head
  | [a], h =>
    have h1 : a = y := by simpa using h.head
    have h2 : a = x := by simpa using h.last
    exact absurd hG (by rw [← h1, ← h2]; exact G.loopless.irrefl _)
  | a :: b :: m, h =>
    obtain rfl : a = y := by simpa using h.head
    have hc := h.chain
    rw [List.isChain_cons_cons] at hc
    by_cases hbx : b = x
    · subst hbx; exact hc.1
    have hnd := List.nodup_cons.1 h.nodup
    have hp : IsHamPath G (univ.erase a) b x (b :: m) := by
      refine ⟨hnd.2, fun w => ?_, hc.2.imp fun _ _ h => hle h, rfl, ?_⟩
      · have := (h.mem w).2 (mem_univ w)
        rw [List.mem_cons] at this
        simp only [mem_erase, mem_univ, and_true]
        constructor
        · rintro hw rfl; exact hnd.1 hw
        · exact fun hw => this.resolve_left hw
      · have := h.last
        rwa [List.getLast?_cons_cons] at this
    have hE := (rooted (G := G) (W := univ.erase a) (v := a) (by simp)).2
      ⟨b, x, b :: m, hbx, hp, hle hc.1, hG, rfl⟩
    rw [Finset.insert_erase (mem_univ a)] at hE
    exact hcUnion_adj.2 ⟨_, mem_hamCycles.2 hE, by simp⟩

/-- If all degrees of `C` are odd and `C - y` has exactly one hamiltonian cycle for every vertex
`y`, any two distinct vertices of `C` are joined by a hamiltonian path. -/
theorem hamConnected_of_deleted_unique (C : SimpleGraph V) [DecidableRel C.Adj]
    (hodd : ∀ v, Odd (C.degree v)) {y : V} (h1 : #(hamCycles C (univ.erase y)) = 1) {x : V}
    (hyx : y ≠ x) : (hamPaths C univ y x).Nonempty := by
  obtain ⟨Z, hZ⟩ := Finset.card_eq_one.1 h1
  have hi : insert x ((univ.erase y).erase x) = univ.erase y :=
    Finset.insert_erase (by simp [hyx.symm])
  have hZm : Z ∈ hamCycles C (insert x ((univ.erase y).erase x)) := by rw [hi, hZ]; simp
  obtain ⟨w, e, -, hw, -, hxw, -, hE⟩ := two_edges_at (by simp) hZm
  have hp := hamPath_parity C hodd hyx hxw (by simp at hw; exact hw.2)
  have : ({E ∈ hamCycles C (univ.erase y) | s(x, w) ∈ E} : Finset (Finset (Sym2 V))) = {Z} := by
    rw [hZ, Finset.filter_singleton, ite_eq_left ((hE w).2 (Or.inl rfl))]
  rw [this, Finset.card_singleton] at hp
  have h0 : 0 < #{l ∈ hamPaths C univ y x | [w, x] <:+ l} := by
    unfold Nat.ModEq at hp
    omega
  obtain ⟨l, hl⟩ := Finset.card_pos.1 h0
  exact ⟨l, (mem_filter.1 hl).1⟩

/-- Let all degrees of `G` be odd, let `G` have exactly three hamiltonian cycles, and let `C` be
their union.  If `C - y` has exactly one hamiltonian cycle for every vertex `y`, then `G = C`; in
particular `G` is cubic. -/
theorem eq_hcUnion_of_deleted_unique (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v, Odd (G.degree v)) (h3 : #(hamCycles G univ) = 3)
    (h1 : ∀ y, #(hamCycles (hcUnion G) (univ.erase y)) = 1) :
    G = hcUnion G ∧ ∀ v, G.degree v = 3 := by
  classical
  have hc := (hcUnion_cubic G hodd h3).2.1
  have hG : G = hcUnion G := by
    refine le_antisymm (fun y x hyx => ?_) (hcUnion_le G)
    by_contra hn
    have := hamConnected_of_deleted_unique (hcUnion G) (fun v => by rw [hc v]; decide) (h1 y) hyx.ne
    rw [hcUnion_extra_edge G hyx hn] at this
    exact Finset.not_nonempty_empty this
  refine ⟨hG, fun v => ?_⟩
  rw [← hc v]
  congr!

/-! ### Klee-graphs -/

/-- `IsKlee C S`: the graph `C`, with vertex set `S` (all its edges are inside `S`), is a
Klee-graph.  Either `C` is a complete graph on four vertices, or it comes from a Klee-graph `C'`
by replacing a vertex `t` with neighbours `p, q, r` by a triangle.  The three vertices of the
triangle are `t` itself and two vertices `b, c` not used before; they are joined to `p, q, r`
respectively. -/
inductive IsKlee : SimpleGraph V → Finset V → Prop
  | k4 (C : SimpleGraph V) (S : Finset V) (hS : #S = 4)
      (hC : ∀ u v, C.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v) : IsKlee C S
  | triangle (C' C : SimpleGraph V) (S : Finset V) (t p q r b c : V) (hC' : IsKlee C' S)
      (ht : t ∈ S) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
      (hN : ∀ w, C'.Adj t w ↔ w = p ∨ w = q ∨ w = r) (hb : b ∉ S) (hc : c ∉ S) (hbc : b ≠ c)
      (hC : ∀ u v, C.Adj u v ↔ (C'.Adj u v ∧ u ≠ t ∧ v ≠ t) ∨
        s(u, v) ∈ ({s(t, b), s(b, c), s(c, t), s(t, p), s(b, q), s(c, r)} : Finset (Sym2 V))) :
      IsKlee C (insert b (insert c S))

theorem isChain_congr {R T : V → V → Prop} {l : List V}
    (h : ∀ u ∈ l, ∀ v ∈ l, R u v → T u v) (hl : l.IsChain R) : l.IsChain T := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b l =>
      rw [List.isChain_cons_cons] at hl ⊢
      exact ⟨h a (by simp) b (by simp) hl.1,
        ih (fun u hu v hv => h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)) hl.2⟩

theorem hamPaths_congr {G H : SimpleGraph V} {W : Finset V}
    (h : ∀ u ∈ W, ∀ v ∈ W, (G.Adj u v ↔ H.Adj u v)) (x y : V) :
    hamPaths G W x y = hamPaths H W x y := by
  ext l
  rw [mem_hamPaths, mem_hamPaths]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, isChain_congr (fun u hu v hv => (h u ((h2 u).1 hu) v ((h2 v).1 hv)).1) h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, isChain_congr (fun u hu v hv => (h u ((h2 u).1 hu) v ((h2 v).1 hv)).2) h3, h4, h5⟩

theorem hamPaths_singleton (G : SimpleGraph V) (d : V) : #(hamPaths G {d} d d) = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨[d], ?_⟩
  ext l
  rw [mem_hamPaths, mem_singleton]
  constructor
  · intro h
    have h1 := h.length_eq
    rw [card_singleton, List.length_eq_one_iff] at h1
    obtain ⟨a, rfl⟩ := h1
    have := h.head
    simp only [List.head?_cons, Option.some.injEq] at this
    rw [this]
  · rintro rfl
    exact ⟨by simp, by simp, .singleton _, rfl, rfl⟩

open Classical in
/-- Removing the first vertex of a hamiltonian path. -/
theorem card_hamPaths_insert (G : SimpleGraph V) {X : Finset V} {b x : V} (hb : b ∉ X)
    (hx : x ≠ b) :
    #(hamPaths G (insert b X) b x) = ∑ n ∈ X with G.Adj b n, #(hamPaths G X n x) := by
  have : hamPaths G (insert b X) b x = ({n ∈ X | G.Adj b n} : Finset V).biUnion fun n =>
      (hamPaths G X n x).image (List.cons b) := by
    ext l
    simp only [mem_biUnion, mem_image, mem_hamPaths, mem_filter]
    constructor
    · intro h
      match l, h with
      | [], h => simpa using h.head
      | [a], h =>
        have h1 : a = b := by simpa using h.head
        have h2 : a = x := by simpa using h.last
        exact absurd (h2.symm.trans h1) hx
      | a :: n :: m, h =>
        obtain rfl : a = b := by simpa using h.head
        have hc := h.chain
        rw [List.isChain_cons_cons] at hc
        have hnd := List.nodup_cons.1 h.nodup
        have hp : IsHamPath G X n x (n :: m) := by
          refine ⟨hnd.2, fun w => ?_, hc.2, rfl, ?_⟩
          · have := h.mem w
            rw [List.mem_cons, mem_insert] at this
            by_cases hw : w = a
            · subst hw
              exact ⟨fun h => absurd h hnd.1, fun h => absurd h hb⟩
            · simpa only [hw, false_or] using this
          · have := h.last
            rwa [List.getLast?_cons_cons] at this
        exact ⟨n, ⟨hp.first_mem, hc.1⟩, n :: m, hp, rfl⟩
    · rintro ⟨n, ⟨hn, hbn⟩, m, hm, rfl⟩
      refine ⟨List.nodup_cons.2 ⟨fun hc => hb ((hm.mem b).1 hc), hm.nodup⟩, fun w => ?_, ?_, rfl, ?_⟩
      · rw [List.mem_cons, mem_insert, hm.mem]
      · rw [List.isChain_cons]
        refine ⟨fun y hy => ?_, hm.chain⟩
        rw [hm.head] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        exact hy ▸ hbn
      · obtain ⟨k, hk⟩ := List.getLast?_eq_some_iff.1 hm.last
        exact List.getLast?_eq_some_iff.2 ⟨b :: k, by rw [hk]; rfl⟩
  rw [this, card_biUnion]
  · exact Finset.sum_congr rfl fun e _ => Finset.card_image_of_injective _ (List.cons_injective)
  · intro a _ a' _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [mem_image, mem_hamPaths] at h1 h2
    obtain ⟨m, hm, rfl⟩ := h1
    obtain ⟨m', hm', h⟩ := h2
    obtain rfl := List.cons_injective h
    have h3 := hm.head
    rw [hm'.head] at h3
    exact hab (by simpa using h3.symm)

/-- A first vertex with only one neighbour. -/
theorem card_hamPaths_insert_one (G : SimpleGraph V) {W : Finset V} {c r x : V} (hc : c ∉ W)
    (hx : x ≠ c) (hr : ∀ w ∈ W, (G.Adj c w ↔ w = r)) :
    #(hamPaths G (insert c W) c x) = #(hamPaths G W r x) := by
  classical
  rw [card_hamPaths_insert G hc hx, Finset.filter_congr hr]
  by_cases h : r ∈ W
  · rw [Finset.filter_eq' W r, ite_eq_left h, Finset.sum_singleton]
  · rw [Finset.filter_eq' W r, ite_eq_right h, Finset.sum_empty, hamPaths_eq_empty_of_notMem h,
      Finset.card_empty]

/-- An inner vertex of a path has two neighbours. -/
theorem hamPaths_eq_empty_of_one_neighbour {G : SimpleGraph V} {X : Finset V} {c r u x : V}
    (hc : c ∈ X) (hu : c ≠ u) (hx : c ≠ x) (hr : ∀ w ∈ X, G.Adj c w → w = r) :
    hamPaths G X u x = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
  have h := mem_hamPaths.1 hl
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((h.mem c).2 hc)
  rcases List.eq_nil_or_concat l₁ with rfl | ⟨l₁, a, rfl⟩
  · exact hu (by simpa using h.head)
  cases l₂ with
  | nil => exact hx (by simpa using h.last)
  | cons b l₂ =>
    have hch := h.chain
    have hnd := h.nodup
    rw [List.concat_eq_append] at hch hnd
    have e : l₁ ++ [a] ++ c :: b :: l₂ = l₁ ++ a :: c :: b :: l₂ := by simp
    rw [e] at hch hnd
    rw [List.isChain_append_cons_cons, List.isChain_cons_cons] at hch
    have ha := hr a ((h.mem a).1 (by simp)) hch.2.1.symm
    have hb := hr b ((h.mem b).1 (by simp)) hch.2.2.1
    subst ha
    subst hb
    simp [List.nodup_append] at hnd

/-- The hamiltonian cycles through a vertex with (at most) three neighbours. -/
theorem card_hamCycles_three (G : SimpleGraph V) {W : Finset V} {v n₁ n₂ n₃ : V} (hv : v ∉ W)
    (h12 : n₁ ≠ n₂) (h23 : n₂ ≠ n₃) (h13 : n₁ ≠ n₃) (h1 : G.Adj v n₁) (h2 : G.Adj v n₂)
    (h3 : G.Adj v n₃) (hN : ∀ w ∈ W, G.Adj v w → w = n₁ ∨ w = n₂ ∨ w = n₃) :
    #(hamCycles G (insert v W)) =
      #(hamPaths G W n₁ n₂) + #(hamPaths G W n₂ n₃) + #(hamPaths G W n₁ n₃) := by
  rw [← card_cycles_through_pair G hv h12 h1 h2, ← card_cycles_through_pair G hv h23 h2 h3,
    ← card_cycles_through_pair G hv h13 h1 h3, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun E hE => ?_
  obtain ⟨h, e, hne, hhW, heW, hh, he, hw⟩ := two_edges_at hv hE
  simp only [hw]
  rcases hN h hhW hh with rfl | rfl | rfl <;> rcases hN e heW he with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | simp [h12, h23, h13, h12.symm, h23.symm, h13.symm]

/-- A triangle `abc` outside `W` whose vertices are joined to `p, q, r`. -/
structure Tri (G : SimpleGraph V) (W : Finset V) (a b c p q r : V) : Prop where
  ha : a ∉ W
  hb : b ∉ W
  hc : c ∉ W
  hab : G.Adj a b
  hbc : G.Adj b c
  hca : G.Adj c a
  hap : G.Adj a p
  hbq : G.Adj b q
  hcr : G.Adj c r
  na : ∀ w ∈ W, (G.Adj a w ↔ w = p)
  nb : ∀ w ∈ W, (G.Adj b w ↔ w = q)
  nc : ∀ w ∈ W, (G.Adj c w ↔ w = r)
  pb : p ≠ b
  pc : p ≠ c
  qa : q ≠ a
  qc : q ≠ c
  ra : r ≠ a
  rb : r ≠ b

theorem Tri.rotate {G : SimpleGraph V} {W : Finset V} {a b c p q r : V}
    (h : Tri G W a b c p q r) : Tri G W b c a q r p :=
  ⟨h.hb, h.hc, h.ha, h.hbc, h.hca, h.hab, h.hbq, h.hcr, h.hap, h.nb, h.nc, h.na, h.qc, h.qa,
    h.rb, h.ra, h.pb, h.pc⟩

theorem Tri.swap {G : SimpleGraph V} {W : Finset V} {a b c p q r : V}
    (h : Tri G W a b c p q r) : Tri G W a c b p r q :=
  ⟨h.ha, h.hc, h.hb, h.hca.symm, h.hbc.symm, h.hab.symm, h.hap, h.hcr, h.hbq, h.na, h.nc, h.nb,
    h.pc, h.pb, h.ra, h.rb, h.qa, h.qc⟩

/-- Paths that start at `b`, in the triangle without `a`, and end outside. -/
theorem Tri.paths_out {G : SimpleGraph V} {W : Finset V} {a b c p q r x : V}
    (h : Tri G W a b c p q r) (hxb : x ≠ b) (hxc : x ≠ c) :
    #(hamPaths G (insert b (insert c W)) b x) = #(hamPaths G W r x) := by
  classical
  have hbX : b ∉ insert c W := by simp [h.hbc.ne, h.hb]
  rw [card_hamPaths_insert G hbX hxb, Finset.sum_eq_single c]
  · exact card_hamPaths_insert_one G h.hc hxc h.nc
  · intro n _ hnc
    rw [hamPaths_eq_empty_of_one_neighbour (c := c) (r := r) (by simp) hnc.symm hxc.symm,
      Finset.card_empty]
    intro w hw hcw
    rcases mem_insert.1 hw with rfl | hw
    · exact absurd hcw (G.loopless.irrefl _)
    · exact (h.nc w hw).1 hcw
  · intro hc
    exact absurd (mem_filter.2 ⟨mem_insert_self _ _, h.hbc⟩) hc

/-- Paths from `b` to `c`, in the triangle without `a`. -/
theorem Tri.paths_in {G : SimpleGraph V} {W : Finset V} {a b c p q r : V}
    (h : Tri G W a b c p q r) (hW : W.Nonempty) :
    #(hamPaths G (insert b (insert c W)) b c) = #(hamPaths G W q r) := by
  classical
  have hbX : b ∉ insert c W := by simp [h.hbc.ne, h.hb]
  have hX : 2 ≤ #(insert c W) := by
    rw [card_insert_of_notMem h.hc]
    have := hW.card_pos
    omega
  rw [card_hamPaths_insert G hbX h.hbc.ne', ← Finset.sum_erase (a := c) _
    (by rw [hamPaths_self hX]; rfl)]
  have hset : ({n ∈ insert c W | G.Adj b n} : Finset V).erase c = ({n ∈ W | n = q} : Finset V) := by
    ext n
    simp only [mem_erase, mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h2 := h2.resolve_left h1
      exact ⟨h2, (h.nb n h2).1 h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun hc => h.hc (hc ▸ h1), Or.inr h1, (h.nb n h1).2 h2⟩
  rw [hset, Finset.filter_eq' W q]
  by_cases hq : q ∈ W
  · rw [ite_eq_left hq, Finset.sum_singleton, card_hamPaths_symm,
      card_hamPaths_insert_one G h.hc h.qc h.nc, card_hamPaths_symm]
  · rw [ite_eq_right hq, Finset.sum_empty, hamPaths_eq_empty_of_notMem hq, Finset.card_empty]

/-- The hamiltonian cycles of a graph with a triangle, by the paths outside the triangle. -/
theorem Tri.card_hamCycles {G : SimpleGraph V} {W : Finset V} {a b c p q r : V}
    (h : Tri G W a b c p q r) (hW : W.Nonempty) :
    #(hamCycles G (insert a (insert b (insert c W)))) =
      #(hamPaths G W p q) + #(hamPaths G W q r) + #(hamPaths G W p r) := by
  have haX : a ∉ insert b (insert c W) := by simp [h.hab.ne, h.hca.ne', h.ha]
  rw [card_hamCycles_three G haX h.pb h.hbc.ne h.pc h.hap h.hab h.hca.symm, h.paths_in hW,
    card_hamPaths_symm G _ p b, h.paths_out h.pb h.pc, card_hamPaths_symm G _ p c,
    Finset.insert_comm b c, h.swap.paths_out h.pc h.pb, card_hamPaths_symm G _ q p,
    card_hamPaths_symm G _ r p]
  · omega
  · intro w hw haw
    rw [mem_insert, mem_insert] at hw
    rcases hw with hw | hw | hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr hw)
    · exact Or.inl ((h.na w hw).1 haw)

/-- The hamiltonian cycles that avoid one vertex of the triangle. -/
theorem Tri.card_hamCycles_erase {G : SimpleGraph V} {W : Finset V} {a b c p q r : V}
    (h : Tri G W a b c p q r) :
    #(hamCycles G (insert b (insert c W))) = #(hamPaths G W q r) := by
  have hbX : b ∉ insert c W := by simp [h.hbc.ne, h.hb]
  have haX : a ∉ insert c W := by simp [h.hca.ne', h.ha]
  rw [card_hamCycles_three G hbX h.qc h.hca.ne h.qa h.hbq h.hbc h.hab.symm,
    card_hamPaths_symm G _ q c, card_hamPaths_insert_one G h.hc h.qc h.nc,
    card_hamPaths_symm G _ c a, hamPaths_eq_empty_of_notMem haX, card_hamPaths_symm G _ q a,
    hamPaths_eq_empty_of_notMem haX, card_hamPaths_symm G _ r q, Finset.card_empty]
  · omega
  · intro w hw haw
    rcases mem_insert.1 hw with hw | hw
    · exact Or.inr (Or.inl hw)
    · exact Or.inl ((h.nb w hw).1 haw)

/-- With odd degrees and exactly three hamiltonian cycles, each pair of the three edges at `v` lies
on exactly one of them. -/
theorem one_path_each (G : SimpleGraph V) {W : Finset V} {v n₁ n₂ n₃ : V} (hv : v ∉ W)
    (h12 : n₁ ≠ n₂) (h23 : n₂ ≠ n₃) (h13 : n₁ ≠ n₃)
    (hN : ∀ w, G.Adj v w ↔ w = n₁ ∨ w = n₂ ∨ w = n₃) (hNW : ∀ w, G.Adj v w → w ∈ W)
    (h3 : #(hamCycles G (insert v W)) = 3) (hodd : ∀ u ∈ W, Odd (degOn G (insert v W) u)) :
    #(hamPaths G W n₁ n₂) = 1 ∧ #(hamPaths G W n₂ n₃) = 1 ∧ #(hamPaths G W n₁ n₃) = 1 := by
  classical
  have hW : 2 ≤ #W := two_le_card_of_hamCycle (G := G) hv (by rw [h3]; norm_num)
  have a1 := (hN n₁).2 (Or.inl rfl)
  have a2 := (hN n₂).2 (Or.inr (Or.inl rfl))
  have a3 := (hN n₃).2 (Or.inr (Or.inr rfl))
  have hs : ({e ∈ W | G.Adj v e} : Finset V) = {n₁, n₂, n₃} := by
    ext w
    simp only [mem_filter, mem_insert, mem_singleton, ← hN]
    exact ⟨fun h => h.2, fun h => ⟨hNW w h, h⟩⟩
  have hcount : ∀ n, G.Adj v n →
      Even (#(hamPaths G W n n₁) + (#(hamPaths G W n n₂) + #(hamPaths G W n n₃))) := by
    intro n hn
    have := even_cycles_through_edge G hv hW hn hodd
    rw [card_cycles_through_edge G hv hW hn, hs, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at this
    exact this
  have e1 := hcount n₁ a1
  have e2 := hcount n₂ a2
  have e3 := hcount n₃ a3
  rw [hamPaths_self hW, Finset.card_empty] at e1 e2 e3
  rw [card_hamPaths_symm G W n₂ n₁] at e2
  rw [card_hamPaths_symm G W n₃ n₁, card_hamPaths_symm G W n₃ n₂] at e3
  rw [card_hamCycles_three G hv h12 h23 h13 a1 a2 a3 (fun w _ h => (hN w).1 h)] at h3
  rw [Nat.even_iff] at e1 e2 e3
  omega

/-- What the induction over Klee-graphs carries. -/
structure KleeInv (C : SimpleGraph V) (S : Finset V) : Prop where
  card : 4 ≤ #S
  inside : ∀ u v, C.Adj u v → u ∈ S
  deg : ∀ v ∈ S, degOn C S v = 3
  three : #(hamCycles C S) = 3
  del : ∀ y ∈ S, #(hamCycles C (S.erase y)) = 1

theorem kleeInv_k4 (C : SimpleGraph V) (S : Finset V) (hS : #S = 4)
    (hC : ∀ u v, C.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v) : KleeInv C S := by
  classical
  have key : ∀ y ∈ S, ∃ b c d, S = insert y (insert b (insert c {d})) ∧
      Tri C {d} y b c d d d := by
    intro y hy
    have h1 : #(S.erase y) = 3 := by rw [Finset.card_erase_of_mem hy, hS]
    obtain ⟨b, c, d, hbc, hbd, hcd, he⟩ := Finset.card_eq_three.1 h1
    have hS' : S = insert y (insert b (insert c {d})) := by
      rw [← Finset.insert_erase hy, he]
    have hn : y ∉ S.erase y := by simp
    rw [he] at hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    obtain ⟨hyb, hyc, hyd⟩ := hn
    refine ⟨b, c, d, hS', ?_⟩
    have mb : b ∈ S := by rw [hS']; simp
    have mc : c ∈ S := by rw [hS']; simp
    have md : d ∈ S := by rw [hS']; simp
    constructor <;> simp [hC, hy, mb, mc, md, hbc, hbd, hcd, hyb, hyd,
      Ne.symm hbd, Ne.symm hcd, Ne.symm hyc, Ne.symm hyd]
  refine ⟨hS.ge, fun u v h => ((hC u v).1 h).1, fun v hv => ?_, ?_, fun y hy => ?_⟩
  · have : ({w ∈ S | C.Adj v w} : Finset V) = S.erase v := by
      ext w
      simp only [mem_filter, mem_erase, hC]
      constructor
      · rintro ⟨h1, -, -, h2⟩; exact ⟨h2.symm, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, hv, h2, h1.symm⟩
    unfold degOn
    have h2 : #({w ∈ S | C.Adj v w} : Finset V) = 3 := by
      rw [this, Finset.card_erase_of_mem hv, hS]
    convert h2
  · obtain ⟨y, hy⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨b, c, d, he, ht⟩ := key y hy
    rw [he, ht.card_hamCycles (by simp), hamPaths_singleton]
  · obtain ⟨b, c, d, he, ht⟩ := key y hy
    have : S.erase y = insert b (insert c {d}) := by
      rw [he, Finset.erase_insert]
      simp [ht.hab.ne, ht.hca.ne', ht.hap.ne]
    rw [this, ht.card_hamCycles_erase, hamPaths_singleton]

theorem Tri.mono {G : SimpleGraph V} {W W' : Finset V} {a b c p q r : V}
    (h : Tri G W a b c p q r) (hW : W' ⊆ W) : Tri G W' a b c p q r :=
  ⟨fun hc => h.ha (hW hc), fun hc => h.hb (hW hc), fun hc => h.hc (hW hc), h.hab, h.hbc, h.hca,
    h.hap, h.hbq, h.hcr, fun w hw => h.na w (hW hw), fun w hw => h.nb w (hW hw),
    fun w hw => h.nc w (hW hw), h.pb, h.pc, h.qa, h.qc, h.ra, h.rb⟩

theorem degOn_eq_card {G : SimpleGraph V} {S T : Finset V} {v : V}
    (h : ∀ w, w ∈ T ↔ w ∈ S ∧ G.Adj v w) : degOn G S v = #T := by
  classical
  unfold degOn
  congr 1
  ext w
  simp [h]

/-- Replacing a vertex by a triangle keeps the three properties. -/
theorem kleeInv_triangle {C' C : SimpleGraph V} {S : Finset V} {t p q r b c : V}
    (h : KleeInv C' S) (ht : t ∈ S) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (hN : ∀ w, C'.Adj t w ↔ w = p ∨ w = q ∨ w = r) (hb : b ∉ S) (hc : c ∉ S) (hbc : b ≠ c)
    (hC : ∀ u v, C.Adj u v ↔ (C'.Adj u v ∧ u ≠ t ∧ v ≠ t) ∨
      s(u, v) ∈ ({s(t, b), s(b, c), s(c, t), s(t, p), s(b, q), s(c, r)} : Finset (Sym2 V))) :
    KleeInv C (insert b (insert c S)) := by
  classical
  have ap : C'.Adj t p := (hN p).2 (Or.inl rfl)
  have aq : C'.Adj t q := (hN q).2 (Or.inr (Or.inl rfl))
  have ar : C'.Adj t r := (hN r).2 (Or.inr (Or.inr rfl))
  have pS : p ∈ S := h.inside _ _ ap.symm
  have qS : q ∈ S := h.inside _ _ aq.symm
  have rS : r ∈ S := h.inside _ _ ar.symm
  have tp := ap.ne
  have tq := aq.ne
  have tr := ar.ne
  have hne : ∀ u ∈ S, u ≠ b ∧ u ≠ c := fun u hu =>
    ⟨fun hc' => hb (hc' ▸ hu), fun hc' => hc (hc' ▸ hu)⟩
  obtain ⟨tb, tc⟩ := hne t ht
  obtain ⟨pb, pc⟩ := hne p pS
  obtain ⟨qb, qc⟩ := hne q qS
  obtain ⟨rb, rc⟩ := hne r rS
  have hib : ∀ w, ¬C'.Adj b w := fun w hw => hb (h.inside _ _ hw)
  have hic : ∀ w, ¬C'.Adj c w := fun w hw => hc (h.inside _ _ hw)
  have hA : ∀ u v, C.Adj u v ↔ (C'.Adj u v ∧ u ≠ t ∧ v ≠ t) ∨
      ((u = t ∧ v = b ∨ u = b ∧ v = t) ∨ (u = b ∧ v = c ∨ u = c ∧ v = b) ∨
      (u = c ∧ v = t ∨ u = t ∧ v = c) ∨ (u = t ∧ v = p ∨ u = p ∧ v = t) ∨
      (u = b ∧ v = q ∨ u = q ∧ v = b) ∨ (u = c ∧ v = r ∨ u = r ∧ v = c)) := by
    intro u v
    rw [hC]
    simp only [mem_insert, mem_singleton, Sym2.eq_iff]
  have hAt : ∀ w, C.Adj t w ↔ w = p ∨ w = b ∨ w = c := by
    intro w; rw [hA]; grind
  have hAb : ∀ w, C.Adj b w ↔ w = q ∨ w = t ∨ w = c := by
    intro w; rw [hA]; have := hib w; grind
  have hAc : ∀ w, C.Adj c w ↔ w = r ∨ w = b ∨ w = t := by
    intro w; rw [hA]; have := hic w; grind
  have hagree : ∀ u ∈ S.erase t, ∀ v ∈ S.erase t, (C.Adj u v ↔ C'.Adj u v) := by
    intro u hu v hv
    rw [mem_erase] at hu hv
    have h1 := hne u hu.2
    have h2 := hne v hv.2
    rw [hA]
    grind
  have hS : insert t (S.erase t) = S := Finset.insert_erase ht
  have htW : t ∉ S.erase t := by simp
  have hbW : b ∉ S.erase t := fun hc' => hb (mem_of_mem_erase hc')
  have hcW : c ∉ S.erase t := fun hc' => hc (mem_of_mem_erase hc')
  have tri : Tri C (S.erase t) t b c p q r := by
    refine ⟨htW, hbW, hcW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, pb, pc, tq.symm, qc, tr.symm, rb⟩
    · rw [hAt]; simp
    · rw [hAb]; simp
    · rw [hAc]; simp
    · rw [hAt]; simp
    · rw [hAb]; simp
    · rw [hAc]; simp
    · intro w hw
      rw [mem_erase] at hw
      have := hne w hw.2
      rw [hAt]; simp [this]
    · intro w hw
      rw [mem_erase] at hw
      have := hne w hw.2
      rw [hAb]; simp [this, hw.1]
    · intro w hw
      rw [mem_erase] at hw
      have := hne w hw.2
      rw [hAc]; simp [this, hw.1]
  obtain ⟨P1, P2, P3⟩ := one_path_each C' htW hpq hqr hpr hN
    (fun w hw => mem_erase.2 ⟨hw.ne', h.inside _ _ hw.symm⟩) (by rw [hS]; exact h.three)
    (fun u hu => by rw [hS, h.deg u (mem_of_mem_erase hu)]; decide)
  have hcon := hamPaths_congr hagree
  have hset : insert b (insert c S) = insert t (insert b (insert c (S.erase t))) := by
    rw [Finset.insert_comm t b, Finset.insert_comm t c, hS]
  have hcardW : 3 ≤ #(S.erase t) := by
    rw [Finset.card_erase_of_mem ht]
    have := h.card
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h.card.trans (Finset.card_le_card
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  · intro u v huv
    rw [hA] at huv
    have h1 := fun hh : C'.Adj u v => h.inside _ _ hh
    simp only [mem_insert]
    grind
  · intro v hv
    by_cases hvt : v = t
    · subst hvt
      rw [degOn_eq_card (T := {p, b, c}), Finset.card_eq_three]
      · exact ⟨p, b, c, pb, pc, hbc, rfl⟩
      · intro w
        rw [hAt]
        simp only [mem_insert, mem_singleton]
        grind
    by_cases hvb : v = b
    · subst hvb
      rw [degOn_eq_card (T := {q, t, c}), Finset.card_eq_three]
      · exact ⟨q, t, c, tq.symm, qc, tc, rfl⟩
      · intro w
        rw [hAb]
        simp only [mem_insert, mem_singleton]
        grind
    by_cases hvc : v = c
    · subst hvc
      rw [degOn_eq_card (T := {r, b, t}), Finset.card_eq_three]
      · exact ⟨r, b, t, rb, tr.symm, tb.symm, rfl⟩
      · intro w
        rw [hAc]
        simp only [mem_insert, mem_singleton]
        grind
    have hvS : v ∈ S := by simpa [hvb, hvc] using hv
    have hd := h.deg v hvS
    have hT : ∀ w, w ∈ ({w ∈ S | C'.Adj v w} : Finset V) ↔ w ∈ S ∧ C'.Adj v w := by simp
    rw [degOn_eq_card hT] at hd
    have hvt' : C'.Adj v t ↔ v = p ∨ v = q ∨ v = r := by rw [C'.adj_comm, hN]
    have hin : ∀ w, C'.Adj v w → w ∈ S := fun w hw => h.inside _ _ hw.symm
    by_cases hvq : v = q
    · rw [degOn_eq_card (T := insert b (({w ∈ S | C'.Adj v w} : Finset V).erase t)),
        card_insert_of_notMem (by simp [hb]), Finset.card_erase_add_one, hd]
      · exact mem_filter.2 ⟨ht, hvt'.2 (Or.inr (Or.inl hvq))⟩
      · intro w
        have := hin w
        rw [hA]
        simp only [mem_insert, mem_erase, mem_filter]
        grind
    by_cases hvr : v = r
    · rw [degOn_eq_card (T := insert c (({w ∈ S | C'.Adj v w} : Finset V).erase t)),
        card_insert_of_notMem (by simp [hc]), Finset.card_erase_add_one, hd]
      · exact mem_filter.2 ⟨ht, hvt'.2 (Or.inr (Or.inr hvr))⟩
      · intro w
        have := hin w
        rw [hA]
        simp only [mem_insert, mem_erase, mem_filter]
        grind
    rw [degOn_eq_card (T := ({w ∈ S | C'.Adj v w} : Finset V)), hd]
    intro w
    have := hin w
    rw [hA]
    simp only [mem_insert, mem_filter]
    grind
  · rw [hset, tri.card_hamCycles (Finset.card_pos.1 (by omega)), hcon, hcon, hcon, P1, P2, P3]
  · intro y hy
    rw [hset] at hy ⊢
    by_cases hyt : y = t
    · subst hyt
      rw [Finset.erase_insert (by simp [tb, tc]), tri.card_hamCycles_erase, hcon, P2]
    by_cases hyb : y = b
    · subst hyb
      rw [Finset.insert_comm t y, Finset.erase_insert (by simp [tb.symm, hbc, hb]),
        Finset.insert_comm t c, tri.rotate.card_hamCycles_erase, card_hamPaths_symm, hcon, P3]
    by_cases hyc : y = c
    · subst hyc
      rw [Finset.insert_comm b y, Finset.insert_comm t y,
        Finset.erase_insert (by simp [tc.symm, hbc.symm, hc]),
        tri.rotate.rotate.card_hamCycles_erase, hcon, P1]
    have hyW : y ∈ S.erase t := by simpa [hyt, hyb, hyc] using hy
    have hyS := mem_of_mem_erase hyW
    have hsub : (S.erase t).erase y ⊆ S.erase t := Finset.erase_subset _ _
    have e1 : (insert t (insert b (insert c (S.erase t)))).erase y =
        insert t (insert b (insert c ((S.erase t).erase y))) := by
      rw [Finset.erase_insert_of_ne (Ne.symm hyt), Finset.erase_insert_of_ne (Ne.symm hyb),
        Finset.erase_insert_of_ne (Ne.symm hyc)]
    have e2 : S.erase y = insert t ((S.erase t).erase y) := by
      rw [Finset.erase_right_comm, Finset.insert_erase (mem_erase.2 ⟨Ne.symm hyt, ht⟩)]
    have hne' : ((S.erase t).erase y).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hyW]
      omega
    have hcon' := hamPaths_congr (G := C) (H := C') (W := (S.erase t).erase y)
      (fun u hu v hv => hagree u (hsub hu) v (hsub hv))
    have h1 := h.del y hyS
    rw [e2, card_hamCycles_three C' (by simp) hpq hqr hpr ap aq ar (fun w _ hw => (hN w).1 hw)] at h1
    rw [e1, (tri.mono hsub).card_hamCycles hne', hcon', hcon', hcon', h1]

theorem IsKlee.inv {C : SimpleGraph V} {S : Finset V} (h : IsKlee C S) : KleeInv C S := by
  induction h with
  | k4 C S hS hC => exact kleeInv_k4 C S hS hC
  | triangle C' C S t p q r b c _ ht hpq hqr hpr hN hb hc hbc hC ih =>
    exact kleeInv_triangle ih ht hpq hqr hpr hN hb hc hbc hC

/-- A Klee-graph is cubic and has exactly three hamiltonian cycles. -/
theorem klee_cubic (C : SimpleGraph V) [DecidableRel C.Adj] (hC : IsKlee C univ) :
    (∀ v, C.degree v = 3) ∧ #(hamCycles C univ) = 3 :=
  ⟨fun v => by rw [← degOn_univ]; exact hC.inv.deg v (mem_univ v), hC.inv.three⟩

/-- In a Klee-graph `C`, any two edges at a vertex lie together on exactly one hamiltonian cycle,
and `C - y` has exactly one hamiltonian cycle for every vertex `y`. -/
theorem klee_deleted_unique (C : SimpleGraph V) (hC : IsKlee C univ) :
    (∀ v n₁ n₂, C.Adj v n₁ → C.Adj v n₂ → n₁ ≠ n₂ →
      #{E ∈ hamCycles C univ | s(v, n₁) ∈ E ∧ s(v, n₂) ∈ E} = 1) ∧
    ∀ y, #(hamCycles C (univ.erase y)) = 1 := by
  classical
  have hI := hC.inv
  refine ⟨fun v n₁ n₂ h1 h2 hne => ?_, fun y => hI.del y (mem_univ y)⟩
  have hi : insert v (univ.erase v) = (univ : Finset V) := Finset.insert_erase (mem_univ v)
  have hv : v ∉ (univ.erase v : Finset V) := by simp
  have hd := hI.deg v (mem_univ v)
  rw [degOn_univ, ← SimpleGraph.card_neighborFinset_eq_degree] at hd
  have m1 : n₁ ∈ C.neighborFinset v := by simpa using h1
  have m2 : n₂ ∈ (C.neighborFinset v).erase n₁ := by simpa [hne.symm] using h2
  have hd2 : #(((C.neighborFinset v).erase n₁).erase n₂) = 1 := by
    rw [Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1, hd]
  obtain ⟨n₃, h3⟩ := Finset.card_eq_one.1 hd2
  have hk : ∀ w, (w ≠ n₂ ∧ w ≠ n₁ ∧ C.Adj v w) ↔ w = n₃ := by
    intro w
    have := Finset.ext_iff.1 h3 w
    simpa using this
  have h33 := (hk n₃).2 rfl
  have hN : ∀ w, C.Adj v w ↔ w = n₁ ∨ w = n₂ ∨ w = n₃ := by
    intro w
    constructor
    · intro hw
      by_cases e1 : w = n₁
      · exact Or.inl e1
      by_cases e2 : w = n₂
      · exact Or.inr (Or.inl e2)
      exact Or.inr (Or.inr ((hk w).1 ⟨e2, e1, hw⟩))
    · rintro (rfl | rfl | rfl)
      · exact h1
      · exact h2
      · exact h33.2.2
  have hP := one_path_each C hv hne h33.1.symm h33.2.1.symm hN
    (fun w hw => by simp [hw.ne']) (by rw [hi]; exact hI.three)
    (fun u _ => by rw [hi, hI.deg u (mem_univ u)]; decide)
  have := card_cycles_through_pair C hv hne h1 h2
  rw [hi] at this
  rw [this, hP.1]

/-- Every Klee-graph is hamilton-connected. -/
theorem klee_hamConnected (C : SimpleGraph V) (hC : IsKlee C univ) {y x : V} (hyx : y ≠ x) :
    (hamPaths C univ y x).Nonempty := by
  classical
  exact hamConnected_of_deleted_unique C (fun v => by rw [(klee_cubic C hC).1 v]; decide)
    ((klee_deleted_unique C hC).2 y) hyx

/-- If the union of the hamiltonian cycles of a graph `G` is a Klee-graph, `G` is equal to it, so
`G` is cubic.  Nothing is assumed about the degrees of `G`. -/
theorem eq_hcUnion_of_klee (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK : IsKlee (hcUnion G) univ) : G = hcUnion G ∧ ∀ v, G.degree v = 3 := by
  have hG : G = hcUnion G := by
    refine le_antisymm (fun y x hyx => ?_) (hcUnion_le G)
    by_contra hn
    have := klee_hamConnected (hcUnion G) hK hyx.ne
    rw [hcUnion_extra_edge G hyx hn] at this
    exact Finset.not_nonempty_empty this
  rw [← hG] at hK
  exact ⟨hG, (klee_cubic G hK).1⟩

/-! ### Kernel checks of the definitions on small graphs -/

theorem pathEdges_close {v h e : V} {m : List V} (hh : m.head? = some h)
    (he : m.getLast? = some e) :
    pathEdges (v :: (m ++ [v])) = insert s(v, h) (insert s(v, e) (pathEdges m)) := by
  obtain ⟨k, rfl⟩ := List.getLast?_eq_some_iff.1 he
  have h1 : pathEdges (k ++ [e] ++ [v]) = insert s(v, e) (pathEdges (k ++ [e])) := by
    rw [List.append_assoc]
    exact (pathEdges_concat k e v).trans (by rw [Sym2.eq_swap])
  rw [← h1]
  cases k with
  | nil =>
    obtain rfl : e = h := by simpa using hh
    rfl
  | cons a k =>
    obtain rfl : a = h := by simpa using hh
    rfl

/-- The hamiltonian cycles, computed from the orders of the vertices other than `v`. -/
theorem hamCycles_eq_computed (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {L : List V}
    (hL : L.Nodup) (hv : v ∉ L) : hamCycles G (insert v L.toFinset) =
      ((L.permutations'.filter fun m =>
        decide (2 ≤ m.length ∧ (v :: (m ++ [v])).IsChain G.Adj)).map fun m =>
          pathEdges (v :: (m ++ [v]))).toFinset := by
  ext E
  rw [mem_hamCycles, rooted (by simpa using hv)]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_permutations',
    decide_eq_true_eq]
  constructor
  · rintro ⟨h, e, m, hne, hm, hh, he, rfl⟩
    refine ⟨m, ⟨?_, ?_, ?_⟩, pathEdges_close hm.head hm.last⟩
    · rw [List.perm_ext_iff_of_nodup hm.nodup hL]
      simpa using hm.mem
    · match m, hm with
      | [], hm => simpa using hm.head
      | [a], hm =>
        exact absurd ((by simpa using hm.head : a = h).symm.trans (by simpa using hm.last)) hne
      | a :: b :: m, _ => simp
    · rw [List.isChain_cons, List.isChain_append]
      refine ⟨?_, hm.chain, .singleton _, ?_⟩
      · intro y hy
        rw [List.head?_append, hm.head] at hy
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
        exact hy ▸ hh
      · intro a ha b hb
        rw [hm.last] at ha
        simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
        subst ha; subst hb
        exact he.symm
  · rintro ⟨m, ⟨hp, hlen, hc⟩, rfl⟩
    have hnd := hp.nodup_iff.2 hL
    rw [List.isChain_cons, List.isChain_append] at hc
    match m, hlen with
    | h :: a :: m, _ =>
      obtain ⟨e, he⟩ : ∃ e, (a :: m).getLast? = some e :=
        ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have he' : (h :: a :: m).getLast? = some e := by rw [List.getLast?_cons_cons, he]
      refine ⟨h, e, h :: a :: m, ?_, ⟨hnd, fun w => by rw [hp.mem_iff]; simp, hc.2.1, rfl, he'⟩,
        hc.1 h (by simp), (hc.2.2.2 e (by rw [he']; rfl) v (by simp)).symm, pathEdges_close rfl he'⟩
      rintro rfl
      exact (List.nodup_cons.1 hnd).1 (List.mem_of_getLast? he)

/-- The graph with a given list of edges. -/
def ofEdges {n : ℕ} (L : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ L ∨ (b, a) ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (L : List (Fin n × Fin n)) : DecidableRel (ofEdges L).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ L ∨ (b, a) ∈ L)))

def K4 : SimpleGraph (Fin 4) := ofEdges [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def prism : SimpleGraph (Fin 6) :=
  ofEdges [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]

def K33 : SimpleGraph (Fin 6) :=
  ofEdges [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

instance : DecidableRel K4.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)
instance : DecidableRel prism.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)
instance : DecidableRel K33.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)

theorem K4_three : #(hamCycles K4 univ) = 3 := by
  rw [show (univ : Finset (Fin 4)) = insert 0 [1, 2, 3].toFinset by decide,
    hamCycles_eq_computed K4 (by decide) (by decide)]
  decide +kernel

theorem prism_three : #(hamCycles prism univ) = 3 := by
  rw [show (univ : Finset (Fin 6)) = insert 0 [1, 2, 3, 4, 5].toFinset by decide,
    hamCycles_eq_computed prism (by decide) (by decide)]
  decide +kernel

theorem K33_six : #(hamCycles K33 univ) = 6 := by
  rw [show (univ : Finset (Fin 6)) = insert 0 [1, 2, 3, 4, 5].toFinset by decide,
    hamCycles_eq_computed K33 (by decide) (by decide)]
  decide +kernel

/-- `K4` is a Klee-graph in the sense of `IsKlee`. -/
theorem K4_isKlee : IsKlee K4 univ := .k4 _ _ (by decide) (by decide +kernel)

/-- The prism, `K4` with one vertex replaced by a triangle, is a Klee-graph. -/
theorem prism_isKlee : IsKlee prism univ := by
  have h : IsKlee (ofEdges [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : SimpleGraph (Fin 6))
      {0, 1, 2, 3} := .k4 _ _ (by decide) (by decide +kernel)
  have := IsKlee.triangle _ prism _ 3 0 1 2 4 5 h (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
  rwa [show insert 4 (insert 5 {0, 1, 2, 3}) = (univ : Finset (Fin 6)) by decide] at this

/-! ### Lemma 2.4, Lemma 2.7(a), statement (1), Lemma 6.1 and Theorem B -/

/-- The three neighbours of a vertex of degree 3. -/
theorem exists_third (G : SimpleGraph V) [DecidableRel G.Adj] {v n₁ n₂ : V}
    (hd : G.degree v = 3) (h1 : G.Adj v n₁) (h2 : G.Adj v n₂) (hne : n₁ ≠ n₂) :
    ∃ n₃, n₁ ≠ n₃ ∧ n₂ ≠ n₃ ∧ ∀ w, G.Adj v w ↔ w = n₁ ∨ w = n₂ ∨ w = n₃ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hd
  have m1 : n₁ ∈ G.neighborFinset v := by simpa using h1
  have m2 : n₂ ∈ (G.neighborFinset v).erase n₁ := by simpa [hne.symm] using h2
  have hd2 : #(((G.neighborFinset v).erase n₁).erase n₂) = 1 := by
    rw [Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1, hd]
  obtain ⟨n₃, h3⟩ := Finset.card_eq_one.1 hd2
  have hk : ∀ w, (w ≠ n₂ ∧ w ≠ n₁ ∧ G.Adj v w) ↔ w = n₃ := by
    intro w
    have := Finset.ext_iff.1 h3 w
    simpa using this
  have h33 := (hk n₃).2 rfl
  refine ⟨n₃, h33.2.1.symm, h33.1.symm, fun w => ?_⟩
  constructor
  · intro hw
    by_cases e1 : w = n₁
    · exact Or.inl e1
    by_cases e2 : w = n₂
    · exact Or.inr (Or.inl e2)
    exact Or.inr (Or.inr ((hk w).1 ⟨e2, e1, hw⟩))
  · rintro (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h33.2.2

/-- A second neighbour of a vertex of degree 3. -/
theorem exists_other (G : SimpleGraph V) [DecidableRel G.Adj] {v n : V}
    (hd : G.degree v = 3) (h1 : G.Adj v n) : ∃ w, G.Adj v w ∧ w ≠ n := by
  have m1 : n ∈ G.neighborFinset v := by simpa using h1
  have hpos : 0 < #((G.neighborFinset v).erase n) := by
    rw [Finset.card_erase_of_mem m1, SimpleGraph.card_neighborFinset_eq_degree, hd]
    norm_num
  obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
  rw [mem_erase, SimpleGraph.mem_neighborFinset] at hw
  exact ⟨w, hw.2, hw.1⟩

/-- The hamiltonian cycles through a vertex `v` with exactly three neighbours, and those through
each of its edges, counted by the hamiltonian paths of the rest between the neighbours. -/
theorem cycles_at_three (G : SimpleGraph V) {W : Finset V} {v n₁ n₂ n₃ : V} (hv : v ∉ W)
    (h12 : n₁ ≠ n₂) (h23 : n₂ ≠ n₃) (h13 : n₁ ≠ n₃)
    (hN : ∀ w, G.Adj v w ↔ w = n₁ ∨ w = n₂ ∨ w = n₃) (hNW : ∀ w, G.Adj v w → w ∈ W) :
    #(hamCycles G (insert v W)) =
        #(hamPaths G W n₁ n₂) + #(hamPaths G W n₂ n₃) + #(hamPaths G W n₁ n₃) ∧
      #{E ∈ hamCycles G (insert v W) | s(v, n₁) ∈ E} =
        #(hamPaths G W n₁ n₂) + #(hamPaths G W n₁ n₃) ∧
      #{E ∈ hamCycles G (insert v W) | s(v, n₂) ∈ E} =
        #(hamPaths G W n₁ n₂) + #(hamPaths G W n₂ n₃) ∧
      #{E ∈ hamCycles G (insert v W) | s(v, n₃) ∈ E} =
        #(hamPaths G W n₁ n₃) + #(hamPaths G W n₂ n₃) := by
  classical
  have a1 := (hN n₁).2 (Or.inl rfl)
  have a2 := (hN n₂).2 (Or.inr (Or.inl rfl))
  have a3 := (hN n₃).2 (Or.inr (Or.inr rfl))
  have hW : 2 ≤ #W := Finset.one_lt_card.2 ⟨n₁, hNW _ a1, n₂, hNW _ a2, h12⟩
  have hs : ({e ∈ W | G.Adj v e} : Finset V) = {n₁, n₂, n₃} := by
    ext w
    simp only [mem_filter, mem_insert, mem_singleton, ← hN]
    exact ⟨fun h => h.2, fun h => ⟨hNW w h, h⟩⟩
  have hcount : ∀ n, G.Adj v n → #{E ∈ hamCycles G (insert v W) | s(v, n) ∈ E} =
      #(hamPaths G W n n₁) + (#(hamPaths G W n n₂) + #(hamPaths G W n n₃)) := by
    intro n hn
    rw [card_cycles_through_edge G hv hW hn, hs, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  have e1 := hcount n₁ a1
  have e2 := hcount n₂ a2
  have e3 := hcount n₃ a3
  rw [hamPaths_self hW, Finset.card_empty] at e1 e2 e3
  rw [card_hamPaths_symm G W n₂ n₁] at e2
  rw [card_hamPaths_symm G W n₃ n₁, card_hamPaths_symm G W n₃ n₂] at e3
  refine ⟨card_hamCycles_three G hv h12 h23 h13 a1 a2 a3 (fun w _ h => (hN w).1 h), ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

/-- Lemma 2.4, first part: in a cubic graph the number of hamiltonian cycles through two given
edges at a vertex is congruent mod 2 to the number of all hamiltonian cycles. -/
theorem cubic_pair_parity (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    {v n₁ n₂ : V} (h1 : G.Adj v n₁) (h2 : G.Adj v n₂) (hne : n₁ ≠ n₂) :
    #{E ∈ hamCycles G univ | s(v, n₁) ∈ E ∧ s(v, n₂) ∈ E} ≡ #(hamCycles G univ) [MOD 2] := by
  obtain ⟨n₃, h13, h23, hN⟩ := exists_third G (hc v) h1 h2 hne
  have hi : insert v (univ.erase v) = (univ : Finset V) := Finset.insert_erase (mem_univ v)
  have hv : v ∉ (univ.erase v : Finset V) := by simp
  have hNW : ∀ w, G.Adj v w → w ∈ (univ.erase v : Finset V) := fun w hw => by simp [hw.ne']
  have hW : 2 ≤ #(univ.erase v : Finset V) :=
    Finset.one_lt_card.2 ⟨n₁, hNW _ h1, n₂, hNW _ h2, hne⟩
  have hodd : ∀ u ∈ (univ.erase v : Finset V), Odd (degOn G (insert v (univ.erase v)) u) :=
    fun u _ => by rw [hi, degOn_univ, hc u]; decide
  obtain ⟨p0, p1, p2, p3⟩ := cycles_at_three G hv hne h23 h13 hN hNW
  have q1 := even_cycles_through_edge G hv hW h1 hodd
  have q2 := even_cycles_through_edge G hv hW h2 hodd
  have q3 := even_cycles_through_edge G hv hW ((hN n₃).2 (Or.inr (Or.inr rfl))) hodd
  rw [p1] at q1
  rw [p2] at q2
  rw [p3] at q3
  have := card_cycles_through_pair G hv hne h1 h2
  rw [hi] at this p0
  rw [this, p0]
  rw [Nat.even_iff] at q1 q2 q3
  unfold Nat.ModEq
  omega

/-- The hamiltonian paths from `x` to a neighbour `n` of `x` correspond to the hamiltonian cycles
through the edge `xn`. -/
theorem card_hamPaths_eq_cycles_through_edge (G : SimpleGraph V) {W : Finset V} {x n : V}
    (hx : x ∉ W) (hW : 2 ≤ #W) (hn : G.Adj x n) :
    #(hamPaths G (insert x W) x n) = #{E ∈ hamCycles G (insert x W) | s(x, n) ∈ E} := by
  classical
  rw [card_cycles_through_edge G hx hW hn, card_hamPaths_insert G hx hn.ne']
  exact Finset.sum_congr rfl fun e _ => card_hamPaths_symm G W e n

/-- The hamiltonian paths from `y` to a neighbour `x` of `y` with last edge `wx` correspond to
the hamiltonian cycles through the edges `xy` and `xw`. -/
theorem paths_last_edge_eq_cycles_pair (G : SimpleGraph V) {W : Finset V} {x y w : V}
    (hy : y ∉ insert x W) (hx : x ∉ W) (hw : w ∈ W) (hxw : G.Adj x w) (hxy : G.Adj x y) :
    #{l ∈ hamPaths G (insert y (insert x W)) y x | [w, x] <:+ l} =
      #{E ∈ hamCycles G (insert x (insert y W)) | s(x, y) ∈ E ∧ s(x, w) ∈ E} := by
  classical
  have hyx : y ≠ x := fun h => hy (by simp [h])
  have hyW : y ∉ W := fun h => hy (by simp [h])
  have hyw : y ≠ w := fun h => hyW (h ▸ hw)
  have hx' : x ∉ insert y W := by
    rw [mem_insert]
    rintro (h | h)
    · exact hyx h.symm
    · exact hx h
  rw [card_paths_last_edge G hy hx hw hxw, card_cycles_through_pair G hx' hyw hxy hxw,
    card_hamPaths_insert G hyW hyw.symm]
  exact Finset.sum_congr rfl fun e _ => card_hamPaths_symm G W w e

/-- A vertex `x` with the neighbours `y, a, b`: every hamiltonian cycle of `G - y` uses the edges
`xa` and `xb`. -/
theorem deg_two_edges (G : SimpleGraph V) {x y a b : V} (hyx : y ≠ x)
    (hN : ∀ z, G.Adj x z ↔ z = y ∨ z = a ∨ z = b) {E : Finset (Sym2 V)}
    (hE : E ∈ hamCycles G (univ.erase y)) : s(x, a) ∈ E ∧ s(x, b) ∈ E := by
  have h1 : insert x ((univ.erase y).erase x) = univ.erase y :=
    Finset.insert_erase (by simp [hyx.symm])
  rw [← h1] at hE
  obtain ⟨h, e, hab, hh, he, hha, hea, hE'⟩ := two_edges_at (by simp) hE
  have hh' : h ≠ y := by
    intro h0
    rw [h0] at hh
    simp at hh
  have he' : e ≠ y := by
    intro h0
    rw [h0] at he
    simp at he
  rcases (hN h).1 hha with rfl | rfl | rfl
  · exact absurd rfl hh'
  · rcases (hN e).1 hea with rfl | rfl | rfl
    · exact absurd rfl he'
    · exact absurd rfl hab
    · exact ⟨(hE' _).2 (Or.inl rfl), (hE' _).2 (Or.inr rfl)⟩
  · rcases (hN e).1 hea with rfl | rfl | rfl
    · exact absurd rfl he'
    · exact ⟨(hE' _).2 (Or.inr rfl), (hE' _).2 (Or.inl rfl)⟩
    · exact absurd rfl hab

/-- Lemma 2.4, second part (Thomason): in a cubic graph, `h(G - y) ≡ h(G)` mod 2 for every
vertex `y`. -/
theorem cubic_deleted_parity (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (y : V) : #(hamCycles G (univ.erase y)) ≡ #(hamCycles G univ) [MOD 2] := by
  have hodd : ∀ v, Odd (G.degree v) := fun v => by rw [hc v]; decide
  have hpos : 0 < #(G.neighborFinset y) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hc y]
    norm_num
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
  rw [SimpleGraph.mem_neighborFinset] at hx
  obtain ⟨w, hxw, hwy⟩ := exists_other G (hc x) hx.symm
  obtain ⟨w', hyw', hww', hN⟩ := exists_third G (hc x) hx.symm hxw (Ne.symm hwy)
  have hyx : y ≠ x := hx.ne
  have h1 : insert x ((univ.erase y).erase x) = univ.erase y :=
    Finset.insert_erase (by simp [hyx.symm])
  have h2 : insert y (univ.erase y) = (univ : Finset V) := Finset.insert_erase (mem_univ y)
  have hxW : x ∉ (univ.erase y).erase x := by simp
  have hyW : y ∉ insert x ((univ.erase y).erase x) := by rw [h1]; simp
  have hwW : w ∈ (univ.erase y).erase x := by simp [hwy, hxw.ne']
  have hp := hamPath_parity G hodd hyx hxw hwy
  have hall : ({E ∈ hamCycles G (univ.erase y) | s(x, w) ∈ E} : Finset (Finset (Sym2 V))) =
      hamCycles G (univ.erase y) :=
    Finset.filter_true_of_mem fun E hE => (deg_two_edges G hyx hN hE).1
  rw [hall] at hp
  have e := paths_last_edge_eq_cycles_pair G hyW hxW hwW hxw hx.symm
  rw [Finset.insert_comm x y, h1, h2] at e
  rw [e] at hp
  exact hp.symm.trans (cubic_pair_parity G hc hx.symm hxw (Ne.symm hwy))

/-- Lemma 2.7(a), first sentence: in a cubic graph with exactly three hamiltonian cycles, two
edges with a common end lie together on exactly one hamiltonian cycle, and every edge lies on
exactly two. -/
theorem threeH_pair_unique (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (h3 : #(hamCycles G univ) = 3) {v n₁ n₂ : V} (h1 : G.Adj v n₁) (h2 : G.Adj v n₂)
    (hne : n₁ ≠ n₂) :
    #{E ∈ hamCycles G univ | s(v, n₁) ∈ E ∧ s(v, n₂) ∈ E} = 1 ∧
      #{E ∈ hamCycles G univ | s(v, n₁) ∈ E} = 2 := by
  obtain ⟨n₃, h13, h23, hN⟩ := exists_third G (hc v) h1 h2 hne
  have hi : insert v (univ.erase v) = (univ : Finset V) := Finset.insert_erase (mem_univ v)
  have hv : v ∉ (univ.erase v : Finset V) := by simp
  have hNW : ∀ w, G.Adj v w → w ∈ (univ.erase v : Finset V) := fun w hw => by simp [hw.ne']
  have hP := one_path_each G hv hne h23 h13 hN hNW (by rw [hi]; exact h3)
    (fun u _ => by rw [hi, degOn_univ, hc u]; decide)
  obtain ⟨-, p1, -, -⟩ := cycles_at_three G hv hne h23 h13 hN hNW
  have := card_cycles_through_pair G hv hne h1 h2
  rw [hi] at this p1
  rw [this, p1, hP.1, hP.2.2]
  exact ⟨rfl, rfl⟩

/-- `x` is on `S_y`: some edge `xw` of `C - y` lies on an odd number of hamiltonian cycles of
`C - y`. -/
def OnS (C : SimpleGraph V) (y x : V) : Prop :=
  ∃ w, C.Adj x w ∧ w ≠ y ∧ Odd #{E ∈ hamCycles C (univ.erase y) | s(x, w) ∈ E}

/-- Statement (1) of Section 2: if all degrees are odd and `x` is on `S_y`, there is a
hamiltonian path from `y` to `x`. -/
theorem hamPath_of_onS (C : SimpleGraph V) [DecidableRel C.Adj] (hodd : ∀ v, Odd (C.degree v))
    {y x : V} (hyx : y ≠ x) (h : OnS C y x) : (hamPaths C univ y x).Nonempty := by
  obtain ⟨w, hxw, hwy, ho⟩ := h
  have hp := hamPath_parity C hodd hyx hxw hwy
  have h0 : 0 < #{l ∈ hamPaths C univ y x | [w, x] <:+ l} := by
    rw [Nat.odd_iff] at ho
    unfold Nat.ModEq at hp
    omega
  obtain ⟨l, hl⟩ := Finset.card_pos.1 h0
  exact ⟨l, (mem_filter.1 hl).1⟩

/-- Lemma 6.1(a): in a cubic graph with an odd number of hamiltonian cycles, a neighbour `w` of
`y` and the neighbours `x ≠ y` of `w` are on `S_y`. -/
theorem onS_of_near (C : SimpleGraph V) [DecidableRel C.Adj] (hc : ∀ v, C.degree v = 3)
    (h : Odd #(hamCycles C univ)) {y w : V} (hyw : C.Adj y w) :
    OnS C y w ∧ ∀ x, C.Adj w x → x ≠ y → OnS C y x := by
  have hy : Odd #(hamCycles C (univ.erase y)) := by
    have := cubic_deleted_parity C hc y
    rw [Nat.odd_iff] at h ⊢
    unfold Nat.ModEq at this
    omega
  obtain ⟨a, hwa, hay⟩ := exists_other C (hc w) hyw.symm
  obtain ⟨b, hyb, hab, hN⟩ := exists_third C (hc w) hyw.symm hwa (Ne.symm hay)
  have hwb : C.Adj w b := (hN b).2 (Or.inr (Or.inr rfl))
  have halla : ({E ∈ hamCycles C (univ.erase y) | s(w, a) ∈ E} : Finset (Finset (Sym2 V))) =
      hamCycles C (univ.erase y) :=
    Finset.filter_true_of_mem fun E hE => (deg_two_edges C hyw.ne hN hE).1
  have hallb : ({E ∈ hamCycles C (univ.erase y) | s(w, b) ∈ E} : Finset (Finset (Sym2 V))) =
      hamCycles C (univ.erase y) :=
    Finset.filter_true_of_mem fun E hE => (deg_two_edges C hyw.ne hN hE).2
  refine ⟨⟨a, hwa, hay, by rw [halla]; exact hy⟩, fun x hwx hxy => ?_⟩
  refine ⟨w, hwx.symm, hyw.ne', ?_⟩
  rcases (hN x).1 hwx with rfl | rfl | rfl
  · exact absurd rfl hxy
  · rw [Sym2.eq_swap, halla]
    exact hy
  · rw [Sym2.eq_swap, hallb]
    exact hy

/-- Lemma 6.1(b): in a cubic graph with an odd number of hamiltonian cycles, if `x ≠ y` is not on
`S_y` and `x'` is a neighbour of `x`, then `C - y` has at least two hamiltonian paths from `x`
to `x'`. -/
theorem two_paths_of_not_onS (C : SimpleGraph V) [DecidableRel C.Adj]
    (hc : ∀ v, C.degree v = 3) (h : Odd #(hamCycles C univ)) {y x x' : V} (hyx : y ≠ x)
    (hn : ¬OnS C y x) (hxx' : C.Adj x x') : 2 ≤ #(hamPaths C (univ.erase y) x x') := by
  have hy : Odd #(hamCycles C (univ.erase y)) := by
    have := cubic_deleted_parity C hc y
    rw [Nat.odd_iff] at h ⊢
    unfold Nat.ModEq at this
    omega
  have hnadj : ∀ z, C.Adj x z → z ≠ y := by
    rintro z hz rfl
    exact hn (onS_of_near C hc h hz.symm).1
  obtain ⟨w, hxw, hwx'⟩ := exists_other C (hc x) hxx'
  obtain ⟨w', hx'w', hww', hN⟩ := exists_third C (hc x) hxx' hxw (Ne.symm hwx')
  have hxw' : C.Adj x w' := (hN w').2 (Or.inr (Or.inr rfl))
  have h1 : insert x ((univ.erase y).erase x) = univ.erase y :=
    Finset.insert_erase (by simp [hyx.symm])
  have hxW : x ∉ (univ.erase y).erase x := by simp
  have hNW : ∀ z, C.Adj x z → z ∈ (univ.erase y).erase x := fun z hz => by
    simp [hz.ne', hnadj z hz]
  have hW : 2 ≤ #((univ.erase y).erase x) :=
    Finset.one_lt_card.2 ⟨x', hNW _ hxx', w, hNW _ hxw, Ne.symm hwx'⟩
  obtain ⟨p0, p1, p2, p3⟩ := cycles_at_three C hxW (Ne.symm hwx') hww' hx'w' hN hNW
  have e := card_hamPaths_eq_cycles_through_edge C hxW hW hxx'
  rw [h1] at p0 p1 p2 p3 e
  have n1 : ¬Odd #{E ∈ hamCycles C (univ.erase y) | s(x, x') ∈ E} :=
    fun ho => hn ⟨x', hxx', hnadj _ hxx', ho⟩
  have n2 : ¬Odd #{E ∈ hamCycles C (univ.erase y) | s(x, w) ∈ E} :=
    fun ho => hn ⟨w, hxw, hnadj _ hxw, ho⟩
  rw [Nat.odd_iff] at n1 n2 hy
  rw [e]
  omega

/-- Theorem B, first paragraph.  Let all degrees of `G` be odd, let `G` have exactly three
hamiltonian cycles, let `C` be their union, and let `y` be a vertex whose degree in `G` is not 3.
Then there are two vertices `x ≠ x'`, joined to `y` in `G`, such that `C` has no hamiltonian path
from `y` to `x` or to `x'`, `C - y` has none from `x` to `x'`, `x` and `x'` are not adjacent in
`C`, and neither is adjacent in `C` to `y` or to a neighbour of `y` in `C`. -/
theorem three_vertex_pattern (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v, Odd (G.degree v)) (h3 : #(hamCycles G univ) = 3) {y : V}
    (hy : G.degree y ≠ 3) :
    ∃ x x', x ≠ x' ∧ y ≠ x ∧ y ≠ x' ∧ G.Adj y x ∧ G.Adj y x' ∧
      hamPaths (hcUnion G) univ y x = ∅ ∧ hamPaths (hcUnion G) univ y x' = ∅ ∧
      hamPaths (hcUnion G) (univ.erase y) x x' = ∅ ∧ ¬(hcUnion G).Adj x x' ∧
      ¬(hcUnion G).Adj y x ∧ ¬(hcUnion G).Adj y x' ∧
      ∀ w, (hcUnion G).Adj y w → ¬(hcUnion G).Adj w x ∧ ¬(hcUnion G).Adj w x' := by
  classical
  obtain ⟨hle, hcub, hcyc⟩ := hcUnion_cubic G hodd h3
  have hoddC : ∀ v, Odd ((hcUnion G).degree v) := fun v => by rw [hcub v]; decide
  have hoddh : Odd #(hamCycles (hcUnion G) univ) := by rw [hcyc, h3]; decide
  have hsub : (hcUnion G).neighborFinset y ⊆ G.neighborFinset y := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hle hw
  have h5 := Finset.card_le_card hsub
  have h6 := Finset.card_le_card_sdiff_add_card (s := G.neighborFinset y)
    (t := (hcUnion G).neighborFinset y)
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
    hcub y] at h5
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
    hcub y] at h6
  have ho := hodd y
  rw [Nat.odd_iff] at ho
  have h7 : 1 < #(G.neighborFinset y \ (hcUnion G).neighborFinset y) := by omega
  obtain ⟨x, hx, x', hx', hxx'⟩ := Finset.one_lt_card.1 h7
  rw [mem_sdiff, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx hx'
  have bx := hcUnion_extra_edge G hx.1 hx.2
  have bx' := hcUnion_extra_edge G hx'.1 hx'.2
  have h2 : insert y (univ.erase y) = (univ : Finset V) := Finset.insert_erase (mem_univ y)
  have hno : hamPaths (hcUnion G) (univ.erase y) x x' = ∅ := by
    by_contra hne
    obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hl1 := mem_hamPaths.1 hl
    have hl' : l ∈ hamPaths G (univ.erase y) x x' :=
      mem_hamPaths.2 ⟨hl1.nodup, hl1.mem, hl1.chain.imp fun _ _ h => hle h, hl1.head, hl1.last⟩
    have hcnt := card_cycles_through_pair G (W := univ.erase y) (v := y) (by simp) hxx' hx.1 hx'.1
    have hpos : 0 < #{E ∈ hamCycles G (insert y (univ.erase y)) |
        s(y, x) ∈ E ∧ s(y, x') ∈ E} := by
      rw [hcnt]
      exact Finset.card_pos.2 ⟨l, hl'⟩
    obtain ⟨E, hE⟩ := Finset.card_pos.1 hpos
    rw [mem_filter, h2] at hE
    exact hx.2 (hcUnion_adj.2 ⟨E, hE.1, hE.2.1⟩)
  have hnS : ¬OnS (hcUnion G) y x := fun h => by
    have := hamPath_of_onS (hcUnion G) hoddC hx.1.ne h
    rw [bx] at this
    exact Finset.not_nonempty_empty this
  have hnS' : ¬OnS (hcUnion G) y x' := fun h => by
    have := hamPath_of_onS (hcUnion G) hoddC hx'.1.ne h
    rw [bx'] at this
    exact Finset.not_nonempty_empty this
  refine ⟨x, x', hxx', hx.1.ne, hx'.1.ne, hx.1, hx'.1, bx, bx', hno, fun hadj => ?_, hx.2, hx'.2,
    fun w hw => ⟨fun hwx => hnS ((onS_of_near (hcUnion G) hcub hoddh hw).2 x hwx hx.1.ne'),
      fun hwx => hnS' ((onS_of_near (hcUnion G) hcub hoddh hw).2 x' hwx hx'.1.ne')⟩⟩
  have := two_paths_of_not_onS (hcUnion G) hcub hoddh hx.1.ne hnS hadj
  rw [hno] at this
  simp at this

/-! ### Axioms -/

#print axioms mem_hamPaths
#print axioms mem_hamPaths_univ
#print axioms mem_hamCycles
#print axioms mem_hamCycles_univ
#print axioms mem_hamCycles_iff_induce
#print axioms even_paths_to_even
#print axioms hamPath_parity
#print axioms hcUnion_cubic
#print axioms hcUnion_extra_edge
#print axioms hamConnected_of_deleted_unique
#print axioms eq_hcUnion_of_deleted_unique
#print axioms klee_cubic
#print axioms klee_deleted_unique
#print axioms klee_hamConnected
#print axioms eq_hcUnion_of_klee
#print axioms K4_three
#print axioms prism_three
#print axioms K33_six
#print axioms K4_isKlee
#print axioms prism_isKlee
#print axioms cubic_pair_parity
#print axioms cubic_deleted_parity
#print axioms threeH_pair_unique
#print axioms hamPath_of_onS
#print axioms onS_of_near
#print axioms two_paths_of_not_onS
#print axioms three_vertex_pattern

end HM20
