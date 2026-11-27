import ErdosGyarfas.Walks
import ErdosGyarfas.WalkCounting

/-! A pair of short paths cannot differ below the girth threshold. -/

namespace ErdosGyarfas

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
theorem path_avoids_other_first_edge {u v w : V} (p : G.Walk u w) (hp : p.IsPath)
    (hs : p.snd ≠ v) : s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp
  | @cons u x w h p =>
    intro he
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · have hvx : v = x := by simpa [Sym2.eq_iff, h.ne] using he
      exact hs (by simpa using hvx.symm)
    · exact (Walk.cons_isPath_iff _ _ |>.mp hp).2 (p.fst_mem_support_of_mem_edges he)

/-- Distinct paths contain a cycle no longer than their combined lengths. -/
theorem paths_equal_or_short_cycle {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath) :
    p = q ∨ ∃ r, HasCycleLength G r ∧ r ≤ p.length + q.length := by
  induction p with
  | nil => exact Or.inl ((Walk.isPath_iff_eq_nil q).mp hq).symm
  | @cons u x v h p ih =>
    cases q with
    | nil =>
      have hn := (Walk.isPath_iff_eq_nil _).mp hp
      cases hn
    | @cons u y v h' q =>
      by_cases hxy : x = y
      · subst y
        rcases ih q hp.of_cons hq.of_cons with he | ⟨r, hr, hle⟩
        · exact Or.inl (by rw [he])
        · exact Or.inr ⟨r, hr, by simpa only [Walk.length_cons] using
            (hle.trans (by omega : p.length + q.length ≤ (p.length + 1) + (q.length + 1)))⟩
      · let route := (Walk.cons h' q).append p.reverse
        have havoid : s(u, x) ∉ route.edges := by
          intro he
          simp only [route, Walk.edges_append, Walk.edges_reverse, List.mem_append,
            List.mem_reverse] at he
          rcases he with he | he
          · exact path_avoids_other_first_edge (Walk.cons h' q) hq (by
              simpa using Ne.symm hxy) he
          · exact (Walk.cons_isPath_iff _ _ |>.mp hp).2 (p.fst_mem_support_of_mem_edges he)
        have hc : (Walk.cons h.symm route.bypass).IsCycle := by
          apply Path.cons_isCycle route.toPath h.symm
          intro he
          apply havoid
          rw [Sym2.eq_swap]
          exact Walk.edges_toPath_subset route he
        refine Or.inr ⟨_, ⟨x, _, hc, rfl⟩, ?_⟩
        have hle := route.length_bypass_le
        simp only [route, Walk.length_append, Walk.length_cons, Walk.length_reverse] at hle ⊢
        omega

theorem nonbacktracking_eq_of_length_sum_lt_girth {u v : V} (p q : G.Walk u v)
    (hp : Nonbacktracking p) (hq : Nonbacktracking q)
    (hshort : p.length + q.length < G.girth) : p = q := by
  have hpp := nonbacktracking_isPath_of_length_lt_girth p hp (by omega)
  have hqp := nonbacktracking_isPath_of_length_lt_girth q hq (by omega)
  rcases paths_equal_or_short_cycle p q hpp hqp with he | ⟨r, hr, hle⟩
  · exact he
  · have := HasCycleLength.girth_le G hr
    omega

theorem card_nonbacktrackingWalks_le_one [Fintype V] [DecidableRel G.Adj]
    (n : ℕ) (u v : V) (hshort : 2 * n < G.girth) :
    (nonbacktrackingWalks G n u v).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  simp only [nonbacktrackingWalks, Finset.mem_filter,
    SimpleGraph.mem_finsetWalkLength_iff] at hp hq
  exact nonbacktracking_eq_of_length_sum_lt_girth p q hp.2 hq.2 (by omega)

theorem card_nonbacktracking_return_eq_zero [Fintype V] [DecidableRel G.Adj]
    (n : ℕ) (v : V) (hn : 0 < n) (hshort : n < G.girth) :
    (nonbacktrackingWalks G n v v).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  simp only [nonbacktrackingWalks, Finset.mem_filter,
    SimpleGraph.mem_finsetWalkLength_iff] at hp
  have hg := nonbacktracking_return_girth_le p hp.2 (by omega)
  omega

end ErdosGyarfas
