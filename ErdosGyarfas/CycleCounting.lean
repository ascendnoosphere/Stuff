import ErdosGyarfas.CycleOrientations
import ErdosGyarfas.CyclicTrace

/-! Exact counts of undirected cycles from rooted orientations and the directed-edge trace. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def cycleSubgraphs (q : ℕ) : Finset G.Subgraph :=
  (shortCycleSubgraphs G q).filter fun C => Nat.card C.edgeSet = q

noncomputable def cycleCount (q : ℕ) : ℕ := (cycleSubgraphs G q).card

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem mem_cycleSubgraphs (q : ℕ) (C : G.Subgraph) :
    C ∈ cycleSubgraphs G q ↔ ∃ v : V, ∃ p : G.Walk v v,
      p.IsCycle ∧ p.length = q ∧ p.toSubgraph = C := by
  constructor
  · intro hC
    obtain ⟨hC, hcard⟩ := mem_filter.mp hC
    obtain ⟨v, p, hp, _, hgraph⟩ := (mem_shortCycleSubgraphs G q C).mp hC
    refine ⟨v, p, hp, ?_, hgraph⟩
    rw [← trail_subgraph_edge_card G p hp.isTrail, hgraph, hcard]
  · rintro ⟨v, p, hp, hlen, rfl⟩
    exact mem_filter.mpr ⟨(mem_shortCycleSubgraphs G q _).mpr ⟨v, p, hp, hlen.le, rfl⟩,
      (trail_subgraph_edge_card G p hp.isTrail).trans hlen⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem cycleCount_pos_iff_hasCycleLength (q : ℕ) : 0 < cycleCount G q ↔ HasCycleLength G q := by
  change 0 < (cycleSubgraphs G q).card ↔ _
  rw [card_pos]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨v, p, hp, hlen, _⟩ := (mem_cycleSubgraphs G q C).mp hC
    exact ⟨v, p, hp, hlen⟩
  · rintro ⟨v, p, hp, hlen⟩
    exact ⟨p.toSubgraph, (mem_cycleSubgraphs G q _).mpr ⟨v, p, hp, hlen, rfl⟩⟩

theorem sum_simpleRootedCycles_eq_twice_length_count (q : ℕ) :
    (∑ v : V, ((simpleRootedCycles G q v).card : ℝ)) = 2 * (q : ℝ) * cycleCount G q := by
  have he := simpleRootedCycles_weighted_sum G q (fun r _ => if r = q then 1 else 0)
  have hleft : (∑ r ∈ range (q + 1), ∑ v : V,
      ((simpleRootedCycles G r v).card : ℝ) * (if r = q then 1 else 0)) =
      ∑ v : V, ((simpleRootedCycles G q v).card : ℝ) := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero]
    rw [sum_ite_eq']
    simp only [mem_range, Nat.lt_succ_self, if_true]
  have hright : (∑ C ∈ shortCycleSubgraphs G q, ∑ _v : C.verts,
      (if Nat.card C.edgeSet = q then (1 : ℝ) else 0)) = (q : ℝ) * cycleCount G q := by
    have hf : (∑ C ∈ shortCycleSubgraphs G q, ∑ _v : C.verts,
        (if Nat.card C.edgeSet = q then (1 : ℝ) else 0)) =
        ∑ C ∈ cycleSubgraphs G q, (Fintype.card C.verts : ℝ) := by
      rw [cycleSubgraphs, sum_filter]
      apply sum_congr rfl
      intro C _
      split_ifs <;> simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, mul_zero, sum_const_zero]
    rw [hf]
    calc
      _ = ∑ _C ∈ cycleSubgraphs G q, (q : ℝ) := by
        apply sum_congr rfl
        intro C hC
        obtain ⟨hs, hlen⟩ := mem_filter.mp hC
        have hv := shortCycleSubgraph_edge_card_eq_verts G q C ((mem_shortCycleSubgraphs G q C).mp hs)
        rw [← Nat.card_eq_fintype_card, ← hv, hlen]
      _ = _ := by simp only [sum_const, nsmul_eq_mul, cycleCount]; ring
  rw [hleft, hright] at he
  exact he.trans (by ring)

noncomputable def simpleClosed (q : ℕ) : Finset (RootedReturn G q) :=
  (closedNonbacktracking G q).filter fun w => w.2.1.IsCycle

@[simp] theorem mem_simpleClosed (q : ℕ) (w : RootedReturn G q) :
    w ∈ simpleClosed G q ↔ w.2.1.IsCycle := by
  constructor
  · intro hw
    exact (mem_filter.mp hw).2
  · intro hw
    apply mem_filter.mpr
    refine ⟨?_, hw⟩
    simp only [closedNonbacktracking, mem_filter, mem_univ, true_and]
    exact ⟨isCycle_nonbacktracking hw, w.2.property ▸ hw.three_le_length, hw.snd_ne_penultimate.symm⟩

theorem simpleClosed_card (q : ℕ) :
    (simpleClosed G q).card = ∑ v : V, (simpleRootedCycles G q v).card := by
  let A := Σ v : V, {p : G.Walk v v // p ∈ simpleRootedCycles G q v}
  let B := {w : RootedReturn G q // w ∈ simpleClosed G q}
  let f : A → B := fun w => ⟨⟨w.1, ⟨w.2.val, ((mem_simpleRootedCycles G q w.1 w.2.val).mp w.2.property).1⟩⟩,
    (mem_simpleClosed G q _).mpr ((mem_simpleRootedCycles G q w.1 w.2.val).mp w.2.property).2⟩
  let g : B → A := fun w => ⟨w.val.1, ⟨w.val.2.val,
    (mem_simpleRootedCycles G q _ _).mpr ⟨w.val.2.property, (mem_simpleClosed G q w.val).mp w.property⟩⟩⟩
  let e : A ≃ B := { toFun := f, invFun := g, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  simpa only [A, B, Fintype.card_sigma, Fintype.card_coe] using he.symm

theorem closedNonbacktracking_card_partition (q : ℕ) :
    (simpleClosed G q).card + (nonsimpleClosed G q).card = (closedNonbacktracking G q).card :=
  filter_card_add_filter_neg_card_eq_card (s := closedNonbacktracking G q) (fun w => w.2.1.IsCycle)

/-- Each undirected simple cycle contributes one starting point per edge and two directions. -/
theorem twice_length_cycleCount_eq_trace_sub_nonsimple (q : ℕ) (hq : 3 ≤ q) :
    2 * (q : ℝ) * cycleCount G q =
      Matrix.trace (nonbacktrackingMatrix G ^ q) - (nonsimpleClosed G q).card := by
  have he : ((simpleClosed G q).card : ℝ) + (nonsimpleClosed G q).card = (closedNonbacktracking G q).card := by
    exact_mod_cast closedNonbacktracking_card_partition G q
  have hs : ((simpleClosed G q).card : ℝ) = 2 * (q : ℝ) * cycleCount G q := by
    rw [simpleClosed_card]
    push_cast
    exact sum_simpleRootedCycles_eq_twice_length_count G q
  rw [trace_pow_eq_card_closedNonbacktracking G q hq]
  linarith only [he, hs]

theorem cycleCount_lower_of_trace_difference (q : ℕ) (hq : 3 ≤ q) (L : ℝ)
    (hL : L ≤ Matrix.trace (nonbacktrackingMatrix G ^ q) - (nonsimpleClosed G q).card) :
    L / (2 * q) ≤ (cycleCount G q : ℝ) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr
  rw [← twice_length_cycleCount_eq_trace_sub_nonsimple G q hq] at hL
  simpa only [mul_comm] using hL

end ErdosGyarfas
