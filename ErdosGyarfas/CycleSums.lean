import ErdosGyarfas.CycleClusters
import ErdosGyarfas.SimpleCycleMarking
import ErdosGyarfas.CoreWalkBounds

/-! Simple cycles counted as edge subgraphs, with two distinct rooted orientations. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

theorem cycle_subgraph_rooted_walk (L : ℕ) (C : G.Subgraph) (hC : IsShortCycleSubgraph G L C)
    (v : V) (hv : v ∈ C.verts) :
    ∃ p : G.Walk v v, p.IsCycle ∧ p.toSubgraph = C ∧ p.length = Nat.card C.edgeSet := by
  classical
  obtain ⟨u, p, hp, _, rfl⟩ := hC
  have hvp : v ∈ p.support := p.mem_verts_toSubgraph.mp hv
  let q := p.rotate hvp
  have hq : q.IsCycle := hp.rotate hvp
  have hgraph : q.toSubgraph = p.toSubgraph := Walk.toSubgraph_rotate p hvp
  exact ⟨q, hq, hgraph, (trail_subgraph_edge_card G q hq.isTrail).symm.trans
    (congrArg (fun S : G.Subgraph => Nat.card S.edgeSet) hgraph)⟩

theorem isCycle_ne_reverse {v : V} (p : G.Walk v v) (hp : p.IsCycle) : p ≠ p.reverse := by
  intro he
  have hs := congrArg Walk.snd he
  rw [Walk.snd_reverse] at hs
  exact hp.snd_ne_penultimate hs

variable [Fintype V]

noncomputable def shortCycleSubgraphs (L : ℕ) : Finset G.Subgraph :=
  univ.filter (IsShortCycleSubgraph G L)

noncomputable def shortCycleSubgraphsAt (L : ℕ) (v : V) (q : ℕ) : Finset G.Subgraph :=
  (shortCycleSubgraphs G L).filter fun C => v ∈ C.verts ∧ Nat.card C.edgeSet = q

@[simp] theorem mem_shortCycleSubgraphs (L : ℕ) (C : G.Subgraph) :
    C ∈ shortCycleSubgraphs G L ↔ IsShortCycleSubgraph G L C := by
  simp only [shortCycleSubgraphs, mem_filter, mem_univ, true_and]

@[simp] theorem mem_shortCycleSubgraphsAt (L : ℕ) (v : V) (q : ℕ) (C : G.Subgraph) :
    C ∈ shortCycleSubgraphsAt G L v q ↔ IsShortCycleSubgraph G L C ∧ v ∈ C.verts ∧ Nat.card C.edgeSet = q := by
  simp only [shortCycleSubgraphsAt, mem_filter, mem_shortCycleSubgraphs]

omit [Fintype V] in
theorem shortCycleSubgraph_length_bounds (L : ℕ) (C : G.Subgraph) (hC : IsShortCycleSubgraph G L C) :
    3 ≤ Nat.card C.edgeSet ∧ Nat.card C.edgeSet ≤ L := by
  classical
  obtain ⟨v, p, hp, hlen, rfl⟩ := hC
  rw [trail_subgraph_edge_card G p hp.isTrail]
  exact ⟨hp.three_le_length, hlen⟩

theorem shortCycleSubgraph_edge_card_eq_verts (L : ℕ) (C : G.Subgraph)
    (hC : IsShortCycleSubgraph G L C) : Nat.card C.edgeSet = Nat.card C.verts := by
  classical
  obtain ⟨v, p, hp, _, rfl⟩ := hC
  exact two_regular_subgraph_edge_card G p.toSubgraph (cycle_subgraph_neighbor_card G p hp)

variable [DecidableEq V] [DecidableRel G.Adj]

/-- Every distinct cycle contributes its two orientations to the native return count. -/
theorem twice_cycle_subgraphs_le_walks (L : ℕ) (v : V) (q : ℕ) :
    2 * (shortCycleSubgraphsAt G L v q).card ≤ (nonbacktrackingWalks G q v v).card := by
  classical
  let S := shortCycleSubgraphsAt G L v q
  have hrep (C : {C : G.Subgraph // C ∈ S}) :
      ∃ p : G.Walk v v, p.IsCycle ∧ p.toSubgraph = C.val ∧ p.length = q := by
    obtain ⟨hC, hvC, hlen⟩ := (mem_shortCycleSubgraphsAt G L v q C.val).mp C.property
    obtain ⟨p, hp, hgraph, hpLen⟩ := cycle_subgraph_rooted_walk G L C.val hC v hvC
    exact ⟨p, hp, hgraph, hpLen.trans hlen⟩
  choose p hp using hrep
  let orient (C : {C : G.Subgraph // C ∈ S}) (b : Bool) : G.Walk v v := if b then (p C).reverse else p C
  have hmem (C : {C : G.Subgraph // C ∈ S}) (b : Bool) : orient C b ∈ nonbacktrackingWalks G q v v := by
    rw [mem_nonbacktrackingWalks]
    cases b
    · exact ⟨(hp C).2.2, isCycle_nonbacktracking (hp C).1⟩
    · exact ⟨by simpa only [orient, Bool.true_eq, ↓reduceIte, Walk.length_reverse] using (hp C).2.2,
        isCycle_nonbacktracking (hp C).1.reverse⟩
  have hgraph (C : {C : G.Subgraph // C ∈ S}) (b : Bool) : (orient C b).toSubgraph = C.val := by
    cases b <;> simp only [orient, Bool.false_eq_true, ↓reduceIte, Walk.toSubgraph_reverse, (hp C).2.1]
  let f : {C : G.Subgraph // C ∈ S} × Bool → {p : G.Walk v v // p ∈ nonbacktrackingWalks G q v v} :=
    fun x => ⟨orient x.1 x.2, hmem x.1 x.2⟩
  have hf : Function.Injective f := by
    rintro ⟨C, b⟩ ⟨D, d⟩ he
    have hwalk : orient C b = orient D d := congrArg Subtype.val he
    have hCD : C = D := Subtype.ext ((hgraph C b).symm.trans
      ((congrArg Walk.toSubgraph hwalk).trans (hgraph D d)))
    subst D
    cases b <;> cases d
    · rfl
    · exact (isCycle_ne_reverse G (p C) (hp C).1 hwalk).elim
    · exact (isCycle_ne_reverse G (p C) (hp C).1 hwalk.symm).elim
    · rfl
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Nat.mul_comm] using hc

theorem twice_cycle_weights_le_walk_sum (L : ℕ) (v : V) (β : ℝ) (hβ : 0 ≤ β) :
    2 * (∑ C ∈ (shortCycleSubgraphs G L).filter (fun C => v ∈ C.verts), β⁻¹ ^ Nat.card C.edgeSet) ≤
      ∑ k ∈ range L, β⁻¹ ^ (k + 1) * (nonbacktrackingWalks G (k + 1) v v).card := by
  classical
  let S := (shortCycleSubgraphs G L).filter (fun C => v ∈ C.verts)
  let f (C : G.Subgraph) := Nat.card C.edgeSet - 1
  have hmap (C : G.Subgraph) (hC : C ∈ S) : f C ∈ range L := by
    have hc := (mem_shortCycleSubgraphs G L C).mp (mem_filter.mp hC).1
    have hbounds := shortCycleSubgraph_length_bounds G L C hc
    apply mem_range.mpr
    dsimp [f]
    omega
  have hfib (k : ℕ) : S.filter (fun C => f C = k) = shortCycleSubgraphsAt G L v (k + 1) := by
    ext C
    simp only [S, mem_filter, mem_shortCycleSubgraphs, mem_shortCycleSubgraphsAt]
    constructor
    · rintro ⟨⟨hc, hv⟩, hlen⟩
      have hbounds := shortCycleSubgraph_length_bounds G L C hc
      exact ⟨hc, hv, by dsimp [f] at hlen; omega⟩
    · rintro ⟨hc, hv, hlen⟩
      exact ⟨⟨hc, hv⟩, by dsimp [f]; omega⟩
  have hf := sum_fiberwise_of_maps_to' hmap (fun k => (β⁻¹ ^ (k + 1) : ℝ))
  have he : (∑ C ∈ S, β⁻¹ ^ (f C + 1)) = ∑ C ∈ S, β⁻¹ ^ Nat.card C.edgeSet := by
    apply sum_congr rfl
    intro C hC
    have hbounds := shortCycleSubgraph_length_bounds G L C
      ((mem_shortCycleSubgraphs G L C).mp (mem_filter.mp hC).1)
    have hlen : f C + 1 = Nat.card C.edgeSet := by dsimp [f]; omega
    rw [hlen]
  simp_rw [hfib, sum_const, nsmul_eq_mul] at hf
  rw [he] at hf
  calc
    _ = ∑ k ∈ range L, β⁻¹ ^ (k + 1) * (2 * (shortCycleSubgraphsAt G L v (k + 1)).card) := by
      rw [← hf, mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr hβ) _)
      exact_mod_cast twice_cycle_subgraphs_le_walks G L v (k + 1)

/-- The per-vertex cycle sum retains the factor from the two orientations. -/
theorem core_cycle_weights_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2) (L : ℕ) (v : V) :
    (∑ C ∈ (shortCycleSubgraphs G L).filter (fun C => v ∈ C.verts), β⁻¹ ^ Nat.card C.edgeSet) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) := by
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  have hβp : 0 < β := by linarith
  have hcyc := twice_cycle_weights_le_walk_sum G L v β hβp.le
  have hwalk := core_finite_walk_sum_le_constant G hc hd hz R hR hr β hβ hβ2 L v v
  simp only [ite_true] at hwalk
  linarith

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem subgraph_vertex_sum (C : G.Subgraph) (x : V → ℝ) :
    (∑ v : C.verts, x v.val) = ∑ v : V, if v ∈ C.verts then x v else 0 := by
  classical
  have he : (∑ v : C.verts, x v.val) = ∑ v ∈ univ.filter (fun v => v ∈ C.verts), x v := by
    apply sum_bij (fun v _ => v.val)
    · intro v _
      exact mem_filter.mpr ⟨mem_univ _, v.property⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro v hv
      exact ⟨⟨v, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩
    · intro _ _
      rfl
  simpa only [sum_filter] using he

/-- The finite simple-cycle quadratic sum, with each undirected cycle counted once. -/
theorem core_cycle_mass_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2) (L : ℕ) (x : V → ℝ) :
    (∑ C ∈ shortCycleSubgraphs G L, β⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, x v.val ^ 2) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ∑ v : V, x v ^ 2 := by
  classical
  simp_rw [subgraph_vertex_sum G _ (fun v => x v ^ 2), mul_sum]
  rw [sum_comm]
  have he (v : V) :
      (∑ C ∈ shortCycleSubgraphs G L, β⁻¹ ^ Nat.card C.edgeSet * (if v ∈ C.verts then x v ^ 2 else 0)) =
      x v ^ 2 * ∑ C ∈ (shortCycleSubgraphs G L).filter (fun C => v ∈ C.verts), β⁻¹ ^ Nat.card C.edgeSet := by
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro C _
    by_cases hv : v ∈ C.verts <;> simp [hv, mul_comm]
  simp_rw [he]
  calc
    _ ≤ ∑ v : V, x v ^ 2 * ((3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (core_cycle_weights_le G hc hd hz R hR hr β hβ hβ2 L v) (sq_nonneg _)
    _ = _ := by
      apply sum_congr rfl
      intro v _
      ring

end ErdosGyarfas
