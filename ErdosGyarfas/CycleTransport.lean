import ErdosGyarfas.CycleSums
import ErdosGyarfas.PathSubgraphs

/-! Pulling actual cycle walks into a containing core preserves their counts and masses. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

theorem comap_cycle_subgraph (K C : G.Subgraph) (hCK : C ≤ K) (L : ℕ)
    (hC : IsShortCycleSubgraph G L C) : IsShortCycleSubgraph K.coe L (C.comap K.hom) := by
  classical
  obtain ⟨v, p, hp, hlen, rfl⟩ := hC
  obtain ⟨q, hq⟩ := exists_walk_lift_to_subgraph G K p hCK
  have hqp : q.IsCycle :=
    (Walk.map_isCycle_iff_of_injective (p := q) (f := K.hom) Subtype.val_injective).mp (by rw [hq]; exact hp)
  have hqgraph : q.toSubgraph = p.toSubgraph.comap K.hom := by
    calc
      _ = (q.toSubgraph.map K.hom).comap K.hom :=
        (subgraph_comap_map_of_injective K.hom Subtype.val_injective q.toSubgraph).symm
      _ = _ := by rw [← Walk.toSubgraph_map, hq]
  have hqlen : q.length = p.length := by simpa only [Walk.length_map] using congrArg Walk.length hq
  exact ⟨_, q, hqp, hqlen.trans_le hlen, hqgraph⟩

variable [Fintype V]

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
/-- The cycle estimate applies to the ambient cycles contained in a native core. -/
theorem subgraph_core_cycle_mass_le [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v))
    (hz : ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank K.coe ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2) (L : ℕ) (φ : V → ℝ) :
    (∑ C ∈ (shortCycleSubgraphs G L).filter (fun C => C ≤ K),
      β⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, φ v.val ^ 2) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ∑ v : K.verts, φ v.val ^ 2 := by
  classical
  let S := (shortCycleSubgraphs G L).filter (fun C => C ≤ K)
  let f (C : G.Subgraph) := C.comap K.hom
  let F (D : K.coe.Subgraph) := β⁻¹ ^ Nat.card D.edgeSet * ∑ v : D.verts, φ v.val.val ^ 2
  have hmap : S.image f ⊆ shortCycleSubgraphs K.coe L := by
    intro D hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hD
    obtain ⟨hC', hCK⟩ := mem_filter.mp hC
    exact (mem_shortCycleSubgraphs K.coe L _).mpr
      (comap_cycle_subgraph G K C hCK L ((mem_shortCycleSubgraphs G L C).mp hC'))
  have hinj : Set.InjOn f S := by
    intro C hC D hD he
    have hh := congrArg (fun X : K.coe.Subgraph => X.map K.hom) he
    simpa only [f, subgraph_map_comap_inclusion K C (mem_filter.mp hC).2,
      subgraph_map_comap_inclusion K D (mem_filter.mp hD).2] using hh
  have hweight (C : G.Subgraph) (hC : C ∈ S) :
      F (f C) = β⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, φ v.val ^ 2 := by
    dsimp [F, f]
    rw [subgraph_comap_inclusion_edge_card K C (mem_filter.mp hC).2]
    congr 1
    exact Fintype.sum_equiv (subgraphComapInclusionIso K C (mem_filter.mp hC).2).toEquiv _ _ (fun _ => rfl)
  have hd (v : K.verts) : K.coe.degree v = 2 ∨ K.coe.degree v = 3 := by
    rw [subgraph_coe_degree_eq_neighbor_card G K v]
    exact subgraph_degrees_two_or_three G h3 K hmin v.val v.property
  have hz' : ∃ v : K.verts, K.coe.degree v = 2 := by
    obtain ⟨z, hzK, hdeg⟩ := hz
    exact ⟨⟨z, hzK⟩, (subgraph_coe_degree_eq_neighbor_card G K ⟨z, hzK⟩).trans hdeg⟩
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  have hβp : 0 < β := by linarith
  calc
    _ = ∑ C ∈ S, F (f C) := sum_congr rfl fun C hC => (hweight C hC).symm
    _ = ∑ D ∈ S.image f, F D := (sum_image hinj).symm
    _ ≤ ∑ D ∈ shortCycleSubgraphs K.coe L, F D := sum_le_sum_of_subset_of_nonneg hmap (by
      intro D _ _
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hβp.le) _) (sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ _ := core_cycle_mass_le K.coe hKc hd hz' R hR hr β hβ hβ2 L (fun v => φ v.val)

end ErdosGyarfas
