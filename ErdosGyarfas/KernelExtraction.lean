import ErdosGyarfas.KernelCore
import ErdosGyarfas.KernelCycles
import ErdosGyarfas.SparseDichotomy

/-! Complete weighted cubic kernel extraction and the logarithmic-size kernel witness. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def coreCycleEquiv (hc : G.Connected) (K : G.Subgraph)
    (hKc : K.coe.Connected) (hr : cycleRank K.coe = cycleRank G) :
    SimpleCycleSubgraph K.coe ≃ SimpleCycleSubgraph G := by
  classical
  apply Equiv.ofBijective (fun C => ⟨C.val.map K.hom, by
    obtain ⟨v, p, hp, he⟩ := C.property
    refine ⟨v.val, p.map K.hom, hp.map Subtype.val_injective, ?_⟩
    rw [Walk.toSubgraph_map, he]⟩)
  constructor
  · intro C D hCD
    apply Subtype.ext
    have he := congrArg (fun C : G.Subgraph => C.comap K.hom) (congrArg Subtype.val hCD)
    simpa only [subgraph_comap_map_of_injective K.hom Subtype.val_injective] using he
  · rintro ⟨C, v, p, hp, he⟩
    have hle := cycle_le_rank_preserving_core G hc K hKc hr p hp
    obtain ⟨q, hq⟩ := exists_walk_lift_to_subgraph G K p hle
    have hcycle : q.IsCycle := (Walk.map_isCycle_iff_of_injective Subtype.val_injective).mp (hq.symm ▸ hp)
    refine ⟨⟨q.toSubgraph, _, q, hcycle, rfl⟩, ?_⟩
    apply Subtype.ext
    change q.toSubgraph.map K.hom = C
    rw [← Walk.toSubgraph_map, hq, he]

theorem coreCycleEquiv_edge_card (hc : G.Connected) (K : G.Subgraph)
    (hKc : K.coe.Connected) (hr : cycleRank K.coe = cycleRank G) (C : SimpleCycleSubgraph K.coe) :
    Nat.card (coreCycleEquiv G hc K hKc hr C).val.edgeSet = Nat.card C.val.edgeSet := by
  obtain ⟨v, p, hp, he⟩ := C.property
  change Nat.card (C.val.map K.hom).edgeSet = Nat.card C.val.edgeSet
  rw [← he, ← Walk.toSubgraph_map, trail_subgraph_edge_card G (p.map K.hom) (hp.map Subtype.val_injective).isTrail,
    trail_subgraph_edge_card K.coe p hp.isTrail, Walk.length_map]

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
/-- Pruning and suppression give a cubic multigraph and a length-preserving bijection of cycles. -/
theorem extract_weighted_cubic_kernel (hc : G.Connected) (hmax : ∀ v, G.degree v ≤ 3)
    (R : ℕ) (hR : 1 ≤ R) (hr : cycleRank G = R + 1) :
    ∃ K : G.Subgraph, ∃ hKc : K.coe.Connected,
      ∃ hdeg : ∀ v : K.verts, K.coe.degree v = 2 ∨ K.coe.degree v = 3,
      ∃ hbranch : ∃ v : K.verts, K.coe.degree v = 3,
      cycleRank K.coe = R + 1 ∧
      Nat.card (KernelVertex K.coe) = 2 * R ∧ Nat.card (KernelEdge K.coe) = 3 * R ∧
      (cubicKernel K.coe hKc hdeg hbranch).Connected ∧
      (∑ c : KernelEdge K.coe, kernelLength K.coe c) ≤ Nat.card G.edgeSet ∧
      ∃ e : {S : Finset (KernelEdge K.coe) // (cubicKernel K.coe hKc hdeg hbranch).IsCycle S} ≃
        SimpleCycleSubgraph G,
        ∀ S, Nat.card (e S).val.edgeSet = ∑ c ∈ S.val, kernelLength K.coe c := by
  classical
  obtain ⟨K, hKc, hKr, hdeg, hbranch, hsize, _⟩ := exists_subcubic_kernel_core G hc hmax R hR hr
  have hsame : cycleRank K.coe = cycleRank G := hKr.trans hr.symm
  let e := (kernelCycleEquiv K.coe hKc hdeg hbranch).trans (coreCycleEquiv G hc K hKc hsame)
  refine ⟨K, hKc, hdeg, hbranch, hKr, kernel_card_vertices K.coe hKc hdeg R hKr,
    kernel_card_edges K.coe hKc hdeg hbranch R hKr, cubicKernel_connected K.coe hKc hdeg hbranch,
    ?_, e, ?_⟩
  · exact (sum_kernelLength K.coe).le.trans ((subgraph_edge_card K).le.trans hsize)
  · intro S
    change Nat.card (coreCycleEquiv G hc K hKc hsame (kernelCycleEquiv K.coe hKc hdeg hbranch S)).val.edgeSet = _
    rw [coreCycleEquiv_edge_card]
    exact kernelExpansion_edge_card K.coe S.val

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
/-- The logarithmic witness has a cubic kernel with no dyadic weighted cycle. -/
theorem logarithmic_weighted_kernel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) (h3 : G.IsRegularOfDegree 3) (hfree : DyadicFree G)
    (hu : 20 ≤ log₂ (log₂ n + 2)) (hR : 3 ≤ witnessRank n) :
    ∃ J : G.Subgraph, J.coe.Connected ∧ (Nat.card J.edgeSet : ℝ) < log₂ n ∧
      cycleRank J.coe = witnessRank n + 1 ∧
      (1 / 16 : ℝ) * (log₂ n / log₂ (log₂ n + 2)) ^ (1 / 3 : ℝ) < (cycleRank J.coe : ℝ) ∧
      ∃ K : J.coe.Subgraph, ∃ hKc : K.coe.Connected,
        ∃ hdeg : ∀ v : K.verts, K.coe.degree v = 2 ∨ K.coe.degree v = 3,
        ∃ hb : ∃ v : K.verts, K.coe.degree v = 3,
        Nat.card (KernelVertex K.coe) = 2 * witnessRank n ∧
        Nat.card (KernelEdge K.coe) = 3 * witnessRank n ∧
        (cubicKernel K.coe hKc hdeg hb).Connected ∧
        ((∑ c : KernelEdge K.coe, kernelLength K.coe c : ℕ) : ℝ) < log₂ n ∧
        ∀ S : Finset (KernelEdge K.coe), (cubicKernel K.coe hKc hdeg hb).IsCycle S →
          ¬ IsDyadic (∑ c ∈ S, kernelLength K.coe c) := by
  classical
  obtain ⟨J, hJc, hJsize, hJrank, hJlower⟩ := logarithmicRankWitness G hc h3 hfree hu hR
  have hmax (v : J.verts) : J.coe.degree v ≤ 3 := by
    rw [subgraph_coe_degree_eq_neighbor_card G J v]
    calc
      _ ≤ Nat.card (G.neighborSet v.val) := Set.ncard_le_ncard (J.neighborSet_subset v.val)
      _ = G.degree v.val := by rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
      _ = 3 := h3 v.val
  obtain ⟨K, hKc, hdeg, hb, _, hv, he, hconn, hsize, e, helen⟩ :=
    extract_weighted_cubic_kernel J.coe hJc hmax (witnessRank n) (by omega) hJrank
  refine ⟨J, hJc, hJsize, hJrank, hJlower, K, hKc, hdeg, hb, hv, he, hconn, ?_, ?_⟩
  · apply lt_of_le_of_lt _ hJsize
    apply Nat.cast_le.mpr
    refine le_trans ?_ (hsize.trans (subgraph_edge_card J).le)
    apply le_of_eq
    exact Finset.sum_congr (by ext; simp only [mem_univ]) (fun _ _ => rfl)
  · intro S hS hdyadic
    let C := e ⟨S, hS⟩
    obtain ⟨v, p, hp, hC⟩ := C.property
    have hlen := helen ⟨S, hS⟩
    change Nat.card C.val.edgeSet = ∑ c ∈ S, kernelLength K.coe c at hlen
    rw [← hC, trail_subgraph_edge_card J.coe p hp.isTrail] at hlen
    apply hfree _ hdyadic
    exact ⟨v.val, p.map J.hom, hp.map Subtype.val_injective, by rw [Walk.length_map, hlen]⟩

end ErdosGyarfas
