import ErdosGyarfas.CoreBuffers

/-! A connected graph consists of a rank-preserving core and singly rooted trees. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem coreNeighborhood_eq_top (hc : G.Connected) (K : G.Subgraph)
    (hK : K.verts.Nonempty) : coreNeighborhood G K (Fintype.card V) = ⊤ := by
  obtain ⟨root, hroot⟩ := hK
  have hall (v : V) : v ∈ (coreNeighborhood G K (Fintype.card V)).verts := by
    obtain ⟨p, hp⟩ := hc.exists_isPath root v
    exact ⟨root, hroot, p, hp.length_lt.le⟩
  apply le_antisymm le_top
  exact ⟨fun v _ => hall v, fun u v huv => ⟨hall u, hall v, huv⟩⟩

/-- Maximality and a rank-increasing expansion remove the need for a separate pruning algorithm. -/
theorem exists_connected_rank_preserving_core (hc : G.Connected) (hcyc : ¬ G.IsAcyclic) :
    ∃ K : G.Subgraph, K.coe.Connected ∧
      (∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v)) ∧ cycleRank K.coe = cycleRank G := by
  classical
  have hcycle : ∃ v : V, ∃ p : G.Walk v v, p.IsCycle := by
    simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hcyc
  obtain ⟨v, p, hp⟩ := hcycle
  let S := (univ : Finset G.Subgraph).filter (fun K => K.coe.Connected ∧
    ∀ w ∈ K.verts, 2 ≤ Nat.card (K.neighborSet w))
  have hpS : p.toSubgraph ∈ S := mem_filter.mpr ⟨mem_univ _, p.toSubgraph_connected.coe,
    fun w hw => (cycle_subgraph_neighbor_card G p hp w hw).ge⟩
  obtain ⟨K, hKS, hmax⟩ := S.exists_max_image (fun K => Nat.card K.edgeSet) ⟨_, hpS⟩
  obtain ⟨hKc, hmin⟩ := (mem_filter.mp hKS).2
  refine ⟨K, hKc, hmin, le_antisymm (subgraph_cycleRank_le G hc K hKc) ?_⟩
  by_contra hr
  have htop := coreNeighborhood_eq_top G hc K (by
    obtain ⟨w⟩ := hKc.nonempty
    exact ⟨w, w.property⟩)
  have hlarge : cycleRank K.coe < cycleRank (coreNeighborhood G K (Fintype.card V)).coe := by
    rw [htop, cycleRank_iso Subgraph.topIso]
    omega
  obtain ⟨M, hKM, _, hMc, hMr, _, hMmin⟩ :=
    exists_short_core_expansion G K hKc hmin (Fintype.card V) hlarge
  have hMS : M ∈ S := mem_filter.mpr ⟨mem_univ _, hMc, hMmin⟩
  have hle := hmax M hMS
  have heq : M.edgeSet = K.edgeSet := Set.eq_of_subset_of_ncard_le
    (Subgraph.edgeSet_mono hKM) hle |>.symm
  have hMK : M ≤ K := subgraph_le_of_edgeSet_subset G M K
    (fun w hw => lt_of_lt_of_le (by decide : 0 < 2) (hMmin w hw)) heq.le
  have hMeq := le_antisymm hKM hMK
  rw [← hMeq] at hMr
  omega

def coreRemainderForest (K : G.Subgraph) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ K.Adj u v
  symm := fun _ _ hadj => ⟨hadj.1.symm, fun hK => hadj.2 hK.symm⟩
  loopless := fun _ hadj => G.irrefl hadj.1

/-- Equal ranks leave exactly one core vertex in each attached tree. -/
theorem coreRemainderForest_of_rank_eq (hc : G.Connected) (K : G.Subgraph)
    (hKc : K.coe.Connected) (hr : cycleRank K.coe = cycleRank G) :
    (coreRemainderForest G K).IsAcyclic ∧
      ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v := by
  classical
  let n := Fintype.card V
  let N := coreNeighborhood G K n
  have hN : N = ⊤ := coreNeighborhood_eq_top G hc K (by
    obtain ⟨w⟩ := hKc.nonempty
    exact ⟨w, w.property⟩)
  have hv (v : V) : v ∈ N.verts := by rw [hN]; trivial
  have hrN : cycleRank N.coe = cycleRank K.coe := by
    rw [hN, cycleRank_iso Subgraph.topIso, hr]
  obtain ⟨hforest, hroot⟩ := coreBufferForest_of_rank_eq G K hKc n hrN
  let e : coreRemainderForest G K ≃g coreBufferForest G K n := {
    toEquiv := {
      toFun := fun v => ⟨v, hv v⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    map_rel_iff' := by
      intro u v
      change (N.Adj u v ∧ ¬ K.Adj u v) ↔ (G.Adj u v ∧ ¬ K.Adj u v)
      rw [hN]
      rfl }
  refine ⟨?_, ?_⟩
  · intro v p hp
    exact hforest (p.map e.toHom) (hp.map e.injective)
  · intro v
    let c := (coreBufferForest G K n).connectedComponentMk (e v)
    obtain ⟨r, ⟨hrc, hrK⟩, huniq⟩ := hroot c
    have hreach : (coreBufferForest G K n).Reachable r (e v) :=
      ConnectedComponent.exact ((c.mem_supp_iff r).mp hrc)
    refine ⟨r.val, ⟨hrK, ?_⟩, ?_⟩
    · exact (SimpleGraph.Iso.reachable_iff (φ := e)).mp hreach
    · intro w hw
      have hwreach := (SimpleGraph.Iso.reachable_iff (φ := e)).mpr hw.2
      have hwc : e w ∈ c.supp := (c.mem_supp_iff (e w)).mpr (ConnectedComponent.sound hwreach)
      exact congrArg Subtype.val (huniq (e w) ⟨hwc, hw.1⟩)

theorem connected_tree_or_core (hc : G.Connected) :
    G.IsTree ∨ ∃ K : G.Subgraph, K.coe.Connected ∧
      (∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v)) ∧ cycleRank K.coe = cycleRank G ∧
      (coreRemainderForest G K).IsAcyclic ∧
      ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v := by
  by_cases hacyc : G.IsAcyclic
  · exact Or.inl ⟨hc, hacyc⟩
  · obtain ⟨K, hKc, hmin, hr⟩ := exists_connected_rank_preserving_core G hc hacyc
    obtain ⟨hf, hroots⟩ := coreRemainderForest_of_rank_eq G hc K hKc hr
    exact Or.inr ⟨K, hKc, hmin, hr, hf, hroots⟩

end ErdosGyarfas
