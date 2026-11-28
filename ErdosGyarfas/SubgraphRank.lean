import ErdosGyarfas.Rank
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Rank and edge counts under subgraph inclusions and injective graph maps. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem cycleRank_iso (e : G ≃g H) : cycleRank G = cycleRank H := by
  unfold cycleRank
  rw [Nat.card_congr e.mapEdgeSet, Nat.card_congr e.connectedComponentEquiv,
    Nat.card_congr e.toEquiv]

theorem subgraph_edge_card (J : G.Subgraph) : Nat.card J.coe.edgeSet = Nat.card J.edgeSet := by
  let f : J.coe.edgeSet → J.edgeSet := fun e => ⟨Sym2.map Subtype.val e.val, by
    rw [← J.image_coe_edgeSet_coe]
    exact ⟨e.val, e.property, rfl⟩⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro e e' he
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val he)
  · intro e
    have he : e.val ∈ Sym2.map Subtype.val '' J.coe.edgeSet := by
      rw [J.image_coe_edgeSet_coe]
      exact e.property
    obtain ⟨a, ha, he⟩ := he
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩

theorem subgraph_comap_map_of_injective (f : H →g G) (hf : Function.Injective f) (D : H.Subgraph) :
    (D.map f).comap f = D := by
  ext u v
  · constructor
    · rintro ⟨w, hw, he⟩
      exact hf he ▸ hw
    · intro hu
      exact ⟨u, hu, rfl⟩
  · constructor
    · rintro ⟨_, a, b, hab, ha, hb⟩
      exact hf ha ▸ hf hb ▸ hab
    · intro hab
      exact ⟨D.adj_sub hab, u, v, hab, rfl, rfl⟩

theorem subgraph_map_comap_inclusion (K C : G.Subgraph) (hCK : C ≤ K) :
    (C.comap K.hom).map K.hom = C := by
  ext u v
  · constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hu
      exact ⟨⟨u, hCK.1 hu⟩, hu, rfl⟩
  · constructor
    · rintro ⟨a, b, ⟨_, hab⟩, rfl, rfl⟩
      exact hab
    · intro hab
      exact ⟨⟨u, hCK.1 (C.edge_vert hab)⟩, ⟨v, hCK.1 (C.edge_vert hab.symm)⟩,
        ⟨hCK.2 hab, hab⟩, rfl, rfl⟩

def subgraphComapInclusionIso (K C : G.Subgraph) (hCK : C ≤ K) :
    (C.comap K.hom).coe ≃g C.coe where
  toFun v := ⟨v.val.val, v.property⟩
  invFun v := ⟨⟨v.val, hCK.1 v.property⟩, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    exact ⟨fun h => ⟨hCK.2 h, h⟩, fun h => h.2⟩

theorem subgraph_comap_inclusion_edge_card (K C : G.Subgraph) (hCK : C ≤ K) :
    Nat.card (C.comap K.hom).edgeSet = Nat.card C.edgeSet := by
  rw [← subgraph_edge_card, ← subgraph_edge_card]
  exact Nat.card_congr (subgraphComapInclusionIso K C hCK).mapEdgeSet

/-- The image of an injective graph map has exactly the original graph. -/
noncomputable def injectiveImageIso (f : H →g G) (hf : Function.Injective f) :
    H ≃g ((⊤ : H.Subgraph).map f).coe where
  toEquiv := Equiv.ofBijective
    (fun v => ⟨f v, Set.mem_image_of_mem f (Set.mem_univ v)⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), by
      rintro ⟨v, w, _, rfl⟩
      exact ⟨w, rfl⟩⟩
  map_rel_iff' := by
    intro u v
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have hau : a = u := hf ha
      have hbv : b = v := hf hb
      simpa only [hau, hbv] using hab
    · intro huv
      exact ⟨u, v, huv, rfl, rfl⟩

theorem injectiveImage_edge_card (f : H →g G) (hf : Function.Injective f) :
    Nat.card ((⊤ : H.Subgraph).map f).edgeSet = Nat.card H.edgeSet := by
  rw [← subgraph_edge_card]
  exact (Nat.card_congr (injectiveImageIso f hf).mapEdgeSet).symm

variable [Fintype V] (G)

theorem graph_neighbor_card_sum : (∑ v : V, Nat.card (G.neighborSet v)) = 2 * Nat.card G.edgeSet := by
  classical
  have hd (v : V) : G.degree v = Nat.card (G.neighborSet v) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
  calc
    _ = ∑ v : V, G.degree v := sum_congr rfl fun v _ => (hd v).symm
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    _ = _ := by rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

omit [Fintype V] in
theorem subgraph_neighbor_card_sum (J : G.Subgraph) [Fintype J.verts] :
    (∑ v : J.verts, Nat.card (J.neighborSet v)) = 2 * Nat.card J.edgeSet := by
  classical
  calc
    _ = ∑ v : J.verts, Nat.card (J.coe.neighborSet v) := by
      apply sum_congr rfl
      intro v _
      exact (Nat.card_congr (Subgraph.coeNeighborSetEquiv v)).symm
    _ = 2 * Nat.card J.coe.edgeSet := graph_neighbor_card_sum J.coe
    _ = _ := by rw [subgraph_edge_card]

theorem subgraph_exists_connected_rank (J : G.Subgraph) (hc : J.coe.Connected)
    (k : ℕ) (hk : k ≤ cycleRank J.coe) :
    ∃ K : G.Subgraph, K ≤ J ∧ K.verts = J.verts ∧ K.coe.Connected ∧
      cycleRank K.coe = k ∧ Nat.card K.edgeSet ≤ Nat.card J.edgeSet := by
  classical
  obtain ⟨L, hLJ, hLc, hLr, hLe⟩ := exists_connected_le_cycleRank J.coe hc k hk
  let f : L →g G := J.hom.comp (Hom.ofLE hLJ)
  have hf : Function.Injective f := Subtype.val_injective
  let K := (⊤ : L.Subgraph).map f
  let e : L ≃g K.coe := injectiveImageIso f hf
  have hKJ : K ≤ J := by
    constructor
    · rintro v ⟨w, _, rfl⟩
      exact w.property
    · rintro u v ⟨a, b, hab, rfl, rfl⟩
      exact hLJ hab
  have hverts : K.verts = J.verts := by
    apply Set.Subset.antisymm hKJ.1
    intro v hv
    exact ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩
  refine ⟨K, hKJ, hverts, e.connected_iff.mp hLc, ?_, ?_⟩
  · rw [← cycleRank_iso e]
    exact hLr
  · change Nat.card ((⊤ : L.Subgraph).map f).edgeSet ≤ Nat.card J.edgeSet
    rw [injectiveImage_edge_card f hf, ← subgraph_edge_card J]
    exact hLe

/-- Excluding an exact rank also excludes all larger ranks with the same edge budget. -/
theorem subgraph_rank_le_of_no_witness (R W : ℕ)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧ Nat.card K.edgeSet ≤ W)
    (J : G.Subgraph) (hc : J.coe.Connected) (hJ : Nat.card J.edgeSet ≤ W) :
    cycleRank J.coe ≤ R := by
  by_contra h
  obtain ⟨K, _, _, hKc, hKr, hKe⟩ := subgraph_exists_connected_rank G J hc (R + 1) (by omega)
  exact hno ⟨K, hKc, hKr, hKe.trans hJ⟩

end ErdosGyarfas
