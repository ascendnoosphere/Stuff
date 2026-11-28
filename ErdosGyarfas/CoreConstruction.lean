import ErdosGyarfas.SparseWitness

/-! Structural facts used to construct the short-cycle cores. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
theorem subgraph_coe_degree_eq_neighbor_card (K : G.Subgraph) (v : K.verts) :
    K.coe.degree v = Nat.card (K.neighborSet v.val) := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Subgraph.coeNeighborSetEquiv v)

/-- Equal neighbor counts close a nonempty subgraph under all edges of a connected graph. -/
theorem subgraph_eq_of_neighbor_card (A B : G.Subgraph) (hAB : A ≤ B)
    (hBc : B.coe.Connected) (hAn : A.verts.Nonempty)
    (hcard : ∀ v ∈ A.verts, Nat.card (A.neighborSet v) = Nat.card (B.neighborSet v)) : A = B := by
  classical
  have hfull (v : V) (hv : v ∈ A.verts) (w : V) (hvw : B.Adj v w) : A.Adj v w := by
    have heq : A.neighborSet v = B.neighborSet v := by
      apply Set.eq_of_subset_of_ncard_le (Subgraph.neighborSet_subset_of_subgraph hAB v)
      change Nat.card (B.neighborSet v) ≤ Nat.card (A.neighborSet v)
      exact (hcard v hv).symm.le
    change w ∈ A.neighborSet v
    rw [heq]
    exact hvw
  have hclosed (v : V) (hv : v ∈ A.verts) (w : V) (hvw : B.Adj v w) : w ∈ A.verts :=
    A.edge_vert (hfull v hv w hvw).symm
  have hwalk : ∀ {v w : B.verts}, B.coe.Walk v w → (v : V) ∈ A.verts → (w : V) ∈ A.verts := by
    intro v w p
    induction p with
    | nil => exact id
    | @cons u v w huv p ih => exact fun hu => ih (hclosed u hu v huv)
  obtain ⟨root, hroot⟩ := hAn
  let rootB : B.verts := ⟨root, hAB.1 hroot⟩
  have hall (w : V) (hw : w ∈ B.verts) : w ∈ A.verts :=
    hwalk (Classical.choice (hBc rootB ⟨w, hw⟩)) hroot
  ext v w
  · exact ⟨fun hv => hAB.1 hv, hall v⟩
  · exact ⟨fun hvw => hAB.2 hvw, fun hvw => hfull v (hall v (B.edge_vert hvw)) w hvw⟩

/-- A cubic subgraph of a connected cubic graph must be the whole graph. -/
theorem connected_cubic_subgraph_eq_top (hGc : G.Connected) [DecidableRel G.Adj]
    (hG3 : G.IsRegularOfDegree 3) (K : G.Subgraph) (hKc : K.coe.Connected)
    (hK3 : ∀ v ∈ K.verts, Nat.card (K.neighborSet v) = 3) : K = ⊤ := by
  classical
  apply subgraph_eq_of_neighbor_card G K ⊤ le_top
    ((Subgraph.topIso (G := G)).connected_iff.mpr hGc)
  · obtain ⟨v⟩ := hKc.nonempty
    exact ⟨v, v.property⟩
  · intro v hv
    have hGv := hG3 v
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hGv
    change Nat.card (K.neighborSet v) = Nat.card (G.neighborSet v)
    exact (hK3 v hv).trans hGv.symm

theorem subgraph_degrees_two_or_three [DecidableRel G.Adj] (hG3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v)) :
    ∀ v ∈ K.verts, Nat.card (K.neighborSet v) = 2 ∨ Nat.card (K.neighborSet v) = 3 := by
  classical
  intro v hv
  have hle : Nat.card (K.neighborSet v) ≤ Nat.card (G.neighborSet v) :=
    Set.ncard_le_ncard (K.neighborSet_subset v)
  have hGv := hG3 v
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hGv
  rw [hGv] at hle
  have hlo := hmin v hv
  omega

/-- The order and rank hypotheses ensure that a maintained core has an attachment vertex. -/
theorem subgraph_has_degree_two (hGc : G.Connected) [DecidableRel G.Adj]
    (hG3 : G.IsRegularOfDegree 3) (K : G.Subgraph) (hKc : K.coe.Connected)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v))
    (R : ℕ) (horder : 2 * (R - 1) < Fintype.card V) (hRank : cycleRank K.coe ≤ R) :
    ∃ v ∈ K.verts, Nat.card (K.neighborSet v) = 2 := by
  classical
  by_contra hz
  have hdeg := subgraph_degrees_two_or_three G hG3 K hmin
  have hK3 : ∀ v ∈ K.verts, Nat.card (K.neighborSet v) = 3 := fun v hv =>
    (hdeg v hv).resolve_left (fun he => hz ⟨v, hv, he⟩)
  have htop := connected_cubic_subgraph_eq_top G hGc hG3 K hKc hK3
  rw [htop, cycleRank_iso Subgraph.topIso, cubic_cycleRank G hGc hG3] at hRank
  obtain ⟨k, hk⟩ := cubic_even_order G hG3
  omega

theorem subgraph_cycleRank_le (hGc : G.Connected) (J : G.Subgraph) (hJc : J.coe.Connected) :
    cycleRank J.coe ≤ cycleRank G := by
  classical
  obtain ⟨root⟩ := hJc.nonempty
  have hpred (v : {v : V // v ∉ J.verts}) :
      ∃ w, G.Adj v w ∧ G.dist root w + 1 = G.dist root v := by
    apply exists_adj_distance_pred G hGc root v
    intro he
    exact v.property (he ▸ root.property)
  choose parent hadj hdist using hpred
  let f : {v : V // v ∉ J.verts} → {e : Sym2 V // e ∈ G.edgeSet ∧ e ∉ J.edgeSet} :=
    fun v => ⟨s(v.val, parent v), hadj v,
      fun he => v.property (Subgraph.mem_verts_of_mem_edge he (Sym2.mem_mk_left _ _))⟩
  have hf : Function.Injective f := by
    intro a b he
    have hpair : s(a.val, parent a) = s(b.val, parent b) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp hpair with ⟨hab, _⟩ | ⟨ha, hb⟩
    · exact Subtype.ext hab
    · have hda := hdist a
      have hdb := hdist b
      rw [ha, hb] at hda
      omega
  have hout : J.vertsᶜ.ncard ≤ (G.edgeSet \ J.edgeSet).ncard := by
    change Nat.card {v : V // v ∉ J.verts} ≤ Nat.card {e : Sym2 V // e ∈ G.edgeSet ∧ e ∉ J.edgeSet}
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf
  have hpart := Set.ncard_add_ncard_compl J.verts
  rw [Set.ncard_diff J.edgeSet_subset] at hout
  have hJ := cycleRank_add_card_vertices J.coe hJc
  rw [subgraph_edge_card] at hJ
  have hG := cycleRank_add_card_vertices G hGc
  have hE : Nat.card J.edgeSet ≤ Nat.card G.edgeSet := Set.ncard_le_ncard J.edgeSet_subset
  change Nat.card J.verts + J.vertsᶜ.ncard = Nat.card V at hpart
  change J.vertsᶜ.ncard ≤ Nat.card G.edgeSet - Nat.card J.edgeSet at hout
  omega

theorem subgraph_cycleRank_mono (J K : G.Subgraph) (hJK : J ≤ K)
    (hJc : J.coe.Connected) (hKc : K.coe.Connected) : cycleRank J.coe ≤ cycleRank K.coe := by
  classical
  let f := Subgraph.inclusion hJK
  have hf : Function.Injective f := Subgraph.inclusion.injective hJK
  let I := (⊤ : J.coe.Subgraph).map f
  let e : J.coe ≃g I.coe := injectiveImageIso f hf
  rw [cycleRank_iso e]
  exact subgraph_cycleRank_le K.coe hKc I (e.connected_iff.mp hJc)

/-- With the same vertices, a proper connected extension must increase the rank. -/
theorem subgraph_eq_of_rank_and_verts (A B : G.Subgraph) (hAB : A ≤ B)
    (hAc : A.coe.Connected) (hBc : B.coe.Connected)
    (hverts : A.verts = B.verts) (hrank : cycleRank A.coe = cycleRank B.coe) : A = B := by
  classical
  have hA := cycleRank_add_card_vertices A.coe hAc
  have hB := cycleRank_add_card_vertices B.coe hBc
  rw [subgraph_edge_card] at hA hB
  have hvcard : Nat.card A.verts = Nat.card B.verts := congrArg (fun s : Set V => Nat.card s) hverts
  have hcards : Nat.card B.edgeSet ≤ Nat.card A.edgeSet := by omega
  have heq : A.edgeSet = B.edgeSet := Set.eq_of_subset_of_ncard_le (Subgraph.edgeSet_mono hAB) hcards
  ext v w
  · exact Set.ext_iff.mp hverts v
  · change s(v, w) ∈ A.edgeSet ↔ s(v, w) ∈ B.edgeSet
    rw [heq]

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
/-- The native core order bound counts its actual degree-two vertices. -/
theorem subgraph_core_order_le [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v))
    (hz : ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2) (R : ℕ) (hr : cycleRank K.coe ≤ R) :
    Nat.card K.verts ≤ (2 * R - 1) * Nat.card {v : V // v ∈ K.verts ∧ Nat.card (K.neighborSet v) = 2} := by
  classical
  have hd (v : K.verts) : K.coe.degree v = 2 ∨ K.coe.degree v = 3 := by
    rw [subgraph_coe_degree_eq_neighbor_card G K v]
    exact subgraph_degrees_two_or_three G h3 K hmin v.val v.property
  have hz' : ∃ v : K.verts, K.coe.degree v = 2 := by
    obtain ⟨z, hzK, hdeg⟩ := hz
    exact ⟨⟨z, hzK⟩, (subgraph_coe_degree_eq_neighbor_card G K ⟨z, hzK⟩).trans hdeg⟩
  let Z := {v : K.verts // K.coe.degree v = 2}
  let W := {v : V // v ∈ K.verts ∧ Nat.card (K.neighborSet v) = 2}
  let e : Z ≃ W := {
    toFun := fun v => ⟨v.val.val, v.val.property, (subgraph_coe_degree_eq_neighbor_card G K v.val).symm.trans v.property⟩
    invFun := fun v => ⟨⟨v.val, v.property.1⟩,
      (subgraph_coe_degree_eq_neighbor_card G K ⟨v.val, v.property.1⟩).trans v.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hZ : Fintype.card Z = (univ.filter (fun v : K.verts => K.coe.degree v = 2)).card :=
    Fintype.card_of_subtype _ (by intro v; simp only [mem_filter, mem_univ, true_and])
  have hcard : (univ.filter (fun v : K.verts => K.coe.degree v = 2)).card = Nat.card W := by
    rw [← hZ, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  calc
    _ = Fintype.card K.verts := Nat.card_eq_fintype_card
    _ ≤ (2 * R - 1) * (univ.filter (fun v : K.verts => K.coe.degree v = 2)).card := core_order_le K.coe hKc hd hz' R hr
    _ = _ := by rw [hcard]

end ErdosGyarfas
