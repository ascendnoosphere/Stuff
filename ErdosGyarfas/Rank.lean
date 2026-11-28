import ErdosGyarfas.Statements
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Cycle rank and the degree counts used by the sparse-rank witnesses. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem connected_component_card (hc : G.Connected) : Nat.card G.ConnectedComponent = 1 := by
  classical
  letI : Nonempty V := hc.nonempty
  letI : Inhabited V := Classical.inhabited_of_nonempty ‹Nonempty V›
  letI : Subsingleton G.ConnectedComponent := hc.preconnected.subsingleton_connectedComponent
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI : Unique G.ConnectedComponent := { default := default, uniq := fun _ => Subsingleton.elim _ _ }
  simp [Nat.card_eq_fintype_card]

omit [DecidableRel G.Adj] in
theorem cycleRank_connected (hc : G.Connected) :
    cycleRank G = Nat.card G.edgeSet + 1 - Nat.card V := by
  unfold cycleRank
  rw [connected_component_card G hc]

omit [DecidableRel G.Adj] in
theorem cycleRank_add_card_vertices (hc : G.Connected) :
    cycleRank G + Nat.card V = Nat.card G.edgeSet + 1 := by
  rw [cycleRank_connected G hc, Nat.sub_add_cancel hc.card_vert_le_card_edgeSet_add_one]

theorem cycleRank_tree (ht : G.IsTree) : cycleRank G = 0 := by
  rw [cycleRank_connected G ht.isConnected]
  have he := ht.card_edgeFinset
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  omega

theorem cubic_cycleRank (hc : G.Connected) (hreg : G.IsRegularOfDegree 3) :
    cycleRank G = Fintype.card V / 2 + 1 := by
  have hr := cycleRank_add_card_vertices G hc
  have hd := G.sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, sum_const, card_univ, smul_eq_mul] at hd
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hr
  omega

theorem degree_sum_two_or_three (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    (∑ v : V, G.degree v) = 2 * Fintype.card V + (univ.filter fun v => G.degree v = 3).card := by
  classical
  calc
    _ = ∑ v : V, (2 + if G.degree v = 3 then (1 : ℕ) else 0) := by
      apply sum_congr rfl
      intro v _
      rcases hd v with hv | hv <;> simp [hv]
    _ = _ := by simp [sum_add_distrib, Nat.mul_comm]

theorem degree_three_card (hc : G.Connected) (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    (univ.filter fun v => G.degree v = 3).card = 2 * (cycleRank G - 1) := by
  classical
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [degree_sum_two_or_three G hd] at hs
  have hr := cycleRank_add_card_vertices G hc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hr
  omega

theorem cycleRank_pos_of_degrees_two_or_three (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) : 1 ≤ cycleRank G := by
  classical
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [degree_sum_two_or_three G hd] at hs
  have hr := cycleRank_add_card_vertices G hc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hr
  omega

theorem degree_partition (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    (univ.filter fun v => G.degree v = 2).card + (univ.filter fun v => G.degree v = 3).card =
      Fintype.card V := by
  classical
  rw [← card_union_of_disjoint (by
    apply disjoint_left.mpr
    intro v hv2 hv3
    have h2 := (mem_filter.mp hv2).2
    have h3 := (mem_filter.mp hv3).2
    omega)]
  congr 1
  ext v
  simp only [mem_union, mem_filter, mem_univ, true_and]
  exact iff_true_intro (hd v)

theorem core_order_le (hc : G.Connected) (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hz : ∃ v, G.degree v = 2) (R : ℕ) (hr : cycleRank G ≤ R) :
    Fintype.card V ≤ (2 * R - 1) * (univ.filter fun v => G.degree v = 2).card := by
  classical
  have hpart := degree_partition G hd
  have hthree := degree_three_card G hc hd
  have hR : 1 ≤ R := (cycleRank_pos_of_degrees_two_or_three G hc hd).trans hr
  have hzpos : 1 ≤ (univ.filter fun v => G.degree v = 2).card := by
    obtain ⟨v, hv⟩ := hz
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hthreeR : (univ.filter fun v => G.degree v = 3).card ≤ 2 * (R - 1) := by omega
  have hmul := Nat.mul_le_mul_left (2 * (R - 1)) hzpos
  have he : 2 * R - 1 = 2 * (R - 1) + 1 := by omega
  rw [he]
  nlinarith

variable [DecidableEq V]

theorem cycleRank_eq_nonTree_edges (hc : G.Connected) (T : SimpleGraph V) [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) : cycleRank G = (G.edgeFinset \ T.edgeFinset).card := by
  have hr := cycleRank_add_card_vertices G hc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hr
  have ht := hT.card_edgeFinset
  have hsub := edgeFinset_mono hTG
  have hd := card_sdiff hsub
  omega

/-- Keep a spanning tree and exactly the required number of other edges. -/
theorem exists_connected_le_cycleRank (hc : G.Connected) (k : ℕ) (hk : k ≤ cycleRank G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Connected ∧ cycleRank H = k ∧
      Nat.card H.edgeSet ≤ Nat.card G.edgeSet := by
  classical
  obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
  let F := G.edgeFinset \ T.edgeFinset
  have hF : cycleRank G = F.card := cycleRank_eq_nonTree_edges G hc T hTG hT
  obtain ⟨s, hs, hscard⟩ := exists_subset_card_eq (show k ≤ F.card by omega)
  let D := F \ s
  let H := G.deleteEdges (D : Set (Sym2 V))
  have hTH : T ≤ H := by
    intro v w hvw
    apply deleteEdges_adj.mpr
    refine ⟨hTG hvw, ?_⟩
    intro hmem
    have hmemF := (mem_sdiff.mp (show s(v, w) ∈ D from hmem)).1
    have hnotT := (mem_sdiff.mp hmemF).2
    exact hnotT (by simpa using hvw)
  have hHc : H.Connected := SimpleGraph.Connected.mono hTH hT.isConnected
  have hDsub : D ⊆ G.edgeFinset := sdiff_subset.trans sdiff_subset
  have hDcard : D.card = F.card - k := by rw [card_sdiff hs, hscard]
  have hcardH : H.edgeFinset.card = G.edgeFinset.card - D.card := by
    rw [edgeFinset_deleteEdges, card_sdiff hDsub]
  have hrH := cycleRank_add_card_vertices H hHc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hrH
  have ht := hT.card_edgeFinset
  have hcardD := card_le_card hDsub
  have hcardT := card_le_card (edgeFinset_mono hTG)
  have hnonTree := card_sdiff (edgeFinset_mono hTG)
  have hFD : F.card + T.edgeFinset.card = G.edgeFinset.card :=
    card_sdiff_add_card_eq_card (edgeFinset_mono hTG)
  have hDS : D.card + k = F.card := by
    simpa only [hscard] using card_sdiff_add_card_eq_card hs
  have hHD : H.edgeFinset.card + D.card = G.edgeFinset.card := by
    rw [hcardH, Nat.sub_add_cancel hcardD]
  have hHr : cycleRank H = k := by omega
  refine ⟨H, G.deleteEdges_le _, hHc, hHr, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hcardH]
  exact Nat.sub_le _ _

end ErdosGyarfas
