import ErdosGyarfas.CoreWalkPartition
import ErdosGyarfas.CoreSeries

/-! Proper cores and entry bounds inside connected low-rank subgraphs of a cubic graph. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
omit [Fintype W] in
theorem embedded_proper_core_degrees (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (f : H →g G) (hf : Function.Injective f) (hHc : H.Connected)
    (hmin : ∀ v, 2 ≤ Nat.card (H.neighborSet v))
    (R : ℕ) (horder : 2 * (R - 1) < Fintype.card V) (hr : cycleRank H ≤ R) :
    (∀ v, Nat.card (H.neighborSet v) = 2 ∨ Nat.card (H.neighborSet v) = 3) ∧
      ∃ z, Nat.card (H.neighborSet z) = 2 := by
  classical
  let I := (⊤ : H.Subgraph).map f
  let e : H ≃g I.coe := injectiveImageIso f hf
  have hi (v : W) : Nat.card (I.neighborSet (e v).val) = Nat.card (H.neighborSet v) := by
    calc
      _ = Nat.card (I.coe.neighborSet (e v)) := (Nat.card_congr (Subgraph.coeNeighborSetEquiv (e v))).symm
      _ = _ := (Nat.card_congr (e.mapNeighborSet v)).symm
  have hIc : I.coe.Connected := e.connected_iff.mp hHc
  have hImin (v : V) (hv : v ∈ I.verts) : 2 ≤ Nat.card (I.neighborSet v) := by
    have he := hi (e.symm ⟨v, hv⟩)
    simp only [e.apply_symm_apply] at he
    exact (hmin _).trans_eq he.symm
  have hIr : cycleRank I.coe ≤ R := (cycleRank_iso e).symm.trans_le hr
  have hd := subgraph_degrees_two_or_three G h3 I hImin
  obtain ⟨z, hz, hzd⟩ := subgraph_has_degree_two G hc h3 I hIc hImin R horder hIr
  refine ⟨fun v => ?_, e.symm ⟨z, hz⟩, ?_⟩
  · rw [← hi v]
    exact hd _ (e v).property
  · have he := hi (e.symm ⟨z, hz⟩)
    simp only [e.apply_symm_apply] at he
    exact he.symm.trans hzd

theorem connected_embedded_tree_or_proper_core (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (f : H →g G) (hf : Function.Injective f) (hHc : H.Connected)
    (R : ℕ) (horder : 2 * (R - 1) < Fintype.card V) (hr : cycleRank H ≤ R) :
    H.IsTree ∨ ∃ K : H.Subgraph, K.coe.Connected ∧
      (∀ v ∈ K.verts, Nat.card (K.neighborSet v) = 2 ∨ Nat.card (K.neighborSet v) = 3) ∧
      (∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2) ∧
      cycleRank K.coe = cycleRank H ∧ cycleRank K.coe ≤ R ∧
      (coreRemainderForest H K).IsAcyclic ∧
      ∀ v : W, ∃! root : W, root ∈ K.verts ∧ (coreRemainderForest H K).Reachable root v := by
  rcases connected_tree_or_core H hHc with ht | ⟨K, hKc, hmin, hKr, hforest, hroots⟩
  · exact Or.inl ht
  · let g : K.coe →g G := f.comp K.hom
    have hg : Function.Injective g := hf.comp Subtype.val_injective
    have hmin' (v : K.verts) : 2 ≤ Nat.card (K.coe.neighborSet v) := by
      rw [Nat.card_congr (Subgraph.coeNeighborSetEquiv v)]
      exact hmin v v.property
    have hKR : cycleRank K.coe ≤ R := hKr.trans_le hr
    obtain ⟨hd, z, hz⟩ := embedded_proper_core_degrees G K.coe hc h3 g hg hKc hmin' R horder hKR
    have he (v : K.verts) : Nat.card (K.coe.neighborSet v) = Nat.card (K.neighborSet v.val) :=
      Nat.card_congr (Subgraph.coeNeighborSetEquiv v)
    refine Or.inr ⟨K, hKc, ?_, ⟨z.val, z.property, ?_⟩, hKr, hKR, hforest, hroots⟩
    · intro v hv
      simpa only [he] using hd ⟨v, hv⟩
    · exact (he z).symm.trans hz

variable [DecidableEq W] [DecidableRel H.Adj]

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
theorem embedded_low_rank_walk_entry_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (f : H →g G) (hf : Function.Injective f) (hHc : H.Connected)
    (R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V) (hr : cycleRank H ≤ R)
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (h : ℕ) (u v : W) : ((nonbacktrackingWalks H h u v).card : ℝ) ≤
      (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ h := by
  classical
  have hβ1 : 1 ≤ β := ((core_cutoff_gt_one R hR).trans_le hβ).le
  have hr2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hconst : 1 ≤ (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ h := by
    have hpow : (1 : ℝ) ≤ β ^ h := by simpa only [pow_zero] using pow_le_pow_right₀ hβ1 (Nat.zero_le h)
    nlinarith
  rcases connected_embedded_tree_or_proper_core G H hc h3 f hf hHc R horder hr with ht |
      ⟨K, hKc, hd, hz, _, hKr, hforest, hroots⟩
  · have hcard : (nonbacktrackingWalks H h u v).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      have hpp := nonbacktracking_isPath_of_isAcyclic ht.IsAcyclic p ((mem_nonbacktrackingWalks H h u v p).mp hp).2
      have hqp := nonbacktracking_isPath_of_isAcyclic ht.IsAcyclic q ((mem_nonbacktrackingWalks H h u v q).mp hq).2
      exact congrArg Subtype.val (ht.IsAcyclic.path_unique ⟨p, hpp⟩ ⟨q, hqp⟩)
    exact (by exact_mod_cast hcard : ((nonbacktrackingWalks H h u v).card : ℝ) ≤ 1).trans hconst
  · rw [nonbacktrackingWalks_eq_tree_union_core H K hforest hroots h u v]
    by_cases htree : (treeOnlyWalks H K h u v).Nonempty
    · rw [coreUsingWalks_eq_empty_of_treeOnlyWalks_nonempty H K hforest hroots h u v htree, union_empty]
      exact (by exact_mod_cast treeOnlyWalks_card_le_one H K hforest h u v :
        ((treeOnlyWalks H K h u v).card : ℝ) ≤ 1).trans hconst
    · rw [not_nonempty_iff_eq_empty.mp htree, empty_union]
      obtain ⟨x, ⟨hx, hxu⟩, _⟩ := hroots u
      obtain ⟨y, ⟨hy, hyv⟩, _⟩ := hroots v
      obtain ⟨a, ha⟩ := hxu.symm.exists_isPath
      obtain ⟨b, hb⟩ := hyv.exists_isPath
      let xK : K.verts := ⟨x, hx⟩
      let yK : K.verts := ⟨y, hy⟩
      have hcount := coreUsingWalks_card_le H K hforest hroots h (x := xK) (y := yK) ⟨a, ha⟩ ⟨b, hb⟩
      have hd' (z : K.verts) : K.coe.degree z = 2 ∨ K.coe.degree z = 3 := by
        rw [subgraph_coe_degree_eq_neighbor_card H K z]
        exact hd z z.property
      have hz' : ∃ z : K.verts, K.coe.degree z = 2 := by
        obtain ⟨z, hzK, hzd⟩ := hz
        exact ⟨⟨z, hzK⟩, (subgraph_coe_degree_eq_neighbor_card H K ⟨z, hzK⟩).trans hzd⟩
      calc
        _ ≤ ((nonbacktrackingWalks K.coe (h - a.length - b.length) xK yK).card : ℝ) := by exact_mod_cast hcount
        _ ≤ (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ (h - a.length - b.length) :=
          core_walk_card_le K.coe hKc hd' hz' R hR hKr β hβ hβ2 _ xK yK
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 (by omega)) (by positivity)

end ErdosGyarfas
