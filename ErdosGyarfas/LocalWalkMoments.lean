import ErdosGyarfas.CoreWalkMoments
import ErdosGyarfas.BallWalkBounds

/-! The local second moment follows from the core row budget and the separate tree contribution. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix
open scoped Classical

theorem core_cutoff_sq_gt_three (R : ℕ) (hR : 3 ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) : 3 < β ^ 2 := by
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  have hb : (127 / 64 : ℝ) ≤ β := by linarith
  nlinarith [sq_nonneg (β - 127 / 64)]

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]

theorem nonbacktrackingWalks_card_le_embedding (f : H →g G) (hf : Function.Injective f)
    (h : ℕ) (u v : W) : (nonbacktrackingWalks H h u v).card ≤
      (nonbacktrackingWalks G h (f u) (f v)).card := by
  classical
  rw [← card_image_of_injective (nonbacktrackingWalks H h u v) (Walk.map_injective_of_injective hf u v)]
  apply card_le_card
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  obtain ⟨hlen, hnp⟩ := (mem_nonbacktrackingWalks H h u v p).mp hp
  exact (mem_nonbacktrackingWalks G h (f u) (f v) _).mpr
    ⟨by simpa only [Walk.length_map] using hlen, (nonbacktracking_map_iff f hf p).mpr hnp⟩

theorem nonbacktrackingWalks_sum_card_le_embedding (f : H →g G) (hf : Function.Injective f)
    (h : ℕ) (u : W) : (∑ v : W, (nonbacktrackingWalks H h u v).card) ≤
      ∑ v : V, (nonbacktrackingWalks G h (f u) v).card := by
  classical
  calc
    _ ≤ ∑ v : W, (nonbacktrackingWalks G h (f u) (f v)).card :=
      sum_le_sum fun v _ => nonbacktrackingWalks_card_le_embedding G H f hf h u v
    _ = ∑ v ∈ univ.image f, (nonbacktrackingWalks G h (f u) v).card :=
      (sum_image (s := (univ : Finset W)) (f := fun v : V => (nonbacktrackingWalks G h (f u) v).card)
        (fun _ _ _ _ he => hf he)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem embedded_cubic_walk_total_le (h3 : G.IsRegularOfDegree 3)
    (f : H →g G) (hf : Function.Injective f) (h : ℕ) (hh : 0 < h) (u : W) :
    (∑ v : W, (nonbacktrackingWalks H h u v).card) ≤ 3 * 2 ^ (h - 1) := by
  have ht := cubic_sum_card_nonbacktrackingWalks G h3 (h - 1) (f u)
  rw [Nat.sub_add_cancel hh] at ht
  exact (nonbacktrackingWalks_sum_card_le_embedding G H f hf h u).trans_eq ht

omit [Fintype W] [DecidableEq V] [DecidableEq W] [DecidableRel H.Adj] in
theorem embedded_neighbor_card_le_three (h3 : G.IsRegularOfDegree 3)
    (f : H →g G) (hf : Function.Injective f) (v : W) : Nat.card (H.neighborSet v) ≤ 3 := by
  have hinj : Function.Injective (f.mapNeighborSet v) := fun a b he =>
    Subtype.ext (hf (congrArg Subtype.val he))
  calc
    _ ≤ Nat.card (G.neighborSet (f v)) := Nat.card_le_card_of_injective _ hinj
    _ = _ := by rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, h3.degree_eq]

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
theorem embedded_low_rank_walk_row_sq_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (f : H →g G) (hf : Function.Injective f) (hHc : H.Connected)
    (R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V) (hr : cycleRank H ≤ R)
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (hβsq : 2 ≤ β ^ 2) (h : ℕ) (hh : 0 < h) (u : W) :
    (∑ v : W, ((nonbacktrackingWalks H h u v).card : ℝ) ^ 2) ≤
      ((9 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 3 / 2) * β ^ (2 * h) := by
  have htotal : (∑ v : W, ((nonbacktrackingWalks H h u v).card : ℝ)) ≤ 3 * (2 : ℝ) ^ (h - 1) := by
    exact_mod_cast embedded_cubic_walk_total_le G H h3 f hf h hh u
  have h2pow : (2 : ℝ) ^ h = 2 ^ (h - 1) * 2 := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
  have hscale : (3 : ℝ) * 2 ^ (h - 1) ≤ (3 / 2 : ℝ) * β ^ (2 * h) := by
    calc
      _ = (3 / 2 : ℝ) * 2 ^ h := by rw [h2pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hβsq h) (by norm_num)
  rcases connected_embedded_tree_or_proper_core G H hc h3 f hf hHc R horder hr with ht |
      ⟨K, hKc, hd, hz, hKeq, hKr, hforest, hroots⟩
  · have he (v : W) : ((nonbacktrackingWalks H h u v).card : ℝ) ^ 2 = (nonbacktrackingWalks H h u v).card := by
      have hcard : (nonbacktrackingWalks H h u v).card ≤ 1 := by
        apply card_le_one.mpr
        intro p hp q hq
        exact congrArg Subtype.val (ht.IsAcyclic.path_unique
          ⟨p, nonbacktracking_isPath_of_isAcyclic ht.IsAcyclic p ((mem_nonbacktrackingWalks H h u v p).mp hp).2⟩
          ⟨q, nonbacktracking_isPath_of_isAcyclic ht.IsAcyclic q ((mem_nonbacktrackingWalks H h u v q).mp hq).2⟩)
      interval_cases hn : (nonbacktrackingWalks H h u v).card <;> norm_num
    rw [sum_congr rfl (fun v _ => he v)]
    apply (htotal.trans hscale).trans
    apply mul_le_mul_of_nonneg_right
    · nlinarith [sq_nonneg (16 * ((R - 1 : ℕ) : ℝ) ^ 2)]
    · exact pow_nonneg (((core_cutoff_gt_one R hR).trans_le hβ).le.trans' (by norm_num)) _
  · have htree : (∑ v : W, ((treeOnlyWalks H K h u v).card : ℝ)) ≤ 3 * (2 : ℝ) ^ (h - 1) := by
      apply le_trans _ htotal
      apply sum_le_sum
      intro v _
      exact_mod_cast (card_le_card (filter_subset (fun p => ∃ a : (coreRemainderForest H K).Walk u v,
        a.mapLe (coreRemainderForest_le H K) = p) (nonbacktrackingWalks H h u v)))
    have hcore := coreUsingWalks_row_sq_le H hHc K hKc hd hz hKeq
      (embedded_neighbor_card_le_three G H h3 f hf) R hR hKr β hβ hβ2 hβsq h u
    have he (v : W) : ((nonbacktrackingWalks H h u v).card : ℝ) ^ 2 =
        (treeOnlyWalks H K h u v).card + ((coreUsingWalks H K h u v).card : ℝ) ^ 2 := by
      exact_mod_cast nonbacktrackingWalks_card_sq_partition H K hforest hroots h u v
    simp_rw [he]
    rw [sum_add_distrib]
    calc
      _ ≤ (3 / 2 : ℝ) * β ^ (2 * h) +
          ((3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) ^ 2 * β ^ (2 * h) := add_le_add (htree.trans hscale) hcore
      _ = _ := by ring

variable {G H}

theorem cubic_local_walk_row_sq_le_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (u : V) : (∑ v : V, ((nonbacktrackingWalks G h u v).card : ℝ) ^ 2) ≤
      ((9 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 3 / 2) * β ^ (2 * h) := by
  classical
  let B := ballGraph G u h
  let uB : {w : V // G.dist u w ≤ h} := ⟨u, by simp [SimpleGraph.dist_self]⟩
  let inc : B →g G := ⟨Subtype.val, fun hadj => hadj⟩
  let S := univ.filter fun v => G.dist u v ≤ h
  have hzero (v : V) (hv : v ∉ S) : nonbacktrackingWalks G h u v = ∅ := by
    have hdist : ¬ G.dist u v ≤ h := by simpa only [S, mem_filter, mem_univ, true_and] using hv
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    exact hdist ((G.dist_le p).trans_eq ((mem_nonbacktrackingWalks G h u v p).mp hp).1)
  have hr := hball u
  calc
    _ = ∑ v ∈ S, ((nonbacktrackingWalks G h u v).card : ℝ) ^ 2 := by
      symm
      apply sum_subset (subset_univ _)
      intro v _ hv
      simp only [hzero v hv, card_empty, Nat.cast_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    _ = ∑ v : {w : V // G.dist u w ≤ h}, ((nonbacktrackingWalks G h u v.val).card : ℝ) ^ 2 := by
      apply sum_bij (fun v hv => ⟨v, (mem_filter.mp hv).2⟩)
      · intro v hv; exact mem_univ _
      · intro a ha b hb he; exact congrArg Subtype.val he
      · intro v _; exact ⟨v.val, mem_filter.mpr ⟨mem_univ _, v.property⟩, rfl⟩
      · intro v hv; rfl
    _ ≤ ∑ v : {w : V // G.dist u w ≤ h}, ((nonbacktrackingWalks B h uB v).card : ℝ) ^ 2 := by
      apply sum_le_sum
      intro v _
      apply pow_le_pow_left₀ (by positivity) _ 2
      exact_mod_cast nonbacktrackingWalks_card_le_ball G h u v.val v.property
    _ ≤ _ := embedded_low_rank_walk_row_sq_le G B hc h3 inc Subtype.val_injective
      (ball_connected G hc u h) R hR horder hr β hβ hβ2
      (by linarith [core_cutoff_sq_gt_three R hR β hβ]) h hh uB

theorem cubic_local_walk_row_sq_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (u : V) : (∑ v : V, ((nonbacktrackingWalks G h u v).card : ℝ) ^ 2) ≤
      ((9 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 3 / 2) * β ^ (2 * h) :=
  cubic_local_walk_row_sq_le_of_ball_rank hc h3 h R hh hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) β hβ hβ2 u

theorem cubic_local_polynomial_moment_le_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (u : V) : (walkPolynomial (G.adjMatrix ℝ) h ^ 2) u u ≤
      ((9 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 3 / 2) * β ^ (2 * h) := by
  rw [pow_two, Matrix.mul_apply]
  have he : (∑ v : V, walkPolynomial (G.adjMatrix ℝ) h u v * walkPolynomial (G.adjMatrix ℝ) h v u) =
      ∑ v : V, ((nonbacktrackingWalks G h u v).card : ℝ) ^ 2 := by
    apply sum_congr rfl
    intro v _
    have hsym : walkPolynomial (G.adjMatrix ℝ) h v u = walkPolynomial (G.adjMatrix ℝ) h u v :=
      congrArg (fun M : Matrix V V ℝ => M u v) (walkPolynomial_adjacency_transpose G h)
    rw [hsym, cubic_walkPolynomial_eq_card G h3, pow_two]
  rw [he]
  exact cubic_local_walk_row_sq_le_of_ball_rank hc h3 h R hh hR horder hball β hβ hβ2 u

theorem cubic_local_polynomial_moment_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (u : V) : (walkPolynomial (G.adjMatrix ℝ) h ^ 2) u u ≤
      ((9 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 3 / 2) * β ^ (2 * h) :=
  cubic_local_polynomial_moment_le_of_ball_rank hc h3 h R hh hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) β hβ hβ2 u

end ErdosGyarfas
