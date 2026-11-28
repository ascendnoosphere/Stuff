import ErdosGyarfas.LocalCore
import ErdosGyarfas.WalkBounds

/-! Local rank bounds control native walk entries and long returns in the ambient cubic graph. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem exists_walk_lift_to_ball {u v : V} (p : G.Walk u v) (h : ℕ) (hlen : p.length ≤ h) :
    ∃ q : (ballGraph G u h).Walk ⟨u, by simp [SimpleGraph.dist_self]⟩ ⟨v, (G.dist_le p).trans hlen⟩,
      q.map (⟨Subtype.val, fun hadj => hadj⟩ : ballGraph G u h →g G) = p := by
  classical
  let B : G.Subgraph := (⊤ : G.Subgraph).induce {w | G.dist u w ≤ h}
  have hv (w : V) (hw : w ∈ p.toSubgraph.verts) : G.dist u w ≤ h := by
    have hws := p.mem_verts_toSubgraph.mp hw
    exact (G.dist_le (p.takeUntil w hws)).trans ((p.length_takeUntil_le hws).trans hlen)
  have hpB : p.toSubgraph ≤ B := ⟨hv, fun x y hxy =>
    ⟨hv x (p.toSubgraph.edge_vert hxy), hv y (p.toSubgraph.edge_vert hxy.symm), p.toSubgraph.adj_sub hxy⟩⟩
  obtain ⟨q, hq⟩ := exists_walk_lift_to_subgraph G B p hpB
  let e : B.coe ≃g ballGraph G u h := {
    toEquiv := Equiv.refl _
    map_rel_iff' := by intro x y; exact ⟨fun hxy => ⟨x.property, y.property, hxy⟩, fun hxy => hxy.2.2⟩ }
  refine ⟨q.map e.toHom, ?_⟩
  simpa only [Walk.map_map] using hq

theorem nonbacktrackingWalks_card_le_ball (h : ℕ) (u v : V) (hv : G.dist u v ≤ h) :
    (nonbacktrackingWalks G h u v).card ≤
      (nonbacktrackingWalks (ballGraph G u h) h ⟨u, by simp [SimpleGraph.dist_self]⟩ ⟨v, hv⟩).card := by
  classical
  let inc : ballGraph G u h →g G := ⟨Subtype.val, fun hadj => hadj⟩
  apply (card_le_card (t := (nonbacktrackingWalks (ballGraph G u h) h ⟨u, by simp [SimpleGraph.dist_self]⟩ ⟨v, hv⟩).image
    (fun q => q.map inc)) ?_).trans card_image_le
  intro p hp
  obtain ⟨hlen, hnp⟩ := (mem_nonbacktrackingWalks G h u v p).mp hp
  obtain ⟨q, hq⟩ := exists_walk_lift_to_ball G p h hlen.le
  refine mem_image.mpr ⟨q, (mem_nonbacktrackingWalks (ballGraph G u h) h _ _ q).mpr ⟨?_, ?_⟩, hq⟩
  · simpa only [Walk.length_map] using (congrArg Walk.length hq).trans hlen
  · have hnq := Eq.mpr (congrArg (fun r : G.Walk u v => Nonbacktracking r) hq) hnp
    exact (nonbacktracking_map_iff _ Subtype.val_injective q).mp hnq

theorem cubic_local_walk_entry_le_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (u v : V) : ((nonbacktrackingWalks G h u v).card : ℝ) ≤
      (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ h := by
  classical
  have hβp : 0 ≤ β := (by norm_num : (0 : ℝ) ≤ 1).trans ((core_cutoff_gt_one R hR).trans_le hβ).le
  by_cases hv : G.dist u v ≤ h
  · let inc : ballGraph G u h →g G := ⟨Subtype.val, fun hadj => hadj⟩
    let uB : {w : V // G.dist u w ≤ h} := ⟨u, by simp [SimpleGraph.dist_self]⟩
    have hr := hball u
    exact (by exact_mod_cast nonbacktrackingWalks_card_le_ball G h u v hv :
      ((nonbacktrackingWalks G h u v).card : ℝ) ≤
        ((nonbacktrackingWalks (ballGraph G u h) h uB ⟨v, hv⟩).card : ℝ)).trans
      (embedded_low_rank_walk_entry_le G (ballGraph G u h) hc h3 inc Subtype.val_injective
        (ball_connected G hc u h) R hR horder hr β hβ hβ2 h _ _)
  · have he : nonbacktrackingWalks G h u v = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro p hp
      exact hv ((G.dist_le p).trans_eq ((mem_nonbacktrackingWalks G h u v p).mp hp).1)
    rw [he, card_empty, Nat.cast_zero]
    positivity

theorem cubic_local_walk_entry_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (u v : V) : ((nonbacktrackingWalks G h u v).card : ℝ) ≤
      (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ h :=
  cubic_local_walk_entry_le_of_ball_rank G hc h3 h R hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) β hβ hβ2 u v

theorem cubic_local_polynomial_entry_le_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (u v : V) : walkPolynomial (G.adjMatrix ℝ) h u v ≤
      (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ h := by
  rw [cubic_walkPolynomial_eq_card G h3]
  exact cubic_local_walk_entry_le_of_ball_rank G hc h3 h R hR horder hball β hβ hβ2 u v

theorem cubic_local_polynomial_entry_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (u v : V) : walkPolynomial (G.adjMatrix ℝ) h u v ≤
      (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ h :=
  cubic_local_polynomial_entry_le_of_ball_rank G hc h3 h R hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) β hβ hβ2 u v

theorem cubic_local_return_le_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (j : ℕ) (hj : h + 1 ≤ j) (v : V) :
    ((nonbacktrackingWalks G j v v).card : ℝ) ≤
      (9 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * 2 ^ j * (β / 2) ^ h := by
  have hβp : 0 ≤ β := (by norm_num : (0 : ℝ) ≤ 1).trans ((core_cutoff_gt_one R hR).trans_le hβ).le
  have hsplit : j = (j - h) + h := by omega
  have hpre : j - h = (j - h - 1) + 1 := by omega
  have hcount : ((nonbacktrackingWalks G j v v).card : ℝ) ≤
      ∑ w : V, ((nonbacktrackingWalks G (j - h) v w).card : ℝ) *
        ((nonbacktrackingWalks G h w v).card : ℝ) := by
    have hn := card_nonbacktrackingWalks_add_le G (j - h) h v v
    conv_lhs at hn => rw [← hsplit]
    exact_mod_cast hn
  have hsum : (∑ w : V, ((nonbacktrackingWalks G (j - h) v w).card : ℝ)) =
      3 * (2 : ℝ) ^ (j - h - 1) := by
    have he := cubic_sum_card_nonbacktrackingWalks G h3 (j - h - 1) v
    rw [← hpre] at he
    exact_mod_cast he
  have hpow : (2 : ℝ) ^ j * (β / 2) ^ h = 2 ^ (j - h) * β ^ h := by
    calc
      _ = (2 ^ (j - h) * 2 ^ h) * (β ^ h / 2 ^ h) := by rw [← pow_add, ← div_pow, ← hsplit]
      _ = _ := by field_simp; ring
  have h2pow : (2 : ℝ) ^ (j - h) = 2 ^ (j - h - 1) * 2 := by
    conv_lhs => rw [hpre, pow_succ]
  calc
    _ ≤ ∑ w : V, ((nonbacktrackingWalks G (j - h) v w).card : ℝ) *
        ((nonbacktrackingWalks G h w v).card : ℝ) := hcount
    _ ≤ ∑ w : V, ((nonbacktrackingWalks G (j - h) v w).card : ℝ) *
        ((3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ h) := by
      apply sum_le_sum
      intro w _
      exact mul_le_mul_of_nonneg_left
        (cubic_local_walk_entry_le_of_ball_rank G hc h3 h R hR horder hball β hβ hβ2 w v) (by positivity)
    _ = (3 * (2 : ℝ) ^ (j - h - 1)) *
        ((3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ h) := by rw [← sum_mul, hsum]
    _ = (9 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * (2 ^ (j - h) * β ^ h) := by rw [h2pow]; ring
    _ = _ := by rw [← hpow]; ring

theorem cubic_local_return_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (β : ℝ) (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (j : ℕ) (hj : h + 1 ≤ j) (v : V) :
    ((nonbacktrackingWalks G j v v).card : ℝ) ≤
      (9 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * 2 ^ j * (β / 2) ^ h :=
  cubic_local_return_le_of_ball_rank G hc h3 h R hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) β hβ hβ2 j hj v

end ErdosGyarfas
