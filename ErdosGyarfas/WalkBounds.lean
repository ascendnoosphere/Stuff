import ErdosGyarfas.ShortWalks
import ErdosGyarfas.WalkMatrices
import ErdosGyarfas.Parameters

/-! Exact cubic walk totals and the girth-dependent return bound. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_sum_card_nonbacktrackingWalks (hc : G.IsRegularOfDegree 3) (n : ℕ) (u : V) :
    (∑ v : V, (nonbacktrackingWalks G (n + 1) u v).card) = 3 * 2 ^ n := by
  have hh : ((tailMatrix G * nonbacktrackingMatrix G ^ n * (headMatrix G).transpose) *ᵥ
      (fun _ => (1 : ℝ))) u = 3 * (2 : ℝ) ^ n := by
    rw [← Matrix.mulVec_mulVec, head_transpose_mulVec_const,
      ← Matrix.mulVec_mulVec, cubic_nonbacktracking_pow_mulVec_one G hc]
    rw [tail_mulVec_const]
    simp [hc.degree_eq]
  simp only [Matrix.mulVec, dotProduct, mul_one,
    matrix_pow_eq_card_nonbacktrackingWalks] at hh
  exact_mod_cast hh

/-- Splitting a walk can only enlarge the count when the join condition is discarded. -/
theorem card_nonbacktrackingWalks_add_le (a b : ℕ) (u v : V) :
    (nonbacktrackingWalks G (a + b) u v).card ≤
      ∑ w : V, (nonbacktrackingWalks G a u w).card * (nonbacktrackingWalks G b w v).card := by
  classical
  let s := univ.biUnion fun w : V =>
    ((nonbacktrackingWalks G a u w) ×ˢ (nonbacktrackingWalks G b w v)).image
      (fun pq => pq.1.append pq.2)
  have hsub : nonbacktrackingWalks G (a + b) u v ⊆ s := by
    intro p hp
    simp only [nonbacktrackingWalks, Finset.mem_filter,
      SimpleGraph.mem_finsetWalkLength_iff] at hp
    apply Finset.mem_biUnion.mpr
    refine ⟨p.getVert a, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    refine ⟨(p.take a, p.drop a), Finset.mem_product.mpr ⟨?_, ?_⟩, walk_take_append_drop p a⟩
    · simp only [nonbacktrackingWalks, Finset.mem_filter,
        SimpleGraph.mem_finsetWalkLength_iff]
      exact ⟨walk_length_take p a (by omega), hp.2.take a⟩
    · simp only [nonbacktrackingWalks, Finset.mem_filter,
        SimpleGraph.mem_finsetWalkLength_iff]
      exact ⟨by rw [walk_length_drop p a (by omega), hp.1]; omega, hp.2.drop a⟩
  calc
    _ ≤ s.card := Finset.card_le_card hsub
    _ ≤ ∑ w : V,
        (((nonbacktrackingWalks G a u w) ×ˢ (nonbacktrackingWalks G b w v)).image
          (fun pq => pq.1.append pq.2)).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w _
      exact Finset.card_image_le.trans_eq (Finset.card_product _ _)

/-- The return bound is valid whenever the prefix has positive length and `2h < girth`. -/
theorem cubic_card_return_le (hc : G.IsRegularOfDegree 3) (r h : ℕ) (v : V)
    (hprefix : h < r) (hshort : 2 * h < G.girth) :
    (nonbacktrackingWalks G r v v).card ≤ 3 * 2 ^ (r - h - 1) := by
  have hsplit : r = (r - h) + h := by omega
  have hpref : r - h = (r - h - 1) + 1 := by omega
  calc
    _ = (nonbacktrackingWalks G ((r - h) + h) v v).card := by rw [← hsplit]
    _ ≤ ∑ w : V, (nonbacktrackingWalks G (r - h) v w).card *
        (nonbacktrackingWalks G h w v).card := card_nonbacktrackingWalks_add_le G _ _ _ _
    _ ≤ ∑ w : V, (nonbacktrackingWalks G (r - h) v w).card := by
      apply Finset.sum_le_sum
      intro w _
      simpa using Nat.mul_le_mul_left (nonbacktrackingWalks G (r - h) v w).card
        (card_nonbacktrackingWalks_le_one h w v hshort)
    _ = _ := by
      rw [hpref, cubic_sum_card_nonbacktrackingWalks G hc]
      simp only [Nat.add_sub_cancel]

theorem cubic_card_return_real_le (hc : G.IsRegularOfDegree 3) (r h : ℕ) (v : V)
    (hprefix : h < r) (hshort : 2 * h < G.girth) :
    ((nonbacktrackingWalks G r v v).card : ℝ) ≤ (3 / 2 : ℝ) * 2 ^ (r - h) := by
  have hn := cubic_card_return_le G hc r h v hprefix hshort
  have hb : ((nonbacktrackingWalks G r v v).card : ℝ) ≤ 3 * (2 : ℝ) ^ (r - h - 1) := by
    exact_mod_cast hn
  have hp : (2 : ℝ) ^ (r - h) = 2 ^ (r - h - 1) * 2 := by
    conv_lhs => rw [show r - h = (r - h - 1) + 1 by omega, pow_succ]
  linarith

/-- Girth makes each short-walk count zero or one. -/
theorem cubic_short_walkPolynomial_entry (hc : G.IsRegularOfDegree 3) (h : ℕ)
    (hshort : 2 * h < G.girth) (u v : V) :
    walkPolynomial (G.adjMatrix ℝ) h u v = 0 ∨ walkPolynomial (G.adjMatrix ℝ) h u v = 1 := by
  rw [cubic_walkPolynomial_eq_card G hc]
  have hc1 := card_nonbacktrackingWalks_le_one h u v hshort
  have he : (nonbacktrackingWalks G h u v).card = 0 ∨
      (nonbacktrackingWalks G h u v).card = 1 := by omega
  rcases he with he | he <;> simp [he]

/-- The local moment used by the spectral correlation estimate. -/
theorem cubic_girth_moment (hc : G.IsRegularOfDegree 3) (h : ℕ) (v : V)
    (hpos : 0 < h) (hshort : 2 * h < G.girth) :
    (walkPolynomial (G.adjMatrix ℝ) h ^ 2) v v = 3 * (2 : ℝ) ^ (h - 1) := by
  have hsum : (∑ w : V, ((nonbacktrackingWalks G h v w).card : ℝ)) =
      3 * (2 : ℝ) ^ (h - 1) := by
    have hn := cubic_sum_card_nonbacktrackingWalks G hc (h - 1) v
    rw [show h - 1 + 1 = h by omega] at hn
    exact_mod_cast hn
  rw [pow_two, Matrix.mul_apply]
  calc
    _ = ∑ w : V, ((nonbacktrackingWalks G h v w).card : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro w _
      have hs : walkPolynomial (G.adjMatrix ℝ) h w v = walkPolynomial (G.adjMatrix ℝ) h v w :=
        congrArg (fun M : Matrix V V ℝ => M v w) (walkPolynomial_adjacency_transpose G h)
      rw [hs, cubic_walkPolynomial_eq_card G hc]
      ring
    _ = ∑ w : V, ((nonbacktrackingWalks G h v w).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro w _
      have hcard := card_nonbacktrackingWalks_le_one h v w hshort
      have he : (nonbacktrackingWalks G h v w).card = 0 ∨
          (nonbacktrackingWalks G h v w).card = 1 := by omega
      rcases he with he | he <;> simp [he]
    _ = _ := hsum

theorem cubic_not_acyclic [Nonempty V] (hc : G.IsRegularOfDegree 3) : ¬ G.IsAcyclic := by
  classical
  intro ha
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hzero : ∑ w : V, (nonbacktrackingWalks G (Fintype.card V) v w).card = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    simp only [nonbacktrackingWalks, Finset.mem_filter,
      SimpleGraph.mem_finsetWalkLength_iff] at hp
    rcases nonbacktracking_path_or_cycle p hp.2 with hpath | ⟨_, ⟨u, c, hc', _⟩, _⟩
    · have := hpath.length_lt
      omega
    · exact ha c hc'
  have htotal := cubic_sum_card_nonbacktrackingWalks G hc (Fintype.card V - 1) v
  rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega, hzero] at htotal
  have hpos : 0 < 3 * 2 ^ (Fintype.card V - 1) := by positivity
  omega

theorem cubic_girth_ge_three [Nonempty V] (hc : G.IsRegularOfDegree 3) : 3 ≤ G.girth :=
  SimpleGraph.three_le_girth (cubic_not_acyclic G hc)

/-- The return estimate with the half-girth parameter used in the cycle criteria. -/
theorem cubic_halfGirth_return_bound (hc : G.IsRegularOfDegree 3) (r : ℕ) (v : V)
    (hr : G.girth ≤ r) :
    ((nonbacktrackingWalks G r v v).card : ℝ) ≤
      (3 / 2 : ℝ) * 2 ^ (r - halfGirth G.girth) := by
  letI : Nonempty V := ⟨v⟩
  have hb := halfGirth_bounds (cubic_girth_ge_three G hc)
  exact cubic_card_return_real_le G hc r _ v (by omega) hb.2.2

theorem cubic_halfGirth_moment (hc : G.IsRegularOfDegree 3) (v : V) :
    (walkPolynomial (G.adjMatrix ℝ) (halfGirth G.girth) ^ 2) v v =
      3 * (2 : ℝ) ^ (halfGirth G.girth - 1) := by
  letI : Nonempty V := ⟨v⟩
  have hb := halfGirth_bounds (cubic_girth_ge_three G hc)
  exact cubic_girth_moment G hc _ v hb.1 hb.2.2

end ErdosGyarfas
