import ErdosGyarfas.CoreEnergy

/-! Positive core resolvents and finite nonbacktracking walk bounds. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem coreMatrix_mulVec_apply (β : ℝ) (x : V → ℝ) (v : V) :
    (coreMatrix G β *ᵥ x) v =
      (β + ((G.degree v : ℝ) - 1) / β) * x v - ∑ w ∈ G.neighborFinset v, x w := by
  rw [coreMatrix, sub_mulVec, Pi.sub_apply, mulVec_diagonal,
    SimpleGraph.adjMatrix_mulVec_apply]

/-- The negative part of a solution contradicts positive definiteness. -/
theorem coreMatrix_solution_nonneg {β : ℝ} (hQ : (coreMatrix G β).PosDef)
    (x y : V → ℝ) (hx : ∀ v, 0 ≤ x v) (hsol : coreMatrix G β *ᵥ y = x) :
    ∀ v, 0 ≤ y v := by
  intro v
  by_contra hv
  have hvneg : y v < 0 := lt_of_not_ge hv
  let z : V → ℝ := fun w => max (-y w) 0
  let p : V → ℝ := fun w => max (y w) 0
  have hz (w : V) : 0 ≤ z w := le_max_right _ _
  have hp (w : V) : 0 ≤ p w := le_max_right _ _
  have hy : y = p - z := by
    ext w
    dsimp [p, z]
    by_cases h : 0 ≤ y w
    · rw [max_eq_left h, max_eq_right (by linarith : -y w ≤ 0)]
      simp
    · rw [max_eq_right (le_of_lt (lt_of_not_ge h)), max_eq_left (by linarith : 0 ≤ -y w)]
      simp
  have hz0 : z ≠ 0 := by
    intro he
    have hev := congrFun he v
    have hzv : z v = -y v := max_eq_left (by linarith)
    rw [hzv] at hev
    change -y v = 0 at hev
    linarith
  have hzz : 0 < z ⬝ᵥ (coreMatrix G β *ᵥ z) := by
    simpa only [star_trivial] using hQ.2 z hz0
  have hdiag : z ⬝ᵥ (diagonal (fun w => β + ((G.degree w : ℝ) - 1) / β) *ᵥ p) = 0 := by
    simp only [dotProduct, mulVec_diagonal]
    apply sum_eq_zero
    intro w _
    by_cases h : 0 ≤ y w
    · have he : z w = 0 := max_eq_right (by linarith)
      simp [he]
    · have he : p w = 0 := max_eq_right (le_of_lt (lt_of_not_ge h))
      simp [he]
  have hzp : z ⬝ᵥ (coreMatrix G β *ᵥ p) ≤ 0 := by
    rw [coreMatrix, sub_mulVec, dotProduct_sub, hdiag]
    have ha : 0 ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ p) := by
      rw [SimpleGraph.dotProduct_mulVec_adjMatrix]
      apply sum_nonneg
      intro a _
      apply sum_nonneg
      intro b _
      split_ifs
      · exact mul_nonneg (hz a) (hp b)
      · exact le_rfl
    linarith
  have hzx : 0 ≤ z ⬝ᵥ x := sum_nonneg fun w _ => mul_nonneg (hz w) (hx w)
  rw [← hsol, hy, mulVec_sub, dotProduct_sub] at hzx
  linarith only [hzx, hzp, hzz]

theorem coreMatrix_inv_mulVec_nonneg (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    ∀ v, 0 ≤ ((coreMatrix G β)⁻¹ *ᵥ x) v := by
  have hQ := coreMatrix_posDef G hc hd hz R hR hr β hβ
  apply coreMatrix_solution_nonneg G hQ x _ hx
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hQ.det_pos)),
    one_mulVec]

theorem coreMatrix_inv_ones_pos (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) :
    ∀ v, 0 < ((coreMatrix G β)⁻¹ *ᵥ fun _ => (1 : ℝ)) v := by
  let y := (coreMatrix G β)⁻¹ *ᵥ fun _ => (1 : ℝ)
  have hnonneg : ∀ v, 0 ≤ y v := coreMatrix_inv_mulVec_nonneg G hc hd hz R hR hr β hβ _ (by simp)
  have hsol : coreMatrix G β *ᵥ y = fun _ => 1 := by
    dsimp [y]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (ne_of_gt (coreMatrix_det_pos G hc hd hz R hR hr β hβ))), one_mulVec]
  intro v
  by_contra hv
  have hyv : y v = 0 := le_antisymm (le_of_not_gt hv) (hnonneg v)
  have he := congrFun hsol v
  rw [coreMatrix_mulVec_apply, hyv, mul_zero] at he
  have hs : 0 ≤ ∑ w ∈ G.neighborFinset v, y w := sum_nonneg fun w _ => hnonneg w
  linarith

theorem core_solution_edge_ratio {β : ℝ} (hβ : 1 < β) (y : V → ℝ) (hy : ∀ v, 0 < y v)
    (hsol : coreMatrix G β *ᵥ y = fun _ => 1) :
    ∀ d : G.Dart, y d.fst < β * y d.snd := by
  classical
  intro d
  by_contra hbad
  let S := univ.filter fun e : G.Dart => β * y e.snd ≤ y e.fst
  have hdS : d ∈ S := mem_filter.mpr ⟨mem_univ _, le_of_not_gt hbad⟩
  obtain ⟨e, heS, hmin⟩ := S.exists_min_image (fun e => y e.snd) ⟨d, hdS⟩
  have heBad := (mem_filter.mp heS).2
  have hβp : 0 < β := by linarith
  have hedge (w : V) (hw : G.Adj e.snd w) : y e.snd ≤ β * y w := by
    by_contra h
    let f : G.Dart := ⟨(e.snd, w), hw⟩
    have hf : f ∈ S := mem_filter.mpr ⟨mem_univ _, le_of_lt (lt_of_not_ge h)⟩
    have hm : y e.snd ≤ y w := hmin f hf
    have hmul := mul_lt_mul_of_pos_right hβ (hy w)
    linarith
  let N := G.neighborFinset e.snd
  have hu : e.fst ∈ N := by simpa [N] using e.adj.symm
  have hdeg : 1 ≤ G.degree e.snd := by
    have he := card_pos.mpr ⟨e.fst, hu⟩
    simpa [N] using he
  have hcard : (N.erase e.fst).card = G.degree e.snd - 1 := by
    rw [card_erase_of_mem hu]
    simp [N]
  have hs : ((G.degree e.snd : ℝ) - 1) * y e.snd ≤ β * ∑ w ∈ N.erase e.fst, y w := by
    have hh := sum_le_sum (s := N.erase e.fst) (fun w hw =>
      hedge w (by simpa [N] using (mem_erase.mp hw).2))
    simpa only [sum_const, nsmul_eq_mul, ← mul_sum, hcard, Nat.cast_sub hdeg, Nat.cast_one] using hh
  have hroot := congrFun hsol e.snd
  rw [coreMatrix_mulVec_apply] at hroot
  change (β + ((G.degree e.snd : ℝ) - 1) / β) * y e.snd - ∑ w ∈ N, y w = 1 at hroot
  have hidentity : β ^ 2 * y e.snd + ((G.degree e.snd : ℝ) - 1) * y e.snd =
      β + β * (∑ w ∈ N.erase e.fst, y w) + β * y e.fst := by
    rw [← sum_erase_add N y hu] at hroot
    have hh := congrArg (fun a : ℝ => β * a) hroot
    field_simp [ne_of_gt hβp] at hh
    rw [← sum_erase_add N y hu] at hh
    nlinarith only [hh]
  have hm := mul_le_mul_of_nonneg_left heBad (le_of_lt hβp)
  nlinarith only [hidentity, hm, hs, hβp]

section MatrixMaximumPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A positive strict supersolution gives the maximum principle for a nonnegative matrix. -/
theorem nonnegative_of_positive_supersolution (B : Matrix ι ι ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (β : ℝ) (z : ι → ℝ) (hz : ∀ i, 0 < z i)
    (hstrict : ∀ i, (B *ᵥ z) i < β * z i) (y : ι → ℝ)
    (hy : ∀ i, 0 ≤ β * y i - (B *ᵥ y) i) : ∀ i, 0 ≤ y i := by
  intro i
  by_contra hi
  have hineg : y i < 0 := lt_of_not_ge hi
  obtain ⟨d, _, hmin⟩ := (univ : Finset ι).exists_min_image
    (fun j => y j / z j) ⟨i, mem_univ _⟩
  let r := y d / z d
  have hr : r < 0 := (hmin i (mem_univ _)).trans_lt (div_neg_of_neg_of_pos hineg (hz i))
  have hd : y d = r * z d := by dsimp [r]; field_simp [ne_of_gt (hz d)]
  have hbound (j : ι) : r * z j ≤ y j :=
    (le_div_iff₀ (hz j)).mp (hmin j (mem_univ _))
  have hsum : r * (B *ᵥ z) d ≤ (B *ᵥ y) d := by
    simp only [mulVec, dotProduct, mul_sum]
    apply sum_le_sum
    intro j _
    have he := mul_le_mul_of_nonneg_left (hbound j) (hB d j)
    nlinarith only [he]
  have hgap : 0 < β * z d - (B *ᵥ z) d := sub_pos.mpr (hstrict d)
  have hn := mul_neg_of_neg_of_pos hr hgap
  have hp := hy d
  rw [hd] at hp
  nlinarith only [hp, hsum, hn]

end MatrixMaximumPrinciple

section PartialResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixPartialResolvent (B : Matrix ι ι ℝ) (β : ℝ) (N : ℕ) : Matrix ι ι ℝ :=
  β⁻¹ • ∑ k ∈ range N, (β⁻¹ • B) ^ k

theorem matrixPartialResolvent_mul (B : Matrix ι ι ℝ) (β : ℝ) (hβ : β ≠ 0) (N : ℕ) :
    (β • (1 : Matrix ι ι ℝ) - B) * matrixPartialResolvent B β N =
      1 - (β⁻¹ • B) ^ N := by
  have he : β • (1 : Matrix ι ι ℝ) - B = β • (1 - β⁻¹ • B) := by
    simp only [smul_sub, smul_smul, mul_inv_cancel₀ hβ, one_smul]
  rw [he, matrixPartialResolvent]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hβ,
    mul_inv_cancel₀ hβ, one_smul]
  exact mul_neg_geom_sum _ N

theorem matrixPartialResolvent_sum (B : Matrix ι ι ℝ) (β : ℝ) (N : ℕ) :
    matrixPartialResolvent B β N = ∑ k ∈ range N, β⁻¹ ^ (k + 1) • B ^ k := by
  rw [matrixPartialResolvent, smul_sum]
  apply sum_congr rfl
  intro k _
  simp only [smul_pow, smul_smul, pow_succ, mul_comm β⁻¹]

theorem matrixPartialResolvent_le_inverse (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (β : ℝ) (hβ : 0 < β) (hM : IsUnit (β • (1 : Matrix ι ι ℝ) - B).det)
    (hInv : ∀ i j, 0 ≤ (β • (1 : Matrix ι ι ℝ) - B)⁻¹ i j) (N : ℕ) (i j : ι) :
    matrixPartialResolvent B β N i j ≤ (β • (1 : Matrix ι ι ℝ) - B)⁻¹ i j := by
  let M := β • (1 : Matrix ι ι ℝ) - B
  let A := β⁻¹ • B
  have hA (i j : ι) : 0 ≤ A i j := by
    change 0 ≤ β⁻¹ * B i j
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hβ)) (hB i j)
  have hAn (n : ℕ) : ∀ i j, 0 ≤ (A ^ n) i j := by
    induction n with
    | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)
  have hrem : 0 ≤ (M⁻¹ * A ^ N) i j := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (hInv i k) (hAn N k j)
  have he := congrArg (fun X => M⁻¹ * X) (matrixPartialResolvent_mul B β (ne_of_gt hβ) N)
  dsimp only at he
  change M⁻¹ * (M * matrixPartialResolvent B β N) = M⁻¹ * (1 - A ^ N) at he
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one] at he
  have hij := congrArg (fun X => X i j) he
  simp only [Matrix.sub_apply] at hij
  change matrixPartialResolvent B β N i j ≤ M⁻¹ i j
  linarith only [hij, hrem]

end PartialResolvent

theorem core_positive_edge_solution (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) :
    ∃ z : G.Dart → ℝ, (∀ d, 0 < z d) ∧
      (β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G) *ᵥ z = fun _ => 1 := by
  have hr2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  have hβ1 : 1 < β := by linarith
  have hβp : 0 < β := by linarith
  let y := (coreMatrix G β)⁻¹ *ᵥ fun _ => (1 : ℝ)
  have hyp : ∀ v, 0 < y v := coreMatrix_inv_ones_pos G hc hd hz R hR hr β hβ
  have hsol : coreMatrix G β *ᵥ y = fun _ => 1 := by
    dsimp [y]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (ne_of_gt (coreMatrix_det_pos G hc hd hz R hR hr β hβ))), one_mulVec]
  let z : G.Dart → ℝ := fun d => y d.snd - y d.fst / β
  have hzp : ∀ d, 0 < z d := by
    intro d
    apply sub_pos.mpr
    apply (div_lt_iff₀ hβp).mpr
    simpa only [mul_comm] using core_solution_edge_ratio G hβ1 y hyp hsol d
  have hzform : z = ((headMatrix G).transpose - β⁻¹ • (tailMatrix G).transpose) *ᵥ y := by
    ext d
    simp only [sub_mulVec, smul_mulVec_assoc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp [z, mulVec, dotProduct, headMatrix, tailMatrix, div_eq_mul_inv, mul_comm]
  refine ⟨z, hzp, ?_⟩
  rw [hzform, mulVec_mulVec, coreMatrix_head_incidence G β (ne_of_gt hβp),
    ← mulVec_mulVec, hsol]
  ext d
  simp [mulVec, dotProduct, headMatrix]

theorem core_nonbacktracking_inv_mulVec_nonneg (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β)
    (x : G.Dart → ℝ) (hx : ∀ d, 0 ≤ x d) :
    ∀ d, 0 ≤ ((β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G)⁻¹ *ᵥ x) d := by
  obtain ⟨z, hzp, hzsol⟩ := core_positive_edge_solution G hc hd hz R hR hr β hβ
  let M := β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G
  have hB : ∀ d e, 0 ≤ nonbacktrackingMatrix G d e := by
    intro d e
    dsimp [nonbacktrackingMatrix]
    split_ifs <;> norm_num
  have hstrict (d : G.Dart) : (nonbacktrackingMatrix G *ᵥ z) d < β * z d := by
    have he := congrFun hzsol d
    simp only [sub_mulVec, smul_mulVec_assoc, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
    linarith
  apply nonnegative_of_positive_supersolution (nonbacktrackingMatrix G) hB β z hzp hstrict
  have hsol : M *ᵥ (M⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (ne_of_gt (core_nonbacktracking_det_pos G hc hd hz R hR hr β hβ))), one_mulVec]
  intro d
  have he := congrFun hsol d
  dsimp [M] at he
  simp only [sub_mulVec, smul_mulVec_assoc, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [he]
  exact hx d

theorem core_finite_walk_sum_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (N : ℕ) (u v : V) :
    (if u = v then (1 : ℝ) else 0) +
      (∑ k ∈ range N, β⁻¹ ^ (k + 1) * (nonbacktrackingWalks G (k + 1) u v).card) ≤
      (β - β⁻¹) * (coreMatrix G β)⁻¹ u v := by
  classical
  let B := nonbacktrackingMatrix G
  let M := β • (1 : Matrix G.Dart G.Dart ℝ) - B
  let P := matrixPartialResolvent B β N
  have hr2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  have hβp : 0 < β := by linarith
  have hB : ∀ d e, 0 ≤ B d e := by
    intro d e
    dsimp [B, nonbacktrackingMatrix]
    split_ifs <;> norm_num
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (core_nonbacktracking_det_pos G hc hd hz R hR hr β hβ))
  have hInv (d e : G.Dart) : 0 ≤ M⁻¹ d e := by
    have he := core_nonbacktracking_inv_mulVec_nonneg G hc hd hz R hR hr β hβ
      (Pi.single e 1) (by intro i; simp only [Pi.single_apply]; split_ifs <;> norm_num) d
    simpa only [mulVec_single_one] using he
  have hP (d e : G.Dart) : P d e ≤ M⁻¹ d e :=
    matrixPartialResolvent_le_inverse B hB β hβp hM hInv N d e
  have hcount : (tailMatrix G * P * (headMatrix G).transpose) u v =
      ∑ k ∈ range N, β⁻¹ ^ (k + 1) * (nonbacktrackingWalks G (k + 1) u v).card := by
    dsimp [P, B]
    rw [matrixPartialResolvent_sum]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrix_pow_eq_card_nonbacktrackingWalks]
  have hle : (tailMatrix G * P * (headMatrix G).transpose) u v ≤
      (tailMatrix G * M⁻¹ * (headMatrix G).transpose) u v := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_right ?_ (show 0 ≤ headMatrix G v e by
      dsimp [headMatrix]; split_ifs <;> norm_num)
    apply sum_le_sum
    intro d _
    exact mul_le_mul_of_nonneg_left (hP d e) (by dsimp [tailMatrix]; split_ifs <;> norm_num)
  have hF := congrArg (fun X => X u v) (core_walk_resolvent G hc hd hz R hR hr β hβ)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hF
  rw [← hF, ← hcount]
  simpa only [Matrix.one_apply] using add_le_add_left hle ((1 : Matrix V V ℝ) u v)

theorem coreMatrix_inv_entry_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (u v : V) :
    (coreMatrix G β)⁻¹ u v ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by
  classical
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hs := coreMatrix_inv_sq_le G hc hd hz R hR hr β hβ (Pi.single v 1)
  simp only [mulVec_single_one, Matrix.transpose_apply] at hs
  have hsingle : (∑ w : V, (Pi.single v (1 : ℝ) w) ^ 2) = (1 : ℝ) := by simp [Pi.single_apply]
  rw [hsingle, mul_one] at hs
  have he : (coreMatrix G β)⁻¹ u v ^ 2 ≤ ∑ w : V, (coreMatrix G β)⁻¹ w v ^ 2 :=
    single_le_sum (f := fun w => (coreMatrix G β)⁻¹ w v ^ 2)
      (fun w _ => sq_nonneg _) (mem_univ u)
  have ha : |(coreMatrix G β)⁻¹ u v| ≤ c :=
    (sq_le_sq₀ (abs_nonneg _) hc0).mp (by simpa only [sq_abs] using he.trans hs)
  exact (le_abs_self _).trans ha

theorem core_finite_walk_sum_le_constant (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (N : ℕ) (u v : V) :
    (if u = v then (1 : ℝ) else 0) +
      (∑ k ∈ range N, β⁻¹ ^ (k + 1) * (nonbacktrackingWalks G (k + 1) u v).card) ≤
      (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) := by
  have hr2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  have hβ1 : 1 < β := by linarith
  have hβp : 0 < β := by linarith
  have hinv1 : β⁻¹ ≤ 1 := by
    rw [← one_div β]
    exact (div_le_iff₀ hβp).mpr (by linarith)
  have hinvhalf : (1 / 2 : ℝ) ≤ β⁻¹ := by
    rw [← one_div β]
    gcongr
  have hscale : 0 ≤ β - β⁻¹ := by linarith
  have hscaleub : β - β⁻¹ ≤ 3 / 2 := by linarith
  calc
    _ ≤ (β - β⁻¹) * (coreMatrix G β)⁻¹ u v := core_finite_walk_sum_le G hc hd hz R hR hr β hβ N u v
    _ ≤ (β - β⁻¹) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (coreMatrix_inv_entry_le G hc hd hz R hR hr β hβ u v) hscale
    _ ≤ _ := mul_le_mul_of_nonneg_right hscaleub (by positivity)

theorem core_walk_card_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (r : ℕ) (u v : V) :
    ((nonbacktrackingWalks G r u v).card : ℝ) ≤
      (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * β ^ r := by
  classical
  have hr2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  have hβp : 0 < β := by linarith
  have hf := core_finite_walk_sum_le_constant G hc hd hz R hR hr β hβ hβ2 r u v
  cases r with
  | zero =>
    by_cases huv : u = v
    · subst v
      simpa [nonbacktrackingWalks, SimpleGraph.finsetWalkLength, Finset.filter_singleton, Nonbacktracking] using hf
    · simp [nonbacktrackingWalks, SimpleGraph.finsetWalkLength, Nonbacktracking, huv]
  | succ k =>
    have hterm : β⁻¹ ^ (k + 1) * ((nonbacktrackingWalks G (k + 1) u v).card : ℝ) ≤
        ∑ j ∈ range (k + 1), β⁻¹ ^ (j + 1) * (nonbacktrackingWalks G (j + 1) u v).card := by
      apply single_le_sum (a := k) (f := fun j => β⁻¹ ^ (j + 1) *
        ((nonbacktrackingWalks G (j + 1) u v).card : ℝ))
      · intro j _
        positivity
      · exact mem_range.mpr (by omega)
    have hdelta : 0 ≤ (if u = v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have he : β⁻¹ ^ (k + 1) * ((nonbacktrackingWalks G (k + 1) u v).card : ℝ) ≤
        (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) := by linarith only [hterm, hdelta, hf]
    have hm := mul_le_mul_of_nonneg_right he (pow_nonneg (le_of_lt hβp) (k + 1))
    have hcancel : β⁻¹ ^ (k + 1) * β ^ (k + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hβp), one_pow]
    have hleft : β⁻¹ ^ (k + 1) * ((nonbacktrackingWalks G (k + 1) u v).card : ℝ) * β ^ (k + 1) =
        (nonbacktrackingWalks G (k + 1) u v).card := by
      calc
        _ = (β⁻¹ ^ (k + 1) * β ^ (k + 1)) * (nonbacktrackingWalks G (k + 1) u v).card := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [hleft] at hm
    exact hm

end ErdosGyarfas
