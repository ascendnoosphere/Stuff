import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix

/-! Absolute resolvent convergence above the spectral radius, including arbitrary finite matrices. -/

namespace ErdosGyarfas

open Filter Finset Matrix
open scoped Topology Matrix.L2OpNorm

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Gelfand's formula gives an eventual geometric bound with any larger positive base. -/
theorem norm_pow_eventually_le_of_spectralRadius_lt (a : A) (r : ℝ) (hr : 0 < r)
    (hρ : spectralRadius ℂ a < ENNReal.ofReal r) : ∀ᶠ k : ℕ in atTop, ‖a ^ k‖ ≤ r ^ k := by
  have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  have he : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (‖a ^ k‖ ^ (1 / (k : ℝ))) < ENNReal.ofReal r :=
    ht.eventually (gt_mem_nhds hρ)
  filter_upwards [he, eventually_ge_atTop 1] with k hk hk1
  have hroot : ‖a ^ k‖ ^ (1 / (k : ℝ)) < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hk
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hroot.le k
  rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega : k ≠ 0)] at hp
  exact hp

theorem summable_norm_scaled_powers (a : A) (s : ℝ) (hs : 0 < s)
    (hρ : spectralRadius ℂ a < ENNReal.ofReal s) :
    Summable (fun k : ℕ => ‖(((s : ℂ)⁻¹) • a) ^ k‖) := by
  have hρs := ENNReal.toReal_lt_of_lt_ofReal hρ
  obtain ⟨r, hρr, hrs⟩ := exists_between hρs
  have hr : 0 < r := (ENNReal.toReal_nonneg).trans_lt hρr
  have hρr' : spectralRadius ℂ a < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt hρ.ne_top).mpr hρr
  have hg := norm_pow_eventually_le_of_spectralRadius_lt a r hr hρr'
  apply Summable.of_norm_bounded_eventually_nat (fun k => (r / s) ^ k)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs).mpr hrs))
  filter_upwards [hg] with k hk
  simp only [norm_norm]
  calc
    _ = s⁻¹ ^ k * ‖a ^ k‖ := by
      rw [smul_pow, norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    _ ≤ s⁻¹ ^ k * r ^ k := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

omit [NormedAlgebra ℂ A] in
/-- Summability itself supplies both inverse identities for the geometric series. -/
noncomputable def summableGeometricUnit (a : A) (hs : Summable (fun k : ℕ => a ^ k)) : Aˣ where
  val := 1 - a
  inv := ∑' k : ℕ, a ^ k
  val_inv := by
    have hl := hs.hasSum.mul_left (1 - a)
    have hr : Tendsto (fun N : ℕ => ∑ k ∈ range N, (1 - a) * a ^ k) atTop (𝓝 (1 : A)) := by
      have hh := (tendsto_const_nhds (x := (1 : A))).sub hs.tendsto_atTop_zero
      simp only [sub_zero] at hh
      apply hh.congr' (Eventually.of_forall fun N => ?_)
      rw [← mul_sum, mul_neg_geom_sum]
    exact tendsto_nhds_unique hl.tendsto_sum_nat hr
  inv_val := by
    have hl := hs.hasSum.mul_right (1 - a)
    have hr : Tendsto (fun N : ℕ => ∑ k ∈ range N, a ^ k * (1 - a)) atTop (𝓝 (1 : A)) := by
      have hh := (tendsto_const_nhds (x := (1 : A))).sub hs.tendsto_atTop_zero
      simp only [sub_zero] at hh
      apply hh.congr' (Eventually.of_forall fun N => ?_)
      rw [← sum_mul, geom_sum_mul_neg]
    exact tendsto_nhds_unique hl.tendsto_sum_nat hr

end BanachAlgebra

section NormedField

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem resolvent_isUnit_of_summable_scaled_powers (a : A) (z : 𝕜) (hz : z ≠ 0)
    (ht : Summable (fun k : ℕ => (z⁻¹ • a) ^ k)) : IsUnit (z • (1 : A) - a) := by
  have hu := (summableGeometricUnit (z⁻¹ • a) ht).isUnit.smul (Units.mk0 z hz)
  simpa only [Units.smul_def, Units.val_mk0, summableGeometricUnit, smul_sub, smul_smul,
    mul_inv_cancel₀ hz, one_smul] using hu

omit [CompleteSpace A] in
theorem resolvent_hasSum_of_summable_scaled_powers (a : A) (z : 𝕜) (hz : z ≠ 0)
    (ht : Summable (fun k : ℕ => (z⁻¹ • a) ^ k)) :
    HasSum (fun k : ℕ => z⁻¹ ^ (k + 1) • a ^ k) (Ring.inverse (z • (1 : A) - a)) := by
  let t : A := z⁻¹ • a
  let u := summableGeometricUnit t ht
  have hM : z • (1 - t) = z • (1 : A) - a := by
    dsimp only [t]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  let v : Aˣ := {
    val := z • (1 : A) - a
    inv := z⁻¹ • ∑' k : ℕ, t ^ k
    val_inv := by
      rw [← hM, smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul]
      exact u.val_inv
    inv_val := by
      rw [← hM, smul_mul_smul_comm, inv_mul_cancel₀ hz, one_smul]
      exact u.inv_val }
  have hInv : Ring.inverse (z • (1 : A) - a) = z⁻¹ • ∑' k : ℕ, t ^ k := Ring.inverse_unit v
  rw [hInv]
  simpa only [t, smul_pow, smul_smul, pow_succ'] using ht.hasSum.const_smul z⁻¹

omit [CompleteSpace A] in
theorem resolvent_summable_norm_of_scaled (a : A) (z : 𝕜)
    (ht : Summable (fun k : ℕ => ‖(z⁻¹ • a) ^ k‖)) :
    Summable (fun k : ℕ => ‖z⁻¹ ^ (k + 1) • a ^ k‖) := by
  have he := ht.mul_left ‖z⁻¹‖
  have hterm (k : ℕ) : z⁻¹ ^ (k + 1) • a ^ k = z⁻¹ • ((z⁻¹ • a) ^ k) := by
    simp only [smul_pow, smul_smul, pow_succ']
  simpa only [hterm, norm_smul] using he

end NormedField

section BanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem banach_resolvent_hasSum (a : A) (s : ℝ) (hs : 0 < s)
    (hρ : spectralRadius ℂ a < ENNReal.ofReal s) :
    HasSum (fun k : ℕ => ((s : ℂ)⁻¹ ^ (k + 1)) • a ^ k) (Ring.inverse ((s : ℂ) • (1 : A) - a)) :=
  resolvent_hasSum_of_summable_scaled_powers a (s : ℂ) (by exact_mod_cast hs.ne')
    (Summable.of_norm (summable_norm_scaled_powers a s hs hρ))

theorem banach_resolvent_summable_norm (a : A) (s : ℝ) (hs : 0 < s)
    (hρ : spectralRadius ℂ a < ENNReal.ofReal s) :
    Summable (fun k : ℕ => ‖((s : ℂ)⁻¹ ^ (k + 1)) • a ^ k‖) := by
  exact resolvent_summable_norm_of_scaled a (s : ℂ) (summable_norm_scaled_powers a s hs hρ)

end BanachAlgebra

/-- The finite-matrix series converges absolutely in Euclidean operator norm. -/
theorem finite_matrix_resolvent_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (s : ℝ) (hs : 0 < s) (hρ : spectralRadius ℂ M < ENNReal.ofReal s) :
    HasSum (fun k : ℕ => ((s : ℂ)⁻¹ ^ (k + 1)) • M ^ k) ((s : ℂ) • (1 : Matrix ι ι ℂ) - M)⁻¹ ∧
      Summable (fun k : ℕ => ‖((s : ℂ)⁻¹ ^ (k + 1)) • M ^ k‖) := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact ⟨banach_resolvent_hasSum M s hs hρ, banach_resolvent_summable_norm M s hs hρ⟩

noncomputable def matrixRealPart {ι : Type*} [Fintype ι] : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap Complex.reLm.mapMatrix

@[simp] theorem matrixRealPart_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (i j : ι) :
    matrixRealPart M i j = (M i j).re := rfl

theorem matrixRealPart_complexify {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    matrixRealPart (M.map Complex.ofReal) = M := by ext i j; exact Complex.ofReal_re _

theorem real_matrix_summable_norm_scaled_powers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (s : ℝ) (hs : 0 < s)
    (hρ : spectralRadius ℂ (M.map Complex.ofReal) < ENNReal.ofReal s) :
    Summable (fun k : ℕ => ‖(s⁻¹ • M) ^ k‖) := by
  let MC := M.map Complex.ofReal
  let F : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℝ := matrixRealPart
  have hmap : (s⁻¹ • M).map Complex.ofReal = ((s : ℂ)⁻¹) • MC := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    rfl
  have hpow (k : ℕ) : (((s : ℂ)⁻¹) • MC) ^ k = ((s⁻¹ • M) ^ k).map Complex.ofReal := by
    rw [← hmap]
    exact ((algebraMap ℝ ℂ).mapMatrix.map_pow (s⁻¹ • M) k).symm
  have hFpow (k : ℕ) : F ((((s : ℂ)⁻¹) • MC) ^ k) = (s⁻¹ • M) ^ k := by
    rw [hpow]
    exact matrixRealPart_complexify _
  have ht := (summable_norm_scaled_powers MC s hs hρ).mul_left ‖F‖
  apply Summable.of_norm_bounded (fun k => ‖F‖ * ‖((((s : ℂ)⁻¹) • MC) ^ k)‖) ht
  intro k
  simp only [norm_norm]
  rw [← hFpow]
  exact F.le_opNorm _

/-- Real matrices retain their native inverse and real Euclidean operator norm. -/
theorem real_matrix_resolvent_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (s : ℝ) (hs : 0 < s)
    (hρ : spectralRadius ℂ (M.map Complex.ofReal) < ENNReal.ofReal s) :
    HasSum (fun k : ℕ => s⁻¹ ^ (k + 1) • M ^ k) (s • (1 : Matrix ι ι ℝ) - M)⁻¹ ∧
      Summable (fun k : ℕ => ‖s⁻¹ ^ (k + 1) • M ^ k‖) := by
  have ht := real_matrix_summable_norm_scaled_powers M s hs hρ
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact ⟨resolvent_hasSum_of_summable_scaled_powers M s hs.ne' (Summable.of_norm ht),
    resolvent_summable_norm_of_scaled M s ht⟩

end ErdosGyarfas
