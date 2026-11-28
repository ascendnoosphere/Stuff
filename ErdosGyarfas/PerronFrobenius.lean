import ErdosGyarfas.FiniteMatrixResolvents
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The finite-dimensional Perron–Frobenius existence theorem, including reducible matrices. -/

namespace ErdosGyarfas

open Matrix Filter Finset
open scoped Topology Matrix.L2OpNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem nonnegative_matrix_pow (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    ∀ i j, 0 ≤ (M ^ k) i j := by
  induction k with
  | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

theorem nonnegative_matrix_resolvent (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (s : ℝ) (hs : 0 < s)
    (hρ : spectralRadius ℂ (M.map Complex.ofReal) < ENNReal.ofReal s) :
    ∀ i j, 0 ≤ (s • (1 : Matrix ι ι ℝ) - M)⁻¹ i j := by
  have ht := (real_matrix_resolvent_series M s hs hρ).1
  intro i j
  have he := (continuous_apply j).tendsto _ |>.comp
    ((continuous_apply i).tendsto _ |>.comp ht.tendsto_sum_nat)
  apply ge_of_tendsto he
  filter_upwards [] with N
  simp only [Function.comp_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_nonneg fun k _ => mul_nonneg (by positivity) (nonnegative_matrix_pow M hM k i j)

/-- An eigenvector of maximal complex modulus gives a nonzero nonnegative subeigenvector. -/
theorem exists_nonnegative_subeigenvector [Nonempty ι]
    (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧
      ∀ i, (spectralRadius ℂ (M.map Complex.ofReal)).toReal * v i ≤ (M *ᵥ v) i := by
  let MC := M.map Complex.ofReal
  obtain ⟨z, hz, hzn⟩ := spectrum.exists_nnnorm_eq_spectralRadius MC
  have hz' : z ∈ spectrum ℂ (Matrix.toLinAlgEquiv' MC) := by
    rwa [AlgEquiv.spectrum_eq]
  obtain ⟨w, hw⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz').exists_hasEigenvector
  have he : MC *ᵥ w = z • w := hw.apply_eq_smul
  refine ⟨fun i => ‖w i‖, ?_, fun i => norm_nonneg _, ?_⟩
  · intro hv
    apply hw.2
    ext i
    have hi := congrFun hv i
    simpa only [Pi.zero_apply, norm_eq_zero] using hi
  · intro i
    have hr : (spectralRadius ℂ MC).toReal = ‖z‖ := by rw [← hzn, ENNReal.coe_toReal]; rfl
    rw [hr, ← norm_mul]
    change ‖(z • w) i‖ ≤ _
    rw [← he]
    calc
      ‖(MC *ᵥ w) i‖ ≤ ∑ j, ‖MC i j * w j‖ := norm_sum_le _ _
      _ = (M *ᵥ fun j => ‖w j‖) i := by
        simp only [norm_mul, MC, Matrix.map_apply, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hM i _), Matrix.mulVec, dotProduct]

/-- The spectral radius has a nonnegative eigenvector of Euclidean norm one. -/
theorem finite_matrix_perron_frobenius [Nonempty ι]
    (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) :
    ∃ x : EuclideanSpace ℝ ι, ‖x‖ = 1 ∧ (∀ i, 0 ≤ x i) ∧
      M *ᵥ (fun i => x i) =
        (spectralRadius ℂ (M.map Complex.ofReal)).toReal • (fun i => x i) := by
  classical
  let r := (spectralRadius ℂ (M.map Complex.ofReal)).toReal
  obtain ⟨v, hv0, hv, hsub⟩ := exists_nonnegative_subeigenvector M hM
  obtain ⟨i, hi⟩ : ∃ i, 0 < v i := by
    by_contra! hn
    exact hv0 (funext fun i => le_antisymm (hn i) (hv i))
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let s : ℕ → ℝ := fun n => r + ε n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; linarith [hε n]
  have hρfin : spectralRadius ℂ (M.map Complex.ofReal) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm _)
  have hρ (n : ℕ) : spectralRadius ℂ (M.map Complex.ofReal) < ENNReal.ofReal (s n) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hρfin).mpr (by dsimp [s]; linarith [hε n])
  let B : ℕ → Matrix ι ι ℝ := fun n => s n • 1 - M
  have hB (n : ℕ) : IsUnit (B n) :=
    resolvent_isUnit_of_summable_scaled_powers M (s n) (hs n).ne'
      (Summable.of_norm (real_matrix_summable_norm_scaled_powers M (s n) (hs n) (hρ n)))
  have hleft (n : ℕ) : B n * (B n)⁻¹ = 1 := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.mul_inverse_cancel _ (hB n)
  have hright (n : ℕ) : (B n)⁻¹ * B n = 1 := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact Ring.inverse_mul_cancel _ (hB n)
  have hBinv (n : ℕ) : ∀ i j, 0 ≤ (B n)⁻¹ i j :=
    nonnegative_matrix_resolvent M hM (s n) (hs n) (hρ n)
  let Y : ℕ → (ι → ℝ) := fun n => (B n)⁻¹ *ᵥ v
  have hY (n : ℕ) (j : ι) : 0 ≤ Y n j :=
    sum_nonneg fun k _ => mul_nonneg (hBinv n j k) (hv k)
  have hsol (n : ℕ) : s n • Y n - M *ᵥ Y n = v := by
    calc
      _ = B n *ᵥ Y n := by simp only [B, sub_mulVec, smul_mulVec_assoc, one_mulVec]
      _ = v := by change B n *ᵥ ((B n)⁻¹ *ᵥ v) = v; rw [mulVec_mulVec, hleft, one_mulVec]
  have hlower (n : ℕ) (j : ι) : v j ≤ ε n * Y n j := by
    have hpos : 0 ≤ ((B n)⁻¹ *ᵥ (M *ᵥ v - r • v)) j := by
      apply sum_nonneg
      intro k _
      exact mul_nonneg (hBinv n j k) (sub_nonneg.mpr (hsub k))
    have heq : M *ᵥ v - r • v = ε n • v - B n *ᵥ v := by
      ext k
      simp only [B, s, sub_mulVec, smul_mulVec_assoc, one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, mulVec_sub, mulVec_smul, mulVec_mulVec, hright, one_mulVec] at hpos
    change 0 ≤ ε n * Y n j - v j at hpos
    linarith
  have hY0 (n : ℕ) : Y n ≠ 0 := by
    intro he
    have hh := hlower n i
    rw [he] at hh
    simpa using (hi.trans_le hh)
  have hnorm (n : ℕ) : 0 < ‖Y n‖ := norm_pos_iff.mpr (hY0 n)
  have hsize (n : ℕ) : ‖Y n‖⁻¹ ≤ ε n / v i := by
    apply (inv_le_iff_one_le_mul₀ (hnorm n)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hi).mpr
    have hn := norm_le_pi_norm (Y n) i
    rw [Real.norm_eq_abs, abs_of_nonneg (hY n i)] at hn
    simpa only [one_mul] using (hlower n i).trans (mul_le_mul_of_nonneg_left hn (hε n).le)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hinv : Tendsto (fun n => ‖Y n‖⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun n => inv_nonneg.mpr (norm_nonneg _)) hsize (by
      simpa only [zero_div] using hεlim.div_const (v i))
  let X : ℕ → (ι → ℝ) := fun n => ‖Y n‖⁻¹ • Y n
  have hXnorm (n : ℕ) : ‖X n‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (hY0 n)
  have hX (n : ℕ) (j : ι) : 0 ≤ X n j :=
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hY n j)
  obtain ⟨x, hxnorm, φ, hφ, hxlim⟩ :=
    (isCompact_sphere (0 : ι → ℝ) 1).tendsto_subseq (fun n => by simpa using hXnorm n)
  have hxn : ‖x‖ = 1 := by simpa using hxnorm
  have hx (j : ι) : 0 ≤ x j := ge_of_tendsto
    ((continuous_apply j).tendsto x |>.comp hxlim)
    (Eventually.of_forall fun n => hX (φ n) j)
  have hsLim : Tendsto s atTop (𝓝 r) := by
    simpa only [add_zero] using tendsto_const_nhds.add hεlim
  have hsolX (n : ℕ) : s n • X n - M *ᵥ X n = ‖Y n‖⁻¹ • v := by
    dsimp only [X]
    rw [mulVec_smul, smul_comm (s n), ← smul_sub, hsol]
  have hlim := ((hsLim.comp hφ.tendsto_atTop).smul hxlim).sub
    (((M.mulVecLin).continuous_of_finiteDimensional.tendsto x).comp hxlim)
  have hzlim : Tendsto (fun n => ‖Y (φ n)‖⁻¹ • v) atTop (𝓝 (0 : ι → ℝ)) := by
    simpa only [zero_smul] using (hinv.comp hφ.tendsto_atTop).smul (tendsto_const_nhds (x := v))
  have he : r • x - M *ᵥ x = 0 :=
    tendsto_nhds_unique (hlim.congr (fun n => hsolX (φ n))) hzlim
  have hMx : M *ᵥ x = r • x := (sub_eq_zero.mp he).symm
  let u : EuclideanSpace ℝ ι := (WithLp.equiv 2 (ι → ℝ)).symm x
  have hu : u ≠ 0 := by
    intro he
    have hxx : x = 0 := congrArg (WithLp.equiv 2 (ι → ℝ)) he
    rw [hxx, norm_zero] at hxn
    norm_num at hxn
  refine ⟨‖u‖⁻¹ • u, norm_smul_inv_norm (𝕜 := ℝ) hu, ?_, ?_⟩
  · intro j
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hx j)
  · change M *ᵥ (‖u‖⁻¹ • x) = r • (‖u‖⁻¹ • x)
    rw [mulVec_smul, hMx, smul_comm]

end ErdosGyarfas
