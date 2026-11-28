import ErdosGyarfas.Polynomials
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Uniform bounds include the repeated-root boundary of the walk polynomials. -/

namespace ErdosGyarfas

open Polynomial Polynomial.Chebyshev Finset

theorem abs_sin_nat_mul_le (θ : ℝ) (n : ℕ) :
    |Real.sin ((n : ℝ) * θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
    calc
      _ ≤ |Real.sin (n * θ) * Real.cos θ| + |Real.cos (n * θ) * Real.sin θ| := abs_add _ _
      _ = |Real.sin (n * θ)| * |Real.cos θ| + |Real.cos (n * θ)| * |Real.sin θ| := by
        rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (n * θ)| * 1 + 1 * |Real.sin θ| := by
        gcongr <;> exact Real.abs_cos_le_one _
      _ ≤ n * |Real.sin θ| + |Real.sin θ| := by simpa using add_le_add_right ih |Real.sin θ|
      _ = _ := by ring

theorem chebyshev_T_abs_le (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) :
    |(T ℝ (n : ℤ)).eval x| ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rw [← Real.cos_arccos hlo hhi, T_real_cos]
  exact Real.abs_cos_le_one _

theorem chebyshev_U_abs_le (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) :
    |(U ℝ (n : ℤ)).eval x| ≤ (n : ℝ) + 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  by_cases hpos : x = 1
  · subst x
    simp [U_eval_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  by_cases hneg : x = -1
  · subst x
    rw [U_eval_neg_one, abs_mul]
    have hn : |(((n : ℤ).negOnePow : ℤ) : ℝ)| = 1 := by
      exact_mod_cast Int.abs_negOnePow (n : ℤ)
    simp [hn, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hsin : 0 < Real.sin (Real.arccos x) := by
    rw [Real.sin_arccos]
    apply Real.sqrt_pos.mpr
    have hxl : -1 < x := lt_of_le_of_ne hlo (Ne.symm hneg)
    have hxh : x < 1 := lt_of_le_of_ne hhi hpos
    nlinarith
  have he := U_real_cos (Real.arccos x) (n : ℤ)
  rw [Real.cos_arccos hlo hhi] at he
  have hb := abs_sin_nat_mul_le (Real.arccos x) (n + 1)
  have hcast : ((n : ℤ) + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast] at he
  rw [← he, abs_mul, abs_of_pos hsin, Nat.cast_add, Nat.cast_one] at hb
  nlinarith

/-- A normalized walk polynomial is a positive combination of the two Chebyshev families. -/
theorem walkPolynomial_chebyshev (x : ℝ) (n : ℕ) :
    walkPolynomial (2 * Real.sqrt 2 * x) (n + 1) = Real.sqrt 2 ^ (n + 1) *
      ((T ℝ ((n + 1 : ℕ) : ℤ)).eval x + (1 / 2 : ℝ) * (U ℝ ((n + 1 : ℕ) : ℤ)).eval x) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero => norm_num [walkPolynomial]; ring
  | one =>
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat, walkPolynomial, T_two, U_two,
      eval_sub, eval_mul, eval_ofNat, eval_X, eval_pow, eval_one]
    nlinarith [hs]
  | more n ih ih' =>
    have ht := congrArg (Polynomial.eval x) (T_add_two ℝ (((n + 1 : ℕ) : ℤ)))
    have hu := congrArg (Polynomial.eval x) (U_add_two ℝ (((n + 1 : ℕ) : ℤ)))
    have hidx : ((n + 1 : ℕ) : ℤ) + 2 = ((n + 3 : ℕ) : ℤ) := by omega
    have hidx' : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by omega
    simp only [hidx, hidx', eval_sub, eval_mul, eval_ofNat, eval_X] at ht hu
    change (2 * Real.sqrt 2 * x) * walkPolynomial (2 * Real.sqrt 2 * x) (n + 2) -
      2 * walkPolynomial (2 * Real.sqrt 2 * x) (n + 1) = _
    rw [ih, ih', show n + 2 + 1 = n + 3 by omega, ht, hu]
    rw [show n + 3 = (n + 1) + 2 by omega,
      pow_add (Real.sqrt 2) (n + 1) 2, hs, pow_succ (Real.sqrt 2) (n + 1)]
    ring_nf
    rw [show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, hs]]
    ring

theorem walkPolynomial_boundary (n : ℕ) :
    walkPolynomial (2 * Real.sqrt 2) (n + 1) =
      Real.sqrt 2 ^ (n + 1) * ((n : ℝ) + 4) / 2 := by
  have he := walkPolynomial_chebyshev 1 n
  simp only [mul_one, T_eval_one, U_eval_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
    Nat.cast_add, Nat.cast_one] at he
  rw [he]
  ring

theorem walkPolynomial_central_bound (x : ℝ) (hx : |x| ≤ 2 * Real.sqrt 2) (n : ℕ) :
    |walkPolynomial x (n + 1)| ≤ walkPolynomial (2 * Real.sqrt 2) (n + 1) := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht : |x / (2 * Real.sqrt 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2)]
    exact (div_le_one (by positivity : 0 < 2 * Real.sqrt 2)).mpr hx
  have he := walkPolynomial_chebyshev (x / (2 * Real.sqrt 2)) n
  rw [show 2 * Real.sqrt 2 * (x / (2 * Real.sqrt 2)) = x by field_simp] at he
  have hT := chebyshev_T_abs_le _ ht (n + 1)
  have hU := chebyshev_U_abs_le _ ht (n + 1)
  norm_num only [Nat.cast_add, Nat.cast_one] at hU
  rw [he, abs_mul, abs_of_pos (pow_pos hs _)]
  calc
    _ ≤ Real.sqrt 2 ^ (n + 1) *
        (|(T ℝ ((n + 1 : ℕ) : ℤ)).eval (x / (2 * Real.sqrt 2))| +
          (1 / 2 : ℝ) * |(U ℝ ((n + 1 : ℕ) : ℤ)).eval (x / (2 * Real.sqrt 2))|) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (pow_pos hs _))
      simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        (abs_add ((T ℝ ((n + 1 : ℕ) : ℤ)).eval (x / (2 * Real.sqrt 2)))
          ((1 / 2 : ℝ) * (U ℝ ((n + 1 : ℕ) : ℤ)).eval (x / (2 * Real.sqrt 2))))
    _ ≤ Real.sqrt 2 ^ (n + 1) * (1 + (1 / 2 : ℝ) * ((n : ℝ) + 2)) := by
      gcongr
      norm_num only [Nat.cast_add, Nat.cast_one]
      linarith [hU]
    _ = _ := by rw [walkPolynomial_boundary]; ring

/-- Above the central interval, the polynomial and its first difference stay nonnegative. -/
theorem walkPolynomial_monotone_above (x y : ℝ) (hx : 2 * Real.sqrt 2 ≤ x) (hxy : x ≤ y)
    (n : ℕ) : 0 ≤ walkPolynomial x (n + 1) ∧
      walkPolynomial x (n + 1) ≤ walkPolynomial y (n + 1) := by
  have hspos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv (k : ℕ) : 0 ≤ walkPolynomial x (k + 1) ∧
      walkPolynomial x (k + 1) ≤ walkPolynomial y (k + 1) ∧
      0 ≤ walkPolynomial x (k + 2) - Real.sqrt 2 * walkPolynomial x (k + 1) ∧
      walkPolynomial x (k + 2) - Real.sqrt 2 * walkPolynomial x (k + 1) ≤
        walkPolynomial y (k + 2) - Real.sqrt 2 * walkPolynomial y (k + 1) := by
    induction k with
    | zero =>
      norm_num only [Nat.reduceAdd, walkPolynomial]
      refine ⟨by linarith, hxy, ?_, ?_⟩
      · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + Real.sqrt 2 by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + y - Real.sqrt 2 by linarith)]
    | succ k ih =>
      obtain ⟨hp, hpq, hd, hdq⟩ := ih
      have hpx : 0 ≤ walkPolynomial x (k + 2) := by
        nlinarith [mul_nonneg (le_of_lt hspos) hp]
      have hpnext : walkPolynomial x (k + 2) ≤ walkPolynomial y (k + 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hpq (le_of_lt hspos)]
      have hdiff (z : ℝ) :
          walkPolynomial z (k + 3) - Real.sqrt 2 * walkPolynomial z (k + 2) =
            (z - 2 * Real.sqrt 2) * walkPolynomial z (k + 2) +
              Real.sqrt 2 * (walkPolynomial z (k + 2) - Real.sqrt 2 * walkPolynomial z (k + 1)) := by
        rw [walkPolynomial]
        nlinarith [congrArg (fun a : ℝ => a * walkPolynomial z (k + 1)) hs]
      refine ⟨hpx, hpnext, ?_, ?_⟩
      · rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega, hdiff]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx) hpx) (mul_nonneg (le_of_lt hspos) hd)
      · rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega, hdiff, hdiff]
        exact add_le_add (mul_le_mul (by linarith) hpnext hpx (by linarith))
          (mul_le_mul_of_nonneg_left hdq (le_of_lt hspos))
  exact ⟨(hinv n).1, (hinv n).2.1⟩

theorem abs_walkPolynomial_abs (x : ℝ) (n : ℕ) :
    |walkPolynomial |x| n| = |walkPolynomial x n| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, walkPolynomial_parity, abs_mul]
    simp

/-- The whole spectral interval is bounded by its positive endpoint. -/
theorem walkPolynomial_interval_bound (x y : ℝ) (hy : 2 * Real.sqrt 2 ≤ y) (hx : |x| ≤ y)
    (n : ℕ) : |walkPolynomial x (n + 1)| ≤ walkPolynomial y (n + 1) := by
  by_cases hc : |x| ≤ 2 * Real.sqrt 2
  · exact (walkPolynomial_central_bound x hc n).trans
      (walkPolynomial_monotone_above _ y le_rfl hy n).2
  · have hab : 2 * Real.sqrt 2 ≤ |x| := le_of_lt (lt_of_not_ge hc)
    rw [← abs_walkPolynomial_abs]
    rw [abs_of_nonneg (walkPolynomial_monotone_above |x| y hab hx n).1]
    exact (walkPolynomial_monotone_above |x| y hab hx n).2

theorem root_parameter_ge_boundary (b : ℝ) (hb : 0 < b) :
    2 * Real.sqrt 2 ≤ b + 2 / b := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : b * (2 / b) = 2 := by field_simp
  apply (mul_le_mul_left hb).mp
  nlinarith [sq_nonneg (b - Real.sqrt 2)]

/-- The low spectral bound includes both central boundary points and both interval endpoints. -/
theorem walkPolynomial_low_bound (x b : ℝ) (hb : 0 < b) (hb2 : 2 < b ^ 2) (hbmax : b ≤ 2)
    (hx : |x| ≤ b + 2 / b) (n : ℕ) :
    |walkPolynomial x (n + 1)| ≤ ((b ^ 2 - 1) / (b ^ 2 - 2)) * b ^ (n + 1) := by
  exact (walkPolynomial_interval_bound x _ (root_parameter_ge_boundary b hb) hx n).trans
    (walkPolynomial_real_bounds b hb hb2 hbmax n).2

theorem root_coefficient_antitone (b c : ℝ) (hb : 0 < b) (hb2 : 2 < b ^ 2) (hbc : b ≤ c) :
    (c ^ 2 - 1) / (c ^ 2 - 2) ≤ (b ^ 2 - 1) / (b ^ 2 - 2) := by
  have hsq : b ^ 2 ≤ c ^ 2 := by nlinarith
  apply (div_le_div_iff₀ (by linarith : 0 < c ^ 2 - 2) (by linarith : 0 < b ^ 2 - 2)).mpr
  nlinarith

theorem root_parameter_monotone (b c : ℝ) (hb : 0 < b) (hb2 : 2 ≤ b ^ 2) (hbc : b ≤ c) :
    b + 2 / b ≤ c + 2 / c := by
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hprod : 2 ≤ b * c := by nlinarith
  have he : (c + 2 / c) - (b + 2 / b) = (c - b) * (b * c - 2) / (b * c) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (c + 2 / c) - (b + 2 / b) := by
    rw [he]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hprod))
      (le_of_lt (mul_pos hb hc))
  linarith

/-- Absolute values handle the negative real-root interval with the same constants. -/
theorem walkPolynomial_abs_real_bounds (x b : ℝ) (hb : 0 < b) (hb2 : 2 < b ^ 2) (hbmax : b ≤ 2)
    (hx : |x| = b + 2 / b) (n : ℕ) :
    (3 / 2 : ℝ) * b ^ (n + 1) ≤ |walkPolynomial x (n + 1)| ∧
      |walkPolynomial x (n + 1)| ≤ ((b ^ 2 - 1) / (b ^ 2 - 2)) * b ^ (n + 1) := by
  have he := walkPolynomial_real_bounds b hb hb2 hbmax n
  rw [← abs_walkPolynomial_abs, hx, abs_of_nonneg (le_trans (by positivity) he.1)]
  exact he

theorem walkPolynomial_cutoff_high (x b c : ℝ) (hb : 0 < b) (hb2 : 2 < b ^ 2)
    (hbc : b ≤ c) (hcmax : c ≤ 2) (hx : |x| = c + 2 / c) (n : ℕ) :
    |walkPolynomial x (n + 1)| ≤ ((b ^ 2 - 1) / (b ^ 2 - 2)) * c ^ (n + 1) := by
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hc2 : 2 < c ^ 2 := by nlinarith
  exact (walkPolynomial_abs_real_bounds x c hc hc2 hcmax hx n).2.trans
    (mul_le_mul_of_nonneg_right (root_coefficient_antitone b c hb hb2 hbc) (by positivity))

theorem walkPolynomial_cutoff_low (x b c : ℝ) (hb : 0 < b) (hb2 : 2 < b ^ 2)
    (hbc : b ≤ c) (hcmax : c ≤ 2) (hx : |x| ≤ c + 2 / c) (n : ℕ) :
    |walkPolynomial x (n + 1)| ≤ ((b ^ 2 - 1) / (b ^ 2 - 2)) * c ^ (n + 1) := by
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hc2 : 2 < c ^ 2 := by nlinarith
  exact (walkPolynomial_low_bound x c hc hc2 hcmax hx n).trans
    (mul_le_mul_of_nonneg_right (root_coefficient_antitone b c hb hb2 hbc) (by positivity))

end ErdosGyarfas
