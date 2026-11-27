import Mathlib.Tactic

/-! Cubic nonbacktracking walk polynomials. The length-two correction is three. -/

namespace ErdosGyarfas

def walkPolynomial {R : Type*} [Ring R] (x : R) : ℕ → R
  | 0 => 1
  | 1 => x
  | 2 => x ^ 2 - 3
  | n + 3 => x * walkPolynomial x (n + 2) - 2 * walkPolynomial x (n + 1)

theorem walkPolynomial_commute {R : Type*} [Ring R] (x : R) (n : ℕ) :
    Commute x (walkPolynomial x n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact Commute.one_right x
    | 1 => exact Commute.refl x
    | 2 => exact ((Commute.refl x).pow_right 2).sub_right (Nat.cast_commute 3 x).symm
    | n + 3 =>
      exact ((Commute.refl x).mul_right (ih (n + 2) (by omega))).sub_right
        ((Nat.cast_commute 2 x).symm.mul_right (ih (n + 1) (by omega)))

theorem walkPolynomial_at_three (n : ℕ) :
    walkPolynomial (3 : ℝ) (n + 1) = 3 * 2 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [walkPolynomial]
  | one => norm_num [walkPolynomial]
  | more n ih ih' =>
    change 3 * walkPolynomial 3 (n + 2) - 2 * walkPolynomial 3 (n + 1) = _
    rw [ih, ih', pow_succ, pow_succ]
    ring

theorem walkPolynomial_parity (x : ℝ) (n : ℕ) :
    walkPolynomial (-x) n = (-1) ^ n * walkPolynomial x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [walkPolynomial]
    | 1 => simp [walkPolynomial]
    | 2 => simp [walkPolynomial]
    | n + 3 =>
      rw [walkPolynomial, walkPolynomial, ih (n + 2) (by omega), ih (n + 1) (by omega)]
      simp only [pow_succ]
      ring

theorem walkPolynomial_real_roots (β : ℝ) (hβ : β ≠ 0) (hβ2 : β ^ 2 ≠ 2) (n : ℕ) :
    walkPolynomial (β + 2 / β) (n + 1) =
      ((β ^ 2 - 1) / (β ^ 2 - 2)) * β ^ (n + 1) -
      ((4 - β ^ 2) / (2 * (β ^ 2 - 2))) * (2 / β) ^ (n + 1) := by
  have hd : β ^ 2 - 2 ≠ 0 := sub_ne_zero.mpr hβ2
  induction n using Nat.twoStepInduction with
  | zero => dsimp [walkPolynomial]; field_simp [hβ, hd]; ring
  | one => dsimp [walkPolynomial]; field_simp [hβ, hd]; ring
  | more n ih ih' =>
    change (β + 2 / β) * walkPolynomial (β + 2 / β) (n + 2) -
      2 * walkPolynomial (β + 2 / β) (n + 1) = _
    rw [ih, ih']
    have step (a b A B : ℝ) (hab : a * b = 2) :
        (a + b) * (A * a ^ (n + 2) - B * b ^ (n + 2)) -
          2 * (A * a ^ (n + 1) - B * b ^ (n + 1)) =
        A * a ^ (n + 3) - B * b ^ (n + 3) := by
      rw [← hab]
      ring
    exact step _ _ _ _ (by field_simp)

/-- Both inequalities include the endpoint `β = 2`. -/
theorem walkPolynomial_real_bounds (β : ℝ) (hβ : 0 < β) (hβ2 : 2 < β ^ 2)
    (hβmax : β ≤ 2) (n : ℕ) :
    (3 / 2 : ℝ) * β ^ (n + 1) ≤ walkPolynomial (β + 2 / β) (n + 1) ∧
    walkPolynomial (β + 2 / β) (n + 1) ≤
      ((β ^ 2 - 1) / (β ^ 2 - 2)) * β ^ (n + 1) := by
  rw [walkPolynomial_real_roots β (ne_of_gt hβ) (ne_of_gt hβ2)]
  have hd : 0 < β ^ 2 - 2 := by linarith
  have hB : 0 ≤ (4 - β ^ 2) / (2 * (β ^ 2 - 2)) := by
    apply div_nonneg _ (le_of_lt (mul_pos (by norm_num) hd))
    nlinarith
  have hγ : 0 ≤ 2 / β := le_of_lt (div_pos (by norm_num) hβ)
  have hγβ : 2 / β ≤ β := (div_le_iff₀ hβ).mpr (by nlinarith)
  have hp := pow_le_pow_left₀ hγ hγβ (n + 1)
  have hAB : (β ^ 2 - 1) / (β ^ 2 - 2) -
      (4 - β ^ 2) / (2 * (β ^ 2 - 2)) = (3 / 2 : ℝ) := by
    field_simp
    ring
  constructor
  · rw [← hAB, sub_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hp hB) _
  · exact sub_le_self _ (mul_nonneg hB (pow_nonneg hγ _))

end ErdosGyarfas
