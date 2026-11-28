import ErdosGyarfas.Polynomials
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Notation

/-! Power sums for the roots of `z² - xz + 2`, including repeated roots. -/

namespace ErdosGyarfas

def tracePolynomial {R : Type*} [Ring R] (x : R) : ℕ → R
  | 0 => 2
  | 1 => x
  | n + 2 => x * tracePolynomial x (n + 1) - 2 * tracePolynomial x n

theorem tracePolynomial_commute {R : Type*} [Ring R] (x : R) (n : ℕ) :
    Commute x (tracePolynomial x n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact (Nat.cast_commute 2 x).symm
  | one => exact Commute.refl x
  | more n ih ih' =>
    exact ((Commute.refl x).mul_right ih').sub_right
      ((Nat.cast_commute 2 x).symm.mul_right ih)

theorem map_tracePolynomial {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (x : R) (n : ℕ) : f (tracePolynomial x n) = tracePolynomial (f x) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact map_ofNat f 2
  | one => rfl
  | more n ih ih' => simp only [tracePolynomial, map_sub, map_mul, map_ofNat, ih, ih']

private def rootCompanion {R : Type*} [CommRing R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![x, -2; 1, 0]

private theorem rootCompanion_square {R : Type*} [CommRing R] (x : R) :
    rootCompanion x ^ 2 = x • rootCompanion x - (2 : R) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rootCompanion, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

private theorem tracePolynomial_eq_companion_trace {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    tracePolynomial x n = Matrix.trace (rootCompanion x ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePolynomial, Matrix.trace, Fin.sum_univ_two]
  | one => simp [tracePolynomial, Matrix.trace, rootCompanion, Fin.sum_univ_two]
  | more n ih ih' =>
    conv_rhs => rw [show n + 2 = 2 + n by omega, pow_add, rootCompanion_square,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
    rw [← pow_succ']
    simp only [tracePolynomial, ih, ih', smul_eq_mul]

private theorem trace_square_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (M ^ 2) = Matrix.trace M ^ 2 - 2 * M.det := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pow_two, Matrix.det_fin_two]
  ring

private theorem tracePolynomial_double_comm {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    tracePolynomial x (2 * n) = tracePolynomial x n ^ 2 - 2 * (2 : R) ^ n := by
  have hd : (rootCompanion x).det = 2 := by simp [rootCompanion, Matrix.det_fin_two]
  rw [tracePolynomial_eq_companion_trace, mul_comm 2 n, pow_mul, trace_square_two,
    ← tracePolynomial_eq_companion_trace, Matrix.det_pow, hd]

/-- The doubling identity also holds when `x` is a matrix. -/
theorem tracePolynomial_double {R : Type*} [Ring R] (x : R) (n : ℕ) :
    tracePolynomial x (2 * n) = tracePolynomial x n ^ 2 - 2 * (2 : R) ^ n := by
  let f : Polynomial ℤ →+* R := (Polynomial.aeval x).toRingHom
  have hf : f Polynomial.X = x := Polynomial.aeval_X x
  have he := congrArg f (tracePolynomial_double_comm (Polynomial.X : Polynomial ℤ) n)
  simpa only [map_sub, map_mul, map_pow, map_ofNat, map_tracePolynomial, hf] using he

theorem tracePolynomial_at_three (n : ℕ) :
    tracePolynomial (3 : ℝ) n = 2 ^ n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tracePolynomial]
  | one => norm_num [tracePolynomial]
  | more n ih ih' => rw [tracePolynomial, ih, ih', pow_succ, pow_succ]; ring

theorem tracePolynomial_parity (x : ℝ) (n : ℕ) :
    tracePolynomial (-x) n = (-1) ^ n * tracePolynomial x n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tracePolynomial]
  | one => simp [tracePolynomial]
  | more n ih ih' =>
    rw [tracePolynomial, tracePolynomial, ih, ih']
    simp only [pow_succ]
    ring

theorem tracePolynomial_abs_even (x : ℝ) (k : ℕ) :
    tracePolynomial |x| (2 * k) = tracePolynomial x (2 * k) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, tracePolynomial_parity]
    simp [pow_mul]

/-- The root-power formula includes coincident roots. -/
theorem tracePolynomial_root_sum {R : Type*} [CommRing R] (a b : R) (hab : a * b = 2) (n : ℕ) :
    tracePolynomial (a + b) n = a ^ n + b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePolynomial]; ring
  | one => simp [tracePolynomial]
  | more n ih ih' => rw [tracePolynomial, ih, ih', ← hab]; ring

/-- This lower bound holds for every real parameter. -/
theorem tracePolynomial_even_lower (x : ℝ) (n : ℕ) :
    -2 * (2 : ℝ) ^ n ≤ tracePolynomial x (2 * n) := by
  rw [tracePolynomial_double]
  nlinarith [sq_nonneg (tracePolynomial x n)]

theorem trace_walk_polynomial_step {R : Type*} [Ring R] (x : R) (n : ℕ) :
    tracePolynomial x (n + 3) - tracePolynomial x (n + 1) =
      walkPolynomial x (n + 3) - 2 * walkPolynomial x (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [tracePolynomial, walkPolynomial]; noncomm_ring
  | one =>
    simp only [tracePolynomial, walkPolynomial]
    noncomm_ring
    norm_num [nsmul_eq_mul]
  | more n ih ih' =>
    have hq : tracePolynomial x (n + 5) - tracePolynomial x (n + 3) =
        x * (tracePolynomial x (n + 4) - tracePolynomial x (n + 2)) -
          2 * (tracePolynomial x (n + 3) - tracePolynomial x (n + 1)) := by
      simp only [tracePolynomial]
      noncomm_ring
    have hp : walkPolynomial x (n + 5) - 2 * walkPolynomial x (n + 3) =
        x * (walkPolynomial x (n + 4) - 2 * walkPolynomial x (n + 2)) -
          2 * (walkPolynomial x (n + 3) - 2 * walkPolynomial x (n + 1)) := by
      simp only [walkPolynomial]
      noncomm_ring
    rw [show n + 2 + 3 = n + 5 by omega, show n + 2 + 1 = n + 3 by omega,
      hq, hp, ih, show n + 4 = (n + 1) + 3 by omega, ih']

end ErdosGyarfas
