import ErdosGyarfas.NonbacktrackingMatrix
import ErdosGyarfas.Polynomials
import ErdosGyarfas.WalkCounting

/-! The walk-polynomial recurrence follows from the directed-edge incidence equations. -/

namespace ErdosGyarfas

open SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem tail_mul_nonbacktracking : tailMatrix G * nonbacktrackingMatrix G =
    G.adjMatrix ℝ * tailMatrix G - headMatrix G := by
  rw [nonbacktrackingMatrix_eq, Matrix.mul_sub, ← Matrix.mul_assoc,
    tail_mul_head_transpose, tail_mul_reversal]

theorem head_mul_nonbacktracking : headMatrix G * nonbacktrackingMatrix G =
    (Matrix.diagonal (fun v => (G.degree v : ℝ)) - 1) * tailMatrix G := by
  rw [nonbacktrackingMatrix_eq, Matrix.mul_sub, ← Matrix.mul_assoc,
    head_mul_head_transpose, head_mul_reversal, Matrix.sub_mul, Matrix.one_mul]

theorem cubic_head_mul_nonbacktracking (hc : G.IsRegularOfDegree 3) :
    headMatrix G * nonbacktrackingMatrix G = (2 : ℝ) • tailMatrix G := by
  rw [nonbacktrackingMatrix_eq, Matrix.mul_sub, ← Matrix.mul_assoc,
    cubic_head_mul_head_transpose G hc, head_mul_reversal, Matrix.smul_mul, Matrix.one_mul]
  module

theorem cubic_walk_matrix_recurrence (hc : G.IsRegularOfDegree 3) (n : ℕ) :
    tailMatrix G * nonbacktrackingMatrix G ^ (n + 2) * (headMatrix G).transpose =
      G.adjMatrix ℝ *
        (tailMatrix G * nonbacktrackingMatrix G ^ (n + 1) * (headMatrix G).transpose) -
      (2 : ℝ) • (tailMatrix G * nonbacktrackingMatrix G ^ n * (headMatrix G).transpose) := by
  have hh : headMatrix G * nonbacktrackingMatrix G ^ (n + 1) * (headMatrix G).transpose =
      (2 : ℝ) • (tailMatrix G * nonbacktrackingMatrix G ^ n * (headMatrix G).transpose) := by
    rw [pow_succ', ← Matrix.mul_assoc, cubic_head_mul_nonbacktracking G hc,
      Matrix.smul_mul, Matrix.smul_mul]
  calc
    _ = (tailMatrix G * nonbacktrackingMatrix G) *
        nonbacktrackingMatrix G ^ (n + 1) * (headMatrix G).transpose := by
      rw [pow_succ']
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [tail_mul_nonbacktracking, Matrix.sub_mul, Matrix.sub_mul, hh]
      simp only [Matrix.mul_assoc]

/-- A single matrix polynomial handles scalars and adjacency matrices. -/
theorem cubic_walkPolynomial_matrix (hc : G.IsRegularOfDegree 3) (n : ℕ) :
    walkPolynomial (G.adjMatrix ℝ) (n + 1) =
      tailMatrix G * nonbacktrackingMatrix G ^ n * (headMatrix G).transpose := by
  induction n using Nat.twoStepInduction with
  | zero => simp [walkPolynomial, tail_mul_head_transpose]
  | one =>
    simp only [walkPolynomial, pow_one]
    rw [tail_mul_nonbacktracking, Matrix.sub_mul, Matrix.mul_assoc,
      tail_mul_head_transpose, cubic_head_mul_head_transpose G hc]
    norm_num [pow_two]
    rw [Matrix.smul_one_eq_diagonal]
    exact (Matrix.diagonal_ofNat 3).symm
  | more n ih ih' =>
    change G.adjMatrix ℝ * walkPolynomial (G.adjMatrix ℝ) (n + 2) -
      2 * walkPolynomial (G.adjMatrix ℝ) (n + 1) = _
    rw [ih', ih, cubic_walk_matrix_recurrence G hc n]
    norm_num [two_mul, two_smul]

/-- The polynomial entries count the internally nonbacktracking graph walks. -/
theorem cubic_walkPolynomial_eq_card (hc : G.IsRegularOfDegree 3) (n : ℕ) (u v : V) :
    walkPolynomial (G.adjMatrix ℝ) n u v = (nonbacktrackingWalks G n u v).card := by
  classical
  cases n with
  | zero =>
    by_cases h : u = v
    · subst v
      simp [walkPolynomial, nonbacktrackingWalks, SimpleGraph.finsetWalkLength,
        Finset.filter_singleton, Nonbacktracking]
    · simp [walkPolynomial, nonbacktrackingWalks, SimpleGraph.finsetWalkLength,
        Matrix.one_apply, h]
  | succ n =>
    rw [cubic_walkPolynomial_matrix G hc, matrix_pow_eq_card_nonbacktrackingWalks]

theorem cubic_walkPolynomial_entry_nonneg (hc : G.IsRegularOfDegree 3) (n : ℕ) (u v : V) :
    0 ≤ walkPolynomial (G.adjMatrix ℝ) n u v := by
  rw [cubic_walkPolynomial_eq_card G hc]
  positivity

theorem walkPolynomial_adjacency_transpose (n : ℕ) :
    (walkPolynomial (G.adjMatrix ℝ) n).transpose = walkPolynomial (G.adjMatrix ℝ) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [walkPolynomial]
    | 1 => simp [walkPolynomial]
    | 2 => simp [walkPolynomial, pow_two]
    | n + 3 =>
      rw [walkPolynomial, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        ih (n + 2) (by omega), ih (n + 1) (by omega)]
      simp only [SimpleGraph.transpose_adjMatrix, Matrix.transpose_ofNat]
      rw [(walkPolynomial_commute (G.adjMatrix ℝ) (n + 2)).eq]
      simp [walkPolynomial, two_mul, mul_two]

end ErdosGyarfas
