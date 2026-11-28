import ErdosGyarfas.TracePolynomials
import ErdosGyarfas.WalkMatrices

/-! The even trace bound follows from incidence identities and a sum of squares. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_trace_pow_succ (hc : G.IsRegularOfDegree 3) (n : ℕ) :
    Matrix.trace (nonbacktrackingMatrix G ^ (n + 1)) =
      Matrix.trace (walkPolynomial (G.adjMatrix ℝ) (n + 1)) -
        Matrix.trace (nonbacktrackingMatrix G ^ n * reversalMatrix G) := by
  calc
    _ = Matrix.trace (nonbacktrackingMatrix G ^ n *
        ((headMatrix G).transpose * tailMatrix G - reversalMatrix G)) := by
      rw [← nonbacktrackingMatrix_eq, ← pow_succ]
    _ = Matrix.trace (tailMatrix G * nonbacktrackingMatrix G ^ n *
        (headMatrix G).transpose) -
        Matrix.trace (nonbacktrackingMatrix G ^ n * reversalMatrix G) := by
      rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    _ = _ := by rw [← cubic_walkPolynomial_matrix G hc n]

theorem nonbacktracking_mul_reversal :
    nonbacktrackingMatrix G * reversalMatrix G =
      (headMatrix G).transpose * headMatrix G - 1 := by
  rw [nonbacktrackingMatrix_eq, Matrix.sub_mul, Matrix.mul_assoc,
    tail_mul_reversal, reversalMatrix_sq]

theorem cubic_trace_pow_add_two (hc : G.IsRegularOfDegree 3) (n : ℕ) :
    Matrix.trace (nonbacktrackingMatrix G ^ (n + 2)) =
      Matrix.trace (walkPolynomial (G.adjMatrix ℝ) (n + 2)) -
        Matrix.trace (headMatrix G * nonbacktrackingMatrix G ^ n * (headMatrix G).transpose) +
        Matrix.trace (nonbacktrackingMatrix G ^ n) := by
  have hj : Matrix.trace (nonbacktrackingMatrix G ^ (n + 1) * reversalMatrix G) =
      Matrix.trace (headMatrix G * nonbacktrackingMatrix G ^ n * (headMatrix G).transpose) -
        Matrix.trace (nonbacktrackingMatrix G ^ n) := by
    rw [pow_succ, Matrix.mul_assoc, nonbacktracking_mul_reversal,
      Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  rw [show n + 2 = (n + 1) + 1 by omega, cubic_trace_pow_succ G hc (n + 1), hj]
  ring

theorem cubic_trace_pow_step (hc : G.IsRegularOfDegree 3) (n : ℕ) :
    Matrix.trace (nonbacktrackingMatrix G ^ (n + 3)) -
        Matrix.trace (nonbacktrackingMatrix G ^ (n + 1)) =
      Matrix.trace (walkPolynomial (G.adjMatrix ℝ) (n + 3)) -
        2 * Matrix.trace (walkPolynomial (G.adjMatrix ℝ) (n + 1)) := by
  have hh : headMatrix G * nonbacktrackingMatrix G ^ (n + 1) * (headMatrix G).transpose =
      (2 : ℝ) • walkPolynomial (G.adjMatrix ℝ) (n + 1) := by
    rw [pow_succ', ← Matrix.mul_assoc, cubic_head_mul_nonbacktracking G hc,
      Matrix.smul_mul, Matrix.smul_mul, ← cubic_walkPolynomial_matrix G hc n]
  rw [show n + 3 = (n + 1) + 2 by omega, cubic_trace_pow_add_two G hc (n + 1), hh,
    Matrix.trace_smul]
  simp only [smul_eq_mul]
  ring

omit [DecidableEq V] in
theorem cubic_dart_card (hc : G.IsRegularOfDegree 3) :
    Fintype.card G.Dart = 3 * Fintype.card V := by
  rw [G.dart_card_eq_sum_degrees]
  simp [hc.degree_eq, Nat.mul_comm]

theorem cubic_trace_adjacency_square (hc : G.IsRegularOfDegree 3) :
    Matrix.trace (G.adjMatrix ℝ ^ 2) = (3 : ℝ) * Fintype.card V := by
  simp [Matrix.trace, pow_two, G.adjMatrix_mul_self_apply_self, hc.degree_eq, mul_comm]

theorem cubic_trace_pow_two (hc : G.IsRegularOfDegree 3) :
    Matrix.trace (nonbacktrackingMatrix G ^ 2) = 0 := by
  have he := cubic_trace_pow_add_two G hc 0
  have hp : Matrix.trace (walkPolynomial (G.adjMatrix ℝ) 2) = 0 := by
    rw [walkPolynomial, Matrix.trace_sub, cubic_trace_adjacency_square G hc]
    rw [← Matrix.diagonal_ofNat 3, Matrix.trace_diagonal]
    simp [mul_comm]
  simpa [hp, cubic_head_mul_head_transpose G hc, cubic_dart_card G hc] using he

theorem cubic_trace_even_identity (hc : G.IsRegularOfDegree 3) (n : ℕ) :
    Matrix.trace (nonbacktrackingMatrix G ^ (2 * (n + 1))) =
      Matrix.trace (tracePolynomial (G.adjMatrix ℝ) (2 * (n + 1))) + Fintype.card V := by
  induction n with
  | zero =>
    norm_num only [Nat.zero_add, Nat.reduceMul, cubic_trace_pow_two G hc]
    have hq : tracePolynomial (G.adjMatrix ℝ) 2 = G.adjMatrix ℝ ^ 2 - (4 : Matrix V V ℝ) := by
      simp only [tracePolynomial]
      noncomm_ring
      norm_num [nsmul_eq_mul]
    rw [hq, Matrix.trace_sub, cubic_trace_adjacency_square G hc]
    rw [← Matrix.diagonal_ofNat 4, Matrix.trace_diagonal]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  | succ n ih =>
    have ht := cubic_trace_pow_step G hc (2 * n + 1)
    have hp := congrArg Matrix.trace (trace_walk_polynomial_step (G.adjMatrix ℝ) (2 * n + 1))
    simp only [Matrix.trace_sub] at hp
    have hs : Matrix.trace (2 * walkPolynomial (G.adjMatrix ℝ) (2 * n + 1 + 1)) =
        2 * Matrix.trace (walkPolynomial (G.adjMatrix ℝ) (2 * n + 1 + 1)) := by
      rw [two_mul, Matrix.trace_add]
      ring
    rw [hs] at hp
    have hidx : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    have hidx' : 2 * n + 1 + 3 = 2 * (n + 1 + 1) := by omega
    rw [hidx, hidx'] at ht hp
    linarith

theorem cubic_trace_odd_identity (hc : G.IsRegularOfDegree 3) (n : ℕ) :
    Matrix.trace (nonbacktrackingMatrix G ^ (2 * n + 1)) =
      Matrix.trace (tracePolynomial (G.adjMatrix ℝ) (2 * n + 1)) := by
  induction n with
  | zero =>
    simp [tracePolynomial, Matrix.trace, nonbacktrackingMatrix]
  | succ n ih =>
    have ht := cubic_trace_pow_step G hc (2 * n)
    have hp := congrArg Matrix.trace (trace_walk_polynomial_step (G.adjMatrix ℝ) (2 * n))
    simp only [Matrix.trace_sub] at hp
    have hs : Matrix.trace (2 * walkPolynomial (G.adjMatrix ℝ) (2 * n + 1)) =
        2 * Matrix.trace (walkPolynomial (G.adjMatrix ℝ) (2 * n + 1)) := by
      rw [two_mul, Matrix.trace_add]
      ring
    rw [hs] at hp
    have hidx : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    rw [hidx]
    linarith

theorem tracePolynomial_adjacency_transpose (n : ℕ) :
    (tracePolynomial (G.adjMatrix ℝ) n).transpose = tracePolynomial (G.adjMatrix ℝ) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePolynomial]
  | one => simp [tracePolynomial]
  | more n ih ih' =>
    rw [tracePolynomial, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, ih, ih']
    simp only [SimpleGraph.transpose_adjMatrix, Matrix.transpose_ofNat]
    rw [(tracePolynomial_commute (G.adjMatrix ℝ) (n + 1)).eq]
    simp [tracePolynomial, two_mul, mul_two]

theorem cubic_tracePolynomial_mulVec_one (hc : G.IsRegularOfDegree 3) (n : ℕ) :
    tracePolynomial (G.adjMatrix ℝ) n *ᵥ (fun _ => 1) = fun _ => (2 : ℝ) ^ n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [tracePolynomial, show (2 : Matrix V V ℝ) = 1 + 1 by norm_num, Matrix.add_mulVec]
    ext v
    simp
  | one =>
    ext v
    norm_num [tracePolynomial, hc.degree_eq]
  | more n ih ih' =>
    rw [tracePolynomial, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, two_mul, Matrix.add_mulVec,
      ih, ih']
    ext v
    change (G.adjMatrix ℝ *ᵥ (fun _ => 2 ^ (n + 1) + 1)) v -
      ((2 ^ n + 1) + (2 ^ n + 1)) = _
    simp only [SimpleGraph.adjMatrix_mulVec_apply, sum_const, card_univ, nsmul_eq_mul,
      SimpleGraph.card_neighborSet_eq_degree, hc.degree_eq, Nat.cast_ofNat, pow_succ]
    rw [G.card_neighborFinset_eq_degree, hc.degree_eq]
    ring

omit [DecidableRel G.Adj] in
/-- A symmetric matrix with constant row sum has a corresponding trace-square bound. -/
theorem row_sum_sq_le_trace_square [Nonempty V] (M : Matrix V V ℝ)
    (hs : M.transpose = M) (r : ℝ) (hr : ∀ u, ∑ v : V, M u v = r) :
    r ^ 2 ≤ Matrix.trace (M ^ 2) := by
  have htrace : Matrix.trace (M ^ 2) = ∑ u : V, ∑ v : V, M u v ^ 2 := by
    simp only [Matrix.trace, pow_two, Matrix.mul_apply, Matrix.diag]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    have he : M v u = M u v := congrArg (fun N : Matrix V V ℝ => N u v) hs
    rw [he]
  have hcs (u : V) : r ^ 2 ≤ (Fintype.card V : ℝ) * ∑ v : V, M u v ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, hr u] using
      (sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℝ)) (fun v => M u v))
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun u _ => hcs u)
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← htrace] at hsum
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  nlinarith

/-- A strict version of the lower bound used in the prescribed-length criterion. -/
theorem cubic_trace_even_lower [Nonempty V] (hc : G.IsRegularOfDegree 3) (k : ℕ) (hk : 0 < k) :
    (2 : ℝ) ^ (2 * k) - 2 * Fintype.card V * 2 ^ k <
      Matrix.trace (nonbacktrackingMatrix G ^ (2 * k)) := by
  have htr := cubic_trace_even_identity G hc (k - 1)
  rw [show k - 1 + 1 = k by omega] at htr
  have hs (u : V) : (∑ v : V, tracePolynomial (G.adjMatrix ℝ) k u v) = (2 : ℝ) ^ k + 1 := by
    have he := congrFun (cubic_tracePolynomial_mulVec_one G hc k) u
    simpa only [Matrix.mulVec, dotProduct, mul_one] using he
  have hsq := row_sum_sq_le_trace_square (tracePolynomial (G.adjMatrix ℝ) k)
    (tracePolynomial_adjacency_transpose G k) ((2 : ℝ) ^ k + 1) hs
  have htwo : (2 : Matrix V V ℝ) = (2 : ℝ) • 1 := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_ofNat]
  rw [tracePolynomial_double, Matrix.trace_sub, htwo, smul_pow, one_pow,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one] at htr
  simp only [smul_eq_mul] at htr
  have hpow : (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  rw [hpow]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  nlinarith

end ErdosGyarfas
