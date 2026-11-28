import ErdosGyarfas.Spectral

/-! Trace estimates use the real adjacency eigenbasis without diagonalizing the directed-edge matrix. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tracePolynomial_mulVec_of_eigen (A : Matrix V V ℝ) (a : ℝ) (v : V → ℝ)
    (hv : A *ᵥ v = a • v) (n : ℕ) :
    tracePolynomial A n *ᵥ v = tracePolynomial a n • v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePolynomial, Matrix.ofNat_mulVec]
  | one => exact hv
  | more n ih ih' =>
    rw [tracePolynomial, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ih', Matrix.mulVec_smul,
      hv, ← Matrix.mulVec_mulVec, ih, Matrix.ofNat_mulVec]
    ext u
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tracePolynomial]
    ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem tracePolynomial_spectral_trace (n : ℕ) :
    Matrix.trace (tracePolynomial (G.adjMatrix ℝ) n) =
      ∑ i : V, tracePolynomial (adjacencyEigenvalues G i) n := by
  have he := matrix_eq_spectral_decomposition G (tracePolynomial (G.adjMatrix ℝ) n)
    (fun i => tracePolynomial (adjacencyEigenvalues G i) n)
    (fun i => tracePolynomial_mulVec_of_eigen _ _ _ (adjacency_eigenvector G i) n)
  rw [he, Matrix.trace_mul_cycle, adjacencyEigenvectors_transpose_mul G, Matrix.one_mul,
    Matrix.trace_diagonal]

theorem cubic_trace_spectral_even (hc : G.IsRegularOfDegree 3) (k : ℕ) (hk : 0 < k) :
    Matrix.trace (nonbacktrackingMatrix G ^ (2 * k)) =
      (∑ i : V, tracePolynomial (adjacencyEigenvalues G i) (2 * k)) + Fintype.card V := by
  have he := cubic_trace_even_identity G hc (k - 1)
  rw [show k - 1 + 1 = k by omega, tracePolynomial_spectral_trace] at he
  exact he

theorem highSpectralTotal_nonneg (hc : G.IsRegularOfDegree 3) (b : ℝ) (q : ℕ) :
    0 ≤ highSpectralTotal G b q := by
  classical
  apply sum_nonneg
  intro i hi
  simp only [spectralHigh, mem_filter, mem_univ, true_and] at hi
  have hs := spectralRoot_spec _ hi.1 (cubic_adjacency_eigenvalues_abs_le G hc i)
  exact pow_nonneg (le_trans (Real.sqrt_nonneg 2) (le_of_lt hs.1)) q

theorem highSpectralTotal_ge_two_pow [Nonempty V] (hc : G.IsRegularOfDegree 3)
    (b : ℝ) (hb : b < 2) (q : ℕ) : (2 : ℝ) ^ q ≤ highSpectralTotal G b q := by
  classical
  obtain ⟨i, hi⟩ := cubic_exists_eigenvalue_three G hc
  have hroot : spectralRoot 3 = 2 := by norm_num [spectralRoot]
  have hmem : i ∈ spectralHigh G b := by
    simp only [spectralHigh, mem_filter, mem_univ, true_and, hi, hroot]
    refine ⟨?_, hb⟩
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  calc
    _ = spectralRoot (adjacencyEigenvalues G i) ^ q := by rw [hi, hroot]
    _ ≤ _ := by
      apply single_le_sum _ hmem
      intro j hj
      simp only [spectralHigh, mem_filter, mem_univ, true_and] at hj
      have hs := spectralRoot_spec _ hj.1 (cubic_adjacency_eigenvalues_abs_le G hc j)
      exact pow_nonneg (le_trans (Real.sqrt_nonneg 2) (le_of_lt hs.1)) q

theorem cubic_trace_high_lower (hc : G.IsRegularOfDegree 3) (b : ℝ) (k : ℕ) (hk : 0 < k) :
    highSpectralTotal G b (2 * k) - 2 * Fintype.card V * (2 : ℝ) ^ k ≤
      Matrix.trace (nonbacktrackingMatrix G ^ (2 * k)) := by
  classical
  have hpoint (i : V) :
      (if i ∈ spectralHigh G b then spectralRoot (adjacencyEigenvalues G i) ^ (2 * k) else 0) -
          2 * (2 : ℝ) ^ k ≤ tracePolynomial (adjacencyEigenvalues G i) (2 * k) := by
    by_cases hi : i ∈ spectralHigh G b
    · have him := hi
      simp only [spectralHigh, mem_filter, mem_univ, true_and] at him
      have hs := spectralRoot_spec _ him.1 (cubic_adjacency_eigenvalues_abs_le G hc i)
      have hrootpos : 0 < spectralRoot (adjacencyEigenvalues G i) :=
        lt_trans (Real.sqrt_pos.mpr (by norm_num)) hs.1
      have he : tracePolynomial (adjacencyEigenvalues G i) (2 * k) =
          spectralRoot (adjacencyEigenvalues G i) ^ (2 * k) +
            (2 / spectralRoot (adjacencyEigenvalues G i)) ^ (2 * k) := by
        rw [← tracePolynomial_abs_even, hs.2.2]
        exact tracePolynomial_root_sum _ _ (by field_simp) _
      rw [if_pos hi, he]
      have hγ : (0 : ℝ) ≤ 2 / spectralRoot (adjacencyEigenvalues G i) :=
        le_of_lt (div_pos (by norm_num) hrootpos)
      nlinarith [pow_nonneg hγ (2 * k),
        pow_pos (by norm_num : (0 : ℝ) < 2) k]
    · simpa only [hi, ↓reduceIte, zero_sub, neg_mul] using
        tracePolynomial_even_lower (adjacencyEigenvalues G i) k
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun i _ => hpoint i)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, highSpectralTotal,
    filter_mem_eq_inter, univ_inter] at hsum
  rw [cubic_trace_spectral_even G hc k hk]
  dsimp only [highSpectralTotal]
  nlinarith [show (0 : ℝ) ≤ Fintype.card V from Nat.cast_nonneg _]

end ErdosGyarfas
