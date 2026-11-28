import ErdosGyarfas.NonbacktrackingSpectrum
import ErdosGyarfas.SpectralTrace

/-! Every power of the cubic directed-edge matrix has the expected spectral trace. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset Polynomial

/-- Both roots are retained, even when the discriminant is zero. -/
theorem quadratic_root_power_sum (a : ℂ) (q : ℕ) :
    ((nonbacktrackingQuadratic a).roots.map (fun z => z ^ q)).sum = tracePolynomial a q := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 8) (by decide : 0 < 2)
  let r := (a + d) / 2
  let s := (a - d) / 2
  have hrs : r + s = a := by dsimp [r, s]; ring
  have hprod : r * s = 2 := by
    dsimp [r, s]
    linear_combination -hd / 4
  have hfactor : nonbacktrackingQuadratic a = (X - C r) * (X - C s) := by
    rw [← hrs]
    simp only [nonbacktrackingQuadratic, map_add]
    have he : C r * C s = (C 2 : ℂ[X]) := by rw [← map_mul, hprod]
    linear_combination -he
  rw [hfactor, roots_mul (by rw [← hfactor]; exact nonbacktrackingQuadratic_ne_zero a),
    roots_X_sub_C, roots_X_sub_C]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
  rw [← tracePolynomial_root_sum r s hprod, hrs]

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The exceptional roots contribute zero at odd powers and the order at even powers. -/
theorem cubic_trace_spectral_all (hc : G.IsRegularOfDegree 3) (q : ℕ) :
    Matrix.trace (nonbacktrackingMatrix G ^ q) =
      (∑ i : V, tracePolynomial (adjacencyEigenvalues G i) q) +
        (Fintype.card V / 2 : ℕ) * (1 + (-1 : ℝ) ^ q) := by
  have hn : 2 * (Fintype.card V / 2) = Fintype.card V := by
    obtain ⟨k, hk⟩ := cubic_even_order G hc
    omega
  rcases q with _ | q
  · simp only [pow_zero, Matrix.trace_one, tracePolynomial, sum_const, card_univ,
      nsmul_eq_mul]
    rw [cubic_dart_card G hc]
    have hnR : (2 : ℝ) * (Fintype.card V / 2 : ℕ) = Fintype.card V := by exact_mod_cast hn
    push_cast
    linarith
  · rcases Nat.even_or_odd (q + 1) with he | ho
    · obtain ⟨k, hk⟩ := he
      have hq : q + 1 = 2 * k := by omega
      have hkpos : 0 < k := by omega
      rw [hq, cubic_trace_spectral_even G hc k hkpos, pow_mul]
      norm_num only [neg_one_sq, one_pow]
      exact congrArg ((∑ i : V, tracePolynomial (adjacencyEigenvalues G i) (2 * k)) + ·)
        (by exact_mod_cast (by omega : Fintype.card V = Fintype.card V / 2 * 2))
    · obtain ⟨k, hk⟩ := ho
      rw [hk, cubic_trace_odd_identity G hc k, tracePolynomial_spectral_trace]
      simp [pow_add, pow_mul]

/-- The characteristic roots occur with their algebraic multiplicities at every power. -/
theorem cubic_trace_eq_sum_eigenvalue_powers (hc : G.IsRegularOfDegree 3) (q : ℕ) :
    ((Matrix.trace (nonbacktrackingMatrix G ^ q) : ℝ) : ℂ) =
      (((nonbacktrackingMatrix G).map Complex.ofReal).charpoly.roots.map (fun z => z ^ q)).sum := by
  rw [cubic_nonbacktracking_eigenvalues G hc, cubic_trace_spectral_all G hc q]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, one_pow, Multiset.map_bind,
    Multiset.sum_bind, quadratic_root_power_sum, Finset.sum, nsmul_eq_mul]
  push_cast
  have hs : ((∑ i : V, tracePolynomial (adjacencyEigenvalues G i) q : ℝ) : ℂ) =
      ∑ i : V, tracePolynomial (adjacencyEigenvalues G i : ℂ) q := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl (fun i _ => map_tracePolynomial Complex.ofRealHom _ q)
  change ((∑ i : V, tracePolynomial (adjacencyEigenvalues G i) q : ℝ) : ℂ) +
      (Fintype.card V / 2 : ℕ) * (1 + (-1 : ℂ) ^ q) =
      (Fintype.card V / 2 : ℕ) * (1 : ℂ) + (Fintype.card V / 2 : ℕ) * (-1 : ℂ) ^ q +
        ∑ i : V, tracePolynomial (adjacencyEigenvalues G i : ℂ) q
  rw [hs]
  ring

end ErdosGyarfas
