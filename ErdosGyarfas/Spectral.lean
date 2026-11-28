import ErdosGyarfas.PolynomialBounds
import ErdosGyarfas.WalkBounds
import ErdosGyarfas.TraceBounds
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! Adjacency eigenvectors give the local spectral weights used in the interval proof. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem walkPolynomial_mulVec_of_eigen (A : Matrix V V ℝ) (a : ℝ) (v : V → ℝ)
    (hv : A *ᵥ v = a • v) (n : ℕ) :
    walkPolynomial A n *ᵥ v = walkPolynomial a n • v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [walkPolynomial]
    | 1 => exact hv
    | 2 =>
      rw [walkPolynomial, Matrix.sub_mulVec, pow_two, ← Matrix.mulVec_mulVec,
        hv, Matrix.mulVec_smul, hv, Matrix.ofNat_mulVec]
      ext u
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, walkPolynomial]
      ring
    | n + 3 =>
      rw [walkPolynomial, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ih (n + 2) (by omega), Matrix.mulVec_smul, hv, ← Matrix.mulVec_mulVec,
        ih (n + 1) (by omega), Matrix.ofNat_mulVec]
      ext u
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, walkPolynomial]
      ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem adjacency_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    G.transpose_adjMatrix (α := ℝ)

noncomputable def adjacencyEigenvalues : V → ℝ := (adjacency_isHermitian G).eigenvalues

noncomputable def adjacencyEigenvectors : Matrix V V ℝ :=
  (adjacency_isHermitian G).eigenvectorUnitary

theorem adjacencyEigenvectors_transpose_mul :
    (adjacencyEigenvectors G).transpose * adjacencyEigenvectors G = 1 := by
  simpa only [adjacencyEigenvectors, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    unitary.coe_star_mul_self (adjacency_isHermitian G).eigenvectorUnitary

theorem adjacencyEigenvectors_mul_transpose :
    adjacencyEigenvectors G * (adjacencyEigenvectors G).transpose = 1 := by
  simpa only [adjacencyEigenvectors, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    unitary.coe_mul_star_self (adjacency_isHermitian G).eigenvectorUnitary

theorem adjacency_eigenvector (i : V) :
    G.adjMatrix ℝ *ᵥ (fun u => adjacencyEigenvectors G u i) =
      adjacencyEigenvalues G i • (fun u => adjacencyEigenvectors G u i) :=
  (adjacency_isHermitian G).mulVec_eigenvectorBasis i

noncomputable def spectralWeight (u i : V) : ℝ := adjacencyEigenvectors G u i ^ 2

theorem spectralWeight_nonneg (u i : V) : 0 ≤ spectralWeight G u i := sq_nonneg _

theorem sum_spectralWeight (u : V) : ∑ i : V, spectralWeight G u i = 1 := by
  have he := congrArg (fun M : Matrix V V ℝ => M u u) (adjacencyEigenvectors_mul_transpose G)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, spectralWeight,
    pow_two] using he

theorem sum_vertex_spectralWeight (i : V) : ∑ u : V, spectralWeight G u i = 1 := by
  have he := congrArg (fun M : Matrix V V ℝ => M i i) (adjacencyEigenvectors_transpose_mul G)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, spectralWeight,
    pow_two] using he

theorem matrix_eq_spectral_decomposition (M : Matrix V V ℝ) (f : V → ℝ)
    (hf : ∀ i, M *ᵥ (fun u => adjacencyEigenvectors G u i) =
      f i • (fun u => adjacencyEigenvectors G u i)) :
    M = adjacencyEigenvectors G * diagonal f * (adjacencyEigenvectors G).transpose := by
  have he : M * adjacencyEigenvectors G = adjacencyEigenvectors G * diagonal f := by
    ext u i
    have hv := congrFun (hf i) u
    rw [Matrix.mul_diagonal]
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      mul_comm] using hv
  rw [← he, Matrix.mul_assoc, adjacencyEigenvectors_mul_transpose G, Matrix.mul_one]

/-- The native graph walk polynomial has its scalar eigenvalues on the diagonal. -/
theorem walkPolynomial_spectral_decomposition (n : ℕ) :
    walkPolynomial (G.adjMatrix ℝ) n =
      adjacencyEigenvectors G * diagonal (fun i => walkPolynomial (adjacencyEigenvalues G i) n) *
        (adjacencyEigenvectors G).transpose := by
  apply matrix_eq_spectral_decomposition
  intro i
  exact walkPolynomial_mulVec_of_eigen _ _ _ (adjacency_eigenvector G i) n

theorem walkPolynomial_spectral_diagonal (n : ℕ) (u : V) :
    walkPolynomial (G.adjMatrix ℝ) n u u =
      ∑ i : V, spectralWeight G u i * walkPolynomial (adjacencyEigenvalues G i) n := by
  rw [walkPolynomial_spectral_decomposition, Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, spectralWeight]
  ring

theorem cubic_return_spectral (hc : G.IsRegularOfDegree 3) (n : ℕ) (u : V) :
    ((nonbacktrackingWalks G n u u).card : ℝ) =
      ∑ i : V, spectralWeight G u i * walkPolynomial (adjacencyEigenvalues G i) n := by
  rw [← cubic_walkPolynomial_eq_card G hc, walkPolynomial_spectral_diagonal]

theorem walkPolynomial_square_spectral_diagonal (n : ℕ) (u : V) :
    (walkPolynomial (G.adjMatrix ℝ) n ^ 2) u u =
      ∑ i : V, spectralWeight G u i * walkPolynomial (adjacencyEigenvalues G i) n ^ 2 := by
  have he := matrix_eq_spectral_decomposition G (walkPolynomial (G.adjMatrix ℝ) n ^ 2)
    (fun i => walkPolynomial (adjacencyEigenvalues G i) n ^ 2) (by
      intro i
      have hv := walkPolynomial_mulVec_of_eigen _ _ _ (adjacency_eigenvector G i) n
      rw [pow_two, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
      simp only [pow_two])
  rw [he, Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, spectralWeight]
  ring

theorem cubic_spectral_moment (hc : G.IsRegularOfDegree 3) (h : ℕ) (u : V)
    (hpos : 0 < h) (hshort : 2 * h < G.girth) :
    (∑ i : V, spectralWeight G u i * walkPolynomial (adjacencyEigenvalues G i) h ^ 2) =
      3 * (2 : ℝ) ^ (h - 1) := by
  rw [← walkPolynomial_square_spectral_diagonal, cubic_girth_moment G hc h u hpos hshort]

omit [DecidableEq V] in
theorem cubic_eigenfunction_abs_le (hc : G.IsRegularOfDegree 3) (a : ℝ) (φ : V → ℝ)
    (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ) (hφ : φ ≠ 0) : |a| ≤ 3 := by
  classical
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hφ
  have hw0 : φ w ≠ 0 := by simpa only [Pi.zero_apply] using hw
  obtain ⟨u, _, hmax⟩ := exists_max_image (univ : Finset V)
    (fun v => |φ v|) ⟨w, mem_univ w⟩
  have hpos : 0 < |φ u| := (abs_pos.mpr hw0).trans_le (hmax w (mem_univ w))
  have he := congrFun heigen u
  have hbound : |a| * |φ u| ≤ 3 * |φ u| := by
    rw [← abs_mul]
    change |(a • φ) u| ≤ _
    rw [← he, SimpleGraph.adjMatrix_mulVec_apply]
    calc
      _ ≤ ∑ v ∈ G.neighborFinset u, |φ v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ G.neighborFinset u, |φ u| := sum_le_sum fun v _ => hmax v (mem_univ v)
      _ = _ := by simp [G.card_neighborFinset_eq_degree, hc.degree_eq]
  exact (mul_le_mul_right hpos).mp hbound

theorem cubic_adjacency_eigenvalues_abs_le (hc : G.IsRegularOfDegree 3) (i : V) :
    |adjacencyEigenvalues G i| ≤ 3 := by
  apply cubic_eigenfunction_abs_le G hc (adjacencyEigenvalues G i)
    (fun u => adjacencyEigenvectors G u i) (adjacency_eigenvector G i)
  intro hz
  have hzero (u : V) : adjacencyEigenvectors G u i = 0 := congrFun hz u
  have he := sum_vertex_spectralWeight G i
  simp only [spectralWeight, hzero, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at he
  norm_num at he

theorem cubic_exists_eigenvalue_three [Nonempty V] (hc : G.IsRegularOfDegree 3) :
    ∃ i, adjacencyEigenvalues G i = 3 := by
  classical
  let v := (adjacencyEigenvectors G).transpose *ᵥ (fun _ : V => (1 : ℝ))
  have hne : v ≠ 0 := by
    intro hn
    have he := congrArg (fun w : V → ℝ => adjacencyEigenvectors G *ᵥ w) hn
    dsimp only [v] at he
    rw [Matrix.mulVec_mulVec, adjacencyEigenvectors_mul_transpose G, Matrix.one_mulVec,
      Matrix.mulVec_zero] at he
    have he' := congrFun he (Classical.choice ‹Nonempty V›)
    norm_num at he'
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hA := walkPolynomial_spectral_decomposition G 1
  simp only [walkPolynomial] at hA
  have hleft : (adjacencyEigenvectors G).transpose * G.adjMatrix ℝ =
      diagonal (adjacencyEigenvalues G) * (adjacencyEigenvectors G).transpose := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adjacencyEigenvectors_transpose_mul G,
      Matrix.one_mul]
  have hones : G.adjMatrix ℝ *ᵥ (fun _ : V => (1 : ℝ)) =
      (3 : ℝ) • (fun _ : V => (1 : ℝ)) := by
    ext u
    simp [hc.degree_eq]
  have he := congrArg (fun w : V → ℝ => (adjacencyEigenvectors G).transpose *ᵥ w) hones
  dsimp only at he
  rw [Matrix.mulVec_mulVec, hleft, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at he
  have he' := congrFun he i
  change (diagonal (adjacencyEigenvalues G) *ᵥ v) i = (3 : ℝ) * v i at he'
  rw [Matrix.mulVec_diagonal] at he'
  exact ⟨i, mul_right_cancel₀ hi he'⟩

noncomputable def spectralRoot (x : ℝ) : ℝ := (|x| + Real.sqrt (x ^ 2 - 8)) / 2

theorem spectralRoot_nonneg (x : ℝ) : 0 ≤ spectralRoot x := by
  dsimp only [spectralRoot]
  positivity

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem spectralRoot_spec (x : ℝ) (hx : 2 * Real.sqrt 2 < |x|) (hmax : |x| ≤ 3) :
    Real.sqrt 2 < spectralRoot x ∧ spectralRoot x ≤ 2 ∧
      |x| = spectralRoot x + 2 / spectralRoot x := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdis : 0 < x ^ 2 - 8 := by nlinarith [sq_abs x]
  have hd : Real.sqrt (x ^ 2 - 8) ^ 2 = x ^ 2 - 8 := Real.sq_sqrt (le_of_lt hdis)
  have hdnonneg := Real.sqrt_nonneg (x ^ 2 - 8)
  have hroot : Real.sqrt 2 < spectralRoot x := by dsimp [spectralRoot]; linarith
  have hrootpos : 0 < spectralRoot x := lt_trans hspos hroot
  have hdmax : Real.sqrt (x ^ 2 - 8) ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  refine ⟨hroot, by dsimp [spectralRoot]; linarith, ?_⟩
  have hquad : spectralRoot x ^ 2 - |x| * spectralRoot x + 2 = 0 := by
    dsimp [spectralRoot]
    nlinarith [sq_abs x]
  calc
    |x| = (spectralRoot x ^ 2 + 2) / spectralRoot x :=
      (eq_div_iff (ne_of_gt hrootpos)).mpr (by nlinarith)
    _ = _ := by field_simp; ring

noncomputable def spectralHigh (b : ℝ) : Finset V := by
  classical
  exact univ.filter fun i => 2 * Real.sqrt 2 < |adjacencyEigenvalues G i| ∧
    b < spectralRoot (adjacencyEigenvalues G i)

noncomputable def highSpectralSum (b : ℝ) (r : ℕ) (u : V) : ℝ :=
  ∑ i ∈ spectralHigh G b, spectralWeight G u i * spectralRoot (adjacencyEigenvalues G i) ^ r

noncomputable def highSpectralTotal (b : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ spectralHigh G b, spectralRoot (adjacencyEigenvalues G i) ^ r

theorem spectralHigh_subset {b c : ℝ} (hbc : b ≤ c) : spectralHigh G c ⊆ spectralHigh G b := by
  classical
  intro i hi
  simp only [spectralHigh, mem_filter, mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt hbc hi.2⟩

theorem cubic_low_eigenvalue (hc : G.IsRegularOfDegree 3) (b : ℝ) (hb : 0 < b)
    (i : V) (hi : i ∉ spectralHigh G b) : |adjacencyEigenvalues G i| ≤ b + 2 / b := by
  classical
  by_cases hcentral : |adjacencyEigenvalues G i| ≤ 2 * Real.sqrt 2
  · exact hcentral.trans (root_parameter_ge_boundary b hb)
  have hout : 2 * Real.sqrt 2 < |adjacencyEigenvalues G i| := lt_of_not_ge hcentral
  have hs := spectralRoot_spec _ hout (cubic_adjacency_eigenvalues_abs_le G hc i)
  have hrootpos : 0 < spectralRoot (adjacencyEigenvalues G i) :=
    lt_trans (Real.sqrt_pos.mpr (by norm_num)) hs.1
  have hroot2 : 2 ≤ spectralRoot (adjacencyEigenvalues G i) ^ 2 := by
    nlinarith [hs.1, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrootb : spectralRoot (adjacencyEigenvalues G i) ≤ b := by
    simpa only [spectralHigh, mem_filter, mem_univ, true_and, hout, true_and, not_lt] using hi
  rw [hs.2.2]
  exact root_parameter_monotone _ b hrootpos hroot2 hrootb

theorem cubic_return_spectral_bound (hc : G.IsRegularOfDegree 3) (b : ℝ) (hb : 0 < b)
    (hb2 : 2 < b ^ 2) (hbmax : b ≤ 2) (r : ℕ) (hr : 0 < r) (u : V) :
    ((nonbacktrackingWalks G r u u).card : ℝ) ≤
      ((b ^ 2 - 1) / (b ^ 2 - 2)) * highSpectralSum G b r u +
        ((b ^ 2 - 1) / (b ^ 2 - 2)) * b ^ r := by
  classical
  let C := (b ^ 2 - 1) / (b ^ 2 - 2)
  have hC : 0 ≤ C := div_nonneg (by linarith) (by linarith)
  have hpoint (i : V) : walkPolynomial (adjacencyEigenvalues G i) r ≤
      C * ((if i ∈ spectralHigh G b then spectralRoot (adjacencyEigenvalues G i) ^ r else 0) + b ^ r) := by
    by_cases hi : i ∈ spectralHigh G b
    · have him := hi
      simp only [spectralHigh, mem_filter, mem_univ, true_and] at him
      have hs := spectralRoot_spec _ him.1 (cubic_adjacency_eigenvalues_abs_le G hc i)
      have hbound := walkPolynomial_cutoff_high _ b _ hb hb2 (le_of_lt him.2) hs.2.1 hs.2.2 (r - 1)
      rw [show r - 1 + 1 = r by omega] at hbound
      simp only [hi, ↓reduceIte]
      exact (le_abs_self _).trans (hbound.trans (by dsimp [C]; nlinarith [mul_nonneg hC (pow_nonneg (le_of_lt hb) r)]))
    · have hbound := walkPolynomial_low_bound _ b hb hb2 hbmax (cubic_low_eigenvalue G hc b hb i hi) (r - 1)
      rw [show r - 1 + 1 = r by omega] at hbound
      simpa only [hi, ↓reduceIte, zero_add] using (le_abs_self _).trans hbound
  rw [cubic_return_spectral G hc]
  calc
    _ ≤ ∑ i : V, spectralWeight G u i *
        (C * ((if i ∈ spectralHigh G b then spectralRoot (adjacencyEigenvalues G i) ^ r else 0) + b ^ r)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (spectralWeight_nonneg G u i)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_left_comm (spectralWeight G u _) C,
        ← mul_sum, ← sum_mul, sum_spectralWeight, one_mul, highSpectralSum,
        mul_ite, mul_zero, sum_ite_mem, mem_univ, true_and, filter_mem_eq_inter, inter_univ, univ_inter]
      rfl

theorem cubic_weighted_spectral_moment_le_square (hc : G.IsRegularOfDegree 3) (b : ℝ) (h : ℕ)
    (u : V) (hpos : 0 < h) :
    (∑ i ∈ spectralHigh G b, spectralWeight G u i * spectralRoot (adjacencyEigenvalues G i) ^ (2 * h)) ≤
      (4 / 9 : ℝ) * (walkPolynomial (G.adjMatrix ℝ) h ^ 2) u u := by
  classical
  have hpoint (i : V) (hi : i ∈ spectralHigh G b) :
      spectralRoot (adjacencyEigenvalues G i) ^ (2 * h) ≤
        (4 / 9 : ℝ) * walkPolynomial (adjacencyEigenvalues G i) h ^ 2 := by
    simp only [spectralHigh, mem_filter, mem_univ, true_and] at hi
    have hs := spectralRoot_spec _ hi.1 (cubic_adjacency_eigenvalues_abs_le G hc i)
    have hrootpos : 0 < spectralRoot (adjacencyEigenvalues G i) :=
      lt_trans (Real.sqrt_pos.mpr (by norm_num)) hs.1
    have hroot2 : 2 < spectralRoot (adjacencyEigenvalues G i) ^ 2 := by
      nlinarith [hs.1, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hlow := (walkPolynomial_abs_real_bounds _ _ hrootpos hroot2 hs.2.1 hs.2.2 (h - 1)).1
    rw [show h - 1 + 1 = h by omega] at hlow
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * spectralRoot (adjacencyEigenvalues G i) ^ h) hlow 2
    rw [mul_pow, sq_abs] at hsq
    rw [mul_comm 2 h, pow_mul]
    nlinarith
  calc
    _ ≤ ∑ i ∈ spectralHigh G b, spectralWeight G u i *
        ((4 / 9 : ℝ) * walkPolynomial (adjacencyEigenvalues G i) h ^ 2) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (spectralWeight_nonneg G u i)
    _ ≤ ∑ i : V, spectralWeight G u i *
        ((4 / 9 : ℝ) * walkPolynomial (adjacencyEigenvalues G i) h ^ 2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
        mul_nonneg (spectralWeight_nonneg G u i) (mul_nonneg (by norm_num) (sq_nonneg _)))
    _ = _ := by
      simp only [mul_left_comm (spectralWeight G u _) (4 / 9 : ℝ), ← mul_sum,
        walkPolynomial_square_spectral_diagonal]

theorem cubic_weighted_spectral_moment (hc : G.IsRegularOfDegree 3) (b : ℝ) (h : ℕ)
    (u : V) (hpos : 0 < h) (hshort : 2 * h < G.girth) :
    (∑ i ∈ spectralHigh G b, spectralWeight G u i * spectralRoot (adjacencyEigenvalues G i) ^ (2 * h)) ≤
      (2 / 3 : ℝ) * 2 ^ h := by
  have he := cubic_weighted_spectral_moment_le_square G hc b h u hpos
  rw [cubic_girth_moment G hc h u hpos hshort] at he
  have hp : (2 : ℝ) ^ h = 2 ^ (h - 1) * 2 := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
  rw [hp]
  convert he using 1; ring

end ErdosGyarfas
