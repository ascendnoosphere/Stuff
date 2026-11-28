import ErdosGyarfas.IharaBass
import ErdosGyarfas.Spectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! The full cubic directed-edge spectrum, counted with algebraic multiplicity. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bassMatrix_det_cubic (hc : G.IsRegularOfDegree 3) (z : ℝ) :
    (bassMatrix G z).det = ∏ i : V, (z ^ 2 - adjacencyEigenvalues G i * z + 2) := by
  have he : bassMatrix G z = adjacencyEigenvectors G *
      diagonal (fun i => z ^ 2 - adjacencyEigenvalues G i * z + 2) *
        (adjacencyEigenvectors G).transpose := by
    apply matrix_eq_spectral_decomposition G
    intro i
    rw [bassMatrix_cubic G hc, add_mulVec, sub_mulVec,
      smul_mulVec_assoc, smul_mulVec_assoc, smul_mulVec_assoc, one_mulVec,
      adjacency_eigenvector, smul_smul]
    ext v
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdet := congrArg Matrix.det (adjacencyEigenvectors_mul_transpose G)
  rw [det_mul, det_one] at hdet
  rw [he, det_mul, det_mul, det_diagonal]
  calc
    _ = ((adjacencyEigenvectors G).det * (adjacencyEigenvectors G).transpose.det) *
        ∏ i : V, (z ^ 2 - adjacencyEigenvalues G i * z + 2) := by ring
    _ = _ := by rw [hdet, one_mul]

theorem cubic_nonbacktracking_det (hc : G.IsRegularOfDegree 3) (z : ℝ) :
    (z • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G).det =
      (z ^ 2 - 1) ^ (Fintype.card V / 2) *
        ∏ i : V, (z ^ 2 - adjacencyEigenvalues G i * z + 2) := by
  have hcdeg := cubic_degree_sum G hc
  have hcount : G.edgeFinset.card - Fintype.card V = Fintype.card V / 2 := by omega
  rw [ihara_bass G hc, hcount, ← bassMatrix_cubic G hc, bassMatrix_det_cubic G hc]

/-- The two roots retain repetitions when the discriminant vanishes. -/
noncomputable def nonbacktrackingQuadratic {𝕜 : Type*} [CommRing 𝕜] (a : 𝕜) : 𝕜[X] :=
  X ^ 2 - C a * X + C 2

theorem eval_matrix_charpoly {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]
    (M : Matrix ι ι 𝕜) (z : 𝕜) :
    M.charpoly.eval z = (z • (1 : Matrix ι ι 𝕜) - M).det := by
  change (evalRingHom z) M.charmatrix.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.one_apply]
  · simp [charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.one_apply, hij]

theorem cubic_nonbacktracking_charpoly (hc : G.IsRegularOfDegree 3) :
    (nonbacktrackingMatrix G).charpoly =
      (X ^ 2 - 1) ^ (Fintype.card V / 2) *
        ∏ i : V, nonbacktrackingQuadratic (adjacencyEigenvalues G i) := by
  apply Polynomial.funext
  intro z
  simp only [eval_matrix_charpoly, eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_prod,
    nonbacktrackingQuadratic, eval_add, eval_C]
  exact cubic_nonbacktracking_det G hc z

theorem cubic_nonbacktracking_complex_charpoly (hc : G.IsRegularOfDegree 3) :
    ((nonbacktrackingMatrix G).map Complex.ofReal).charpoly =
      (X ^ 2 - 1) ^ (Fintype.card V / 2) *
        ∏ i : V, nonbacktrackingQuadratic (adjacencyEigenvalues G i : ℂ) := by
  have hmap := Matrix.charpoly_map (nonbacktrackingMatrix G) Complex.ofRealHom
  change ((nonbacktrackingMatrix G).map Complex.ofReal).charpoly = _ at hmap
  rw [hmap, cubic_nonbacktracking_charpoly G hc]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_prod, nonbacktrackingQuadratic, Polynomial.map_add,
    Polynomial.map_C, map_ofNat]
  norm_num

theorem nonbacktrackingQuadratic_ne_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (a : 𝕜) :
    nonbacktrackingQuadratic a ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval 0) h
  norm_num [nonbacktrackingQuadratic] at he

/-- The multiset records algebraic multiplicities, including every repeated quadratic root. -/
theorem cubic_nonbacktracking_eigenvalues (hc : G.IsRegularOfDegree 3) :
    ((nonbacktrackingMatrix G).map Complex.ofReal).charpoly.roots =
      (Fintype.card V / 2) • ({1} : Multiset ℂ) +
      (Fintype.card V / 2) • ({-1} : Multiset ℂ) +
      (univ : Finset V).val.bind
        (fun i => (nonbacktrackingQuadratic (adjacencyEigenvalues G i : ℂ)).roots) := by
  have hbase : (X ^ 2 - 1 : ℂ[X]) ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval 0) h
    norm_num at he
  have hprod : (∏ i : V, nonbacktrackingQuadratic (adjacencyEigenvalues G i : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => nonbacktrackingQuadratic_ne_zero _
  have hroots : (X ^ 2 - 1 : ℂ[X]).roots = {1} + {-1} := by
    have he : (X ^ 2 - 1 : ℂ[X]) = (X - C 1) * (X - C (-1)) := by simp; ring
    rw [he, roots_mul (by rw [← he]; exact hbase), roots_X_sub_C, roots_X_sub_C]
  rw [cubic_nonbacktracking_complex_charpoly G hc,
    roots_mul (mul_ne_zero (pow_ne_zero _ hbase) hprod), roots_pow, hroots, smul_add,
    roots_prod _ _ hprod]

end ErdosGyarfas
