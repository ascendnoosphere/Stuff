import ErdosGyarfas.NonbacktrackingMatrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The Ihara–Bass determinant identity for finite simple graphs. -/

namespace ErdosGyarfas

open SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Reversal acts on each two-element edge fibre as the transposition. -/
theorem det_scalar_add_reversal (z : ℝ) :
    (z • (1 : Matrix G.Dart G.Dart ℝ) + reversalMatrix G).det =
      (z ^ 2 - 1) ^ G.edgeFinset.card := by
  classical
  let edges := Fintype.equivFin G.edgeSet
  let b : G.Dart → Fin (Fintype.card G.edgeSet) := fun d => edges ⟨d.edge, d.edge_mem⟩
  let M := z • (1 : Matrix G.Dart G.Dart ℝ) + reversalMatrix G
  have hb : M.BlockTriangular b := by
    intro d e h
    have hne : d ≠ e := by intro he; subst e; exact (lt_irrefl _ h)
    have hs : e ≠ d.symm := by
      intro he
      have hbe : b e = b d := by simp [b, he]
      exact (ne_of_lt h) hbe
    simp [M, Matrix.one_apply, reversalMatrix, hne, hs]
  have hblock (e : Fin (Fintype.card G.edgeSet)) :
      (M.toSquareBlock b e).det = z ^ 2 - 1 := by
    have hcard : Fintype.card {d : G.Dart // b d = e} = 2 := by
      rw [Fintype.card_subtype]
      convert G.dart_edge_fiber_card (edges.symm e).val (edges.symm e).property using 1
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change edges ⟨d.edge, d.edge_mem⟩ = e ↔ d.edge = (edges.symm e).val
      rw [Equiv.apply_eq_iff_eq_symm_apply]
      exact Subtype.ext_iff
    let f := (Fintype.equivFinOfCardEq hcard).symm
    have hne : (f 0).val ≠ (f 1).val := by
      intro h
      have h' := f.injective (Subtype.ext h)
      norm_num at h'
    have hs : (f 1).val = (f 0).val.symm := by
      have he : (f 1).val.edge = (f 0).val.edge :=
        congrArg Subtype.val (edges.injective ((f 1).property.trans (f 0).property.symm))
      exact (dart_edge_eq_iff _ _ |>.mp he).resolve_left hne.symm
    rw [← Matrix.det_submatrix_equiv_self f, Matrix.det_fin_two]
    change M (f 0).val (f 0).val * M (f 1).val (f 1).val -
      M (f 0).val (f 1).val * M (f 1).val (f 0).val = z ^ 2 - 1
    have hself : (f 0).val ≠ (f 0).val.symm := (f 0).val.symm_ne.symm
    simp [M, reversalMatrix, Matrix.one_apply, hs, hself, eq_comm, pow_two]
  rw [hb.det_fintype]
  simp_rw [hblock]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact (SimpleGraph.edgeFinset_card (G := G)).symm

theorem scalar_add_reversal_mul_sub (z : ℝ) :
    (z • (1 : Matrix G.Dart G.Dart ℝ) + reversalMatrix G) *
      (z • 1 - reversalMatrix G) = (z ^ 2 - 1) • 1 := by
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, reversalMatrix_sq]
  module

theorem scalar_add_reversal_inv (z : ℝ) (hz : z ^ 2 ≠ 1) :
    (z • (1 : Matrix G.Dart G.Dart ℝ) + reversalMatrix G)⁻¹ =
      (z ^ 2 - 1)⁻¹ • (z • 1 - reversalMatrix G) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, scalar_add_reversal_mul_sub, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr hz), one_smul]

theorem cubic_bass_incidence (hc : G.IsRegularOfDegree 3) (z : ℝ) :
    tailMatrix G * (z • 1 - reversalMatrix G) * (headMatrix G).transpose =
      z • G.adjMatrix ℝ - (3 : ℝ) • 1 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, tail_mul_head_transpose, cubic_tail_reversal_head_transpose G hc]

def bassMatrix (z : ℝ) : Matrix V V ℝ :=
  z ^ 2 • 1 - z • G.adjMatrix ℝ + Matrix.diagonal (fun v => (G.degree v : ℝ)) - 1

theorem bass_incidence (z : ℝ) :
    tailMatrix G * (z • 1 - reversalMatrix G) * (headMatrix G).transpose =
      z • G.adjMatrix ℝ - Matrix.diagonal (fun v => (G.degree v : ℝ)) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, tail_mul_head_transpose, tail_reversal_head_transpose]

/-- The unreduced determinant formula also applies when there are more vertices than edges. -/
theorem ihara_bass_reduction (z : ℝ) (hz : z ^ 2 ≠ 1) :
    (z • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G).det =
      (z ^ 2 - 1) ^ G.edgeFinset.card * ((z ^ 2 - 1)⁻¹) ^ Fintype.card V *
        (bassMatrix G z).det := by
  have hd : z ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz
  let M := z • (1 : Matrix G.Dart G.Dart ℝ) + reversalMatrix G
  have hM : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    dsimp [M]
    rw [det_scalar_add_reversal]
    exact pow_ne_zero _ hd
  have hinner : 1 + tailMatrix G * M⁻¹ * (-(headMatrix G).transpose) =
      (z ^ 2 - 1)⁻¹ • bassMatrix G z := by
    dsimp [M]
    rw [scalar_add_reversal_inv G z hz, Matrix.mul_neg,
      ← sub_eq_add_neg, Matrix.mul_smul, Matrix.smul_mul, bass_incidence]
    unfold bassMatrix
    ext v w
    by_cases hvw : v = w
    · subst w
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      field_simp [hd]
      ring
    · simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, hvw, smul_eq_mul]
  have hmatrix : z • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G =
      M + (-(headMatrix G).transpose) * tailMatrix G := by
    rw [nonbacktrackingMatrix_eq, Matrix.neg_mul]
    dsimp [M]
    abel
  rw [hmatrix, Matrix.det_add_mul _ _ hM, hinner, Matrix.det_smul]
  dsimp [M]
  rw [det_scalar_add_reversal]
  ring

theorem bassMatrix_cubic (hc : G.IsRegularOfDegree 3) (z : ℝ) :
    bassMatrix G z = z ^ 2 • (1 : Matrix V V ℝ) - z • G.adjMatrix ℝ + (2 : ℝ) • 1 := by
  ext v w
  by_cases h : v = w
  · subst w
    simp [bassMatrix, hc.degree_eq]
    ring
  · simp [bassMatrix, Matrix.diagonal_apply, Matrix.one_apply, h]

/-- The determinant reduction away from the two exceptional scalar values. -/
theorem ihara_bass_of_sq_ne_one (hc : G.IsRegularOfDegree 3) (z : ℝ) (hz : z ^ 2 ≠ 1) :
    (z • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G).det =
      (z ^ 2 - 1) ^ (G.edgeFinset.card - Fintype.card V) *
        (z ^ 2 • (1 : Matrix V V ℝ) - z • G.adjMatrix ℝ + (2 : ℝ) • 1).det := by
  have hm : Fintype.card V ≤ G.edgeFinset.card := by
    have := cubic_degree_sum G hc
    omega
  rw [ihara_bass_reduction G z hz, bassMatrix_cubic G hc,
    pow_sub₀ _ (sub_ne_zero.mpr hz) hm, inv_pow]

/-- Clearing the factor gives a polynomial identity for every graph and every real scalar. -/
theorem ihara_bass_cleared (z : ℝ) :
    (z ^ 2 - 1) ^ Fintype.card V *
      (z • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G).det =
      (z ^ 2 - 1) ^ G.edgeFinset.card * (bassMatrix G z).det := by
  have he (z : ℝ) (hz : z ^ 2 ≠ 1) :
      (z ^ 2 - 1) ^ Fintype.card V *
        (z • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G).det =
        (z ^ 2 - 1) ^ G.edgeFinset.card * (bassMatrix G z).det := by
    rw [ihara_bass_reduction G z hz, inv_pow]
    calc
      _ = ((z ^ 2 - 1) ^ Fintype.card V * ((z ^ 2 - 1) ^ Fintype.card V)⁻¹) *
          ((z ^ 2 - 1) ^ G.edgeFinset.card * (bassMatrix G z).det) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hz)), one_mul]
  have hs : Dense ({1, -1} : Set ℝ)ᶜ :=
    ((Set.finite_singleton (-1 : ℝ)).insert 1).countable.dense_compl ℝ
  have heq := Continuous.ext_on hs
    (show Continuous (fun x : ℝ => (x ^ 2 - 1) ^ Fintype.card V *
      (x • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G).det) by fun_prop)
    (show Continuous (fun x : ℝ =>
      (x ^ 2 - 1) ^ G.edgeFinset.card * (bassMatrix G x).det) by
        unfold bassMatrix
        fun_prop)
    (by
      intro x hx
      apply he x
      intro h
      have hroot := sq_eq_one_iff.mp h
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      exact hroot.elim hx.1 hx.2)
  exact congrFun heq z

/-- The cubic Ihara–Bass identity, including `z = 1` and `z = -1`. -/
theorem ihara_bass (hc : G.IsRegularOfDegree 3) (z : ℝ) :
    (z • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G).det =
      (z ^ 2 - 1) ^ (G.edgeFinset.card - Fintype.card V) *
        (z ^ 2 • (1 : Matrix V V ℝ) - z • G.adjMatrix ℝ + (2 : ℝ) • 1).det := by
  have hs : Dense ({1, -1} : Set ℝ)ᶜ :=
    ((Set.finite_singleton (-1 : ℝ)).insert 1).countable.dense_compl ℝ
  have he := Continuous.ext_on hs
    (show Continuous (fun x : ℝ =>
      (x • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G).det) by fun_prop)
    (show Continuous (fun x : ℝ =>
      (x ^ 2 - 1) ^ (G.edgeFinset.card - Fintype.card V) *
        (x ^ 2 • (1 : Matrix V V ℝ) - x • G.adjMatrix ℝ + (2 : ℝ) • 1).det) by fun_prop)
    (by
      intro x hx
      apply ihara_bass_of_sq_ne_one G hc x
      intro h
      have hroot := sq_eq_one_iff.mp h
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      exact hroot.elim hx.1 hx.2)
  exact congrFun he z

end ErdosGyarfas
