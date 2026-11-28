import ErdosGyarfas.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Directed-edge matrices and the incidence equations for a finite simple graph. -/

namespace ErdosGyarfas

open SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

def tailMatrix : Matrix V G.Dart ℝ := fun v d => if v = d.fst then 1 else 0

def headMatrix : Matrix V G.Dart ℝ := fun v d => if v = d.snd then 1 else 0

def reversalMatrix : Matrix G.Dart G.Dart ℝ := fun d e => if e = d.symm then 1 else 0

def nonbacktrackingMatrix : Matrix G.Dart G.Dart ℝ := fun d e =>
  if d.snd = e.fst ∧ e ≠ d.symm then 1 else 0

theorem reversalMatrix_sq : reversalMatrix G * reversalMatrix G = 1 := by
  ext d e
  simp only [Matrix.mul_apply, reversalMatrix, ite_mul, one_mul, zero_mul]
  simp [Matrix.one_apply, eq_comm]

theorem tail_mul_reversal : tailMatrix G * reversalMatrix G = headMatrix G := by
  ext v d
  simp [Matrix.mul_apply, tailMatrix, reversalMatrix, headMatrix,
    show ∀ e : G.Dart, d = e.symm ↔ e = d.symm by
      intro e; constructor <;> intro h <;> rw [h, Dart.symm_symm]]

theorem head_mul_reversal : headMatrix G * reversalMatrix G = tailMatrix G := by
  rw [← tail_mul_reversal, Matrix.mul_assoc, reversalMatrix_sq, Matrix.mul_one]

theorem reversal_mul_head_transpose :
    reversalMatrix G * (headMatrix G).transpose = (tailMatrix G).transpose := by
  ext d v
  simp only [Matrix.mul_apply, reversalMatrix, ite_mul, one_mul, zero_mul]
  simp [headMatrix, tailMatrix]

theorem reversal_mul_tail_transpose :
    reversalMatrix G * (tailMatrix G).transpose = (headMatrix G).transpose := by
  ext d v
  simp only [Matrix.mul_apply, reversalMatrix, ite_mul, one_mul, zero_mul]
  simp [headMatrix, tailMatrix]

omit [DecidableRel G.Adj] in
theorem head_transpose_mul_tail :
    (headMatrix G).transpose * tailMatrix G = nonbacktrackingMatrix G + reversalMatrix G := by
  ext d e
  simp only [Matrix.mul_apply, Matrix.transpose_apply, headMatrix, tailMatrix,
    Matrix.add_apply, nonbacktrackingMatrix, reversalMatrix]
  by_cases h : e = d.symm
  · subst e
    simp
  · simp [h, eq_comm]

omit [DecidableRel G.Adj] in
theorem nonbacktrackingMatrix_eq :
    nonbacktrackingMatrix G = (headMatrix G).transpose * tailMatrix G - reversalMatrix G := by
  rw [head_transpose_mul_tail, add_sub_cancel_right]

theorem tail_mul_head_transpose :
    tailMatrix G * (headMatrix G).transpose = G.adjMatrix ℝ := by
  ext v w
  rw [Matrix.mul_apply]
  by_cases h : G.Adj v w
  · let d : G.Dart := ⟨(v, w), h⟩
    rw [Finset.sum_eq_single d]
    · simp [d, tailMatrix, headMatrix, h]
    · intro e _ he
      by_cases hv : v = e.fst
      · by_cases hw : w = e.snd
        · exact (he (Dart.ext _ _ (Prod.ext hv.symm hw.symm))).elim
        · simp [tailMatrix, headMatrix, hw]
      · simp [tailMatrix, hv]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro d _
      by_cases hv : v = d.fst
      · have hw : w ≠ d.snd := fun hw => h (hv ▸ hw ▸ d.adj)
        simp [tailMatrix, headMatrix, hw]
      · simp [tailMatrix, hv]

theorem tail_mul_tail_transpose :
    tailMatrix G * (tailMatrix G).transpose = Matrix.diagonal fun v => (G.degree v : ℝ) := by
  ext v w
  rw [Matrix.mul_apply]
  by_cases hvw : v = w
  · subst w
    simp only [Matrix.transpose_apply, Matrix.diagonal_apply_eq]
    have hh : ∀ d : G.Dart, tailMatrix G v d * tailMatrix G v d =
        if d.fst = v then 1 else 0 := by
      intro d
      by_cases hv : d.fst = v
      · simp [tailMatrix, hv]
      · simp [tailMatrix, hv, Ne.symm hv]
    simp_rw [hh]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      G.dart_fst_fiber_card_eq_degree]
  · rw [Matrix.diagonal_apply_ne _ hvw]
    apply Finset.sum_eq_zero
    intro d _
    by_cases hv : v = d.fst
    · have hw : w ≠ d.fst := fun hw => hvw (hv.trans hw.symm)
      simp [tailMatrix, hw]
    · simp [tailMatrix, hv]

theorem tail_reversal_head_transpose :
    tailMatrix G * reversalMatrix G * (headMatrix G).transpose =
      Matrix.diagonal fun v => (G.degree v : ℝ) := by
  rw [Matrix.mul_assoc, reversal_mul_head_transpose, tail_mul_tail_transpose]

theorem head_mul_head_transpose :
    headMatrix G * (headMatrix G).transpose = Matrix.diagonal fun v => (G.degree v : ℝ) := by
  calc
    _ = tailMatrix G * reversalMatrix G * (headMatrix G).transpose := by rw [tail_mul_reversal]
    _ = _ := tail_reversal_head_transpose G

theorem cubic_tail_reversal_head_transpose (hc : G.IsRegularOfDegree 3) :
    tailMatrix G * reversalMatrix G * (headMatrix G).transpose = (3 : ℝ) • 1 := by
  rw [tail_reversal_head_transpose]
  ext v w
  simp [hc.degree_eq, Matrix.one_apply, Matrix.diagonal_apply]

theorem cubic_tail_mul_tail_transpose (hc : G.IsRegularOfDegree 3) :
    tailMatrix G * (tailMatrix G).transpose = (3 : ℝ) • 1 := by
  rw [tail_mul_tail_transpose]
  ext v w
  simp [hc.degree_eq, Matrix.one_apply, Matrix.diagonal_apply]

theorem cubic_head_mul_head_transpose (hc : G.IsRegularOfDegree 3) :
    headMatrix G * (headMatrix G).transpose = (3 : ℝ) • 1 := by
  calc
    _ = tailMatrix G * reversalMatrix G * (headMatrix G).transpose := by
      rw [tail_mul_reversal]
    _ = _ := cubic_tail_reversal_head_transpose G hc

theorem tail_mulVec_const (a : ℝ) (v : V) :
    (tailMatrix G *ᵥ fun _ => a) v = (G.degree v : ℝ) * a := by
  simp only [Matrix.mulVec, dotProduct, tailMatrix, ite_mul, one_mul, zero_mul,
    eq_comm (a := v)]
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul, G.dart_fst_fiber_card_eq_degree]

omit [DecidableRel G.Adj] in
theorem head_transpose_mulVec_const (a : ℝ) :
    (headMatrix G).transpose *ᵥ (fun _ => a) = fun _ => a := by
  ext d
  simp [Matrix.mulVec, dotProduct, headMatrix, ite_mul]

theorem reversal_mulVec_const (a : ℝ) :
    reversalMatrix G *ᵥ (fun _ => a) = fun _ => a := by
  ext d
  simp [Matrix.mulVec, dotProduct, reversalMatrix, ite_mul]

theorem cubic_nonbacktracking_mulVec_one (hc : G.IsRegularOfDegree 3) :
    nonbacktrackingMatrix G *ᵥ (fun _ => 1) = fun _ => 2 := by
  rw [nonbacktrackingMatrix_eq, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  have hU : tailMatrix G *ᵥ (fun _ => 1) = fun _ => (3 : ℝ) := by
    ext v
    simp [tail_mulVec_const, hc.degree_eq]
  rw [hU, head_transpose_mulVec_const, reversal_mulVec_const]
  ext d
  norm_num

theorem cubic_nonbacktracking_pow_mulVec_one (hc : G.IsRegularOfDegree 3) (n : ℕ) :
    nonbacktrackingMatrix G ^ n *ᵥ (fun _ => 1) = fun _ => (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    have he : (fun _ : G.Dart => (2 : ℝ) ^ n) =
        (2 : ℝ) ^ n • (fun _ : G.Dart => (1 : ℝ)) := by
      ext d
      simp
    rw [he, Matrix.mulVec_smul, cubic_nonbacktracking_mulVec_one G hc]
    ext d
    simp [pow_succ]

end ErdosGyarfas
