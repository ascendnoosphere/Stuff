import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! The trace of every finite complex matrix power is the sum of its eigenvalue powers. -/

namespace ErdosGyarfas

open Matrix Polynomial Module

private theorem sumExtend_inl {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : V) (hv : v ≠ 0) :
    (Basis.sumExtend (show LinearIndependent ℂ (fun _ : Unit => v) from
      linearIndependent_unique _ hv)) (Sum.inl ()) = v := by
  classical
  simp [Basis.sumExtend, Basis.reindex_apply, Equiv.trans_apply,
    Equiv.Set.sumDiffSubset_apply_inl]
  simp only [Equiv.sumCongr, Equiv.coe_fn_mk, Sum.map_inl]
  rfl

private theorem block_power_trace {J : Type*} [Fintype J] [DecidableEq J]
    (a : ℂ) (U : Matrix Unit J ℂ) (C : Matrix J J ℂ) (q : ℕ) :
    trace (fromBlocks (a • (1 : Matrix Unit Unit ℂ)) U 0 C ^ q) = a ^ q + trace (C ^ q) := by
  have hpow : ∀ q : ℕ, ∃ T : Matrix Unit J ℂ,
      fromBlocks (a • (1 : Matrix Unit Unit ℂ)) U 0 C ^ q =
        fromBlocks (a ^ q • (1 : Matrix Unit Unit ℂ)) T 0 (C ^ q) := by
    intro q
    induction q with
    | zero => exact ⟨0, by simp [Matrix.fromBlocks_one]⟩
    | succ q ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨(a ^ q • (1 : Matrix Unit Unit ℂ)) * U + T * C, ?_⟩
      rw [pow_succ, hT, Matrix.fromBlocks_multiply]
      simp [pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm a]
  obtain ⟨T, hT⟩ := hpow q
  rw [hT]
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks]

universe u

private theorem matrix_trace_pow_root_sum_aux (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ (A : Matrix ι ι ℂ) (q : ℕ), trace (A ^ q) = (A.charpoly.roots.map (fun z => z ^ q)).sum := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι _ _ hcard A q
    classical
    rcases isEmpty_or_nonempty ι with hempty | hnonempty
    · simp [Matrix.trace, Matrix.charpoly]
    · let f : Module.End ℂ (ι → ℂ) := Matrix.toLin' A
      obtain ⟨a, ha⟩ := f.exists_eigenvalue
      obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
      have hli : LinearIndependent ℂ (fun _ : Unit => v) := linearIndependent_unique _ hv.2
      let b := Basis.sumExtend hli
      let J := Basis.sumExtendIndex hli
      letI : Finite (Unit ⊕ J) := Module.Finite.finite_basis b
      letI : Finite J := Finite.of_injective (Sum.inr : J → Unit ⊕ J) Sum.inr_injective
      letI : Fintype J := Fintype.ofFinite J
      have hdim : 1 + Fintype.card J = n := by
        have he := Module.finrank_eq_card_basis b
        simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_unit, hcard] using he.symm
      have hb : b (Sum.inl ()) = v := sumExtend_inl v hv.2
      let B := LinearMap.toMatrix b b f
      let U := B.submatrix Sum.inl Sum.inr
      let C := B.submatrix Sum.inr Sum.inr
      have hfb : f (b (Sum.inl ())) = a • b (Sum.inl ()) := by
        simpa only [hb] using hv.apply_eq_smul
      have hcol (i : Unit ⊕ J) : B i (Sum.inl ()) = if i = Sum.inl () then a else 0 := by
        dsimp only [B]
        rw [LinearMap.toMatrix_apply, hfb]
        simp [Basis.repr_self, Finsupp.single_apply, eq_comm]
      have hB : B = fromBlocks (a • (1 : Matrix Unit Unit ℂ)) U 0 C := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · cases i; cases j; simpa using hcol (Sum.inl ())
        · rfl
        · cases j; simpa using hcol (Sum.inr i)
        · rfl
      have hchar : B.charpoly = A.charpoly := by
        rw [LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix f (Pi.basisFun ℂ ι)]
        simp [f, LinearMap.toMatrix_eq_toMatrix']
      have htrace : trace (B ^ q) = trace (A ^ q) := by
        rw [LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace ℂ b,
          LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι), ← LinearMap.toMatrix_pow]
        simp [f, LinearMap.toMatrix_eq_toMatrix']
      have hsmall : Fintype.card J < n := by omega
      have hC := ih (Fintype.card J) hsmall rfl C q
      have hlinear : (a • (1 : Matrix Unit Unit ℂ)).charpoly = X - Polynomial.C a := by
        simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique, Matrix.scalar_apply]
      rw [← htrace, ← hchar, hB, Matrix.charpoly_fromBlocks_zero₂₁, hlinear,
        roots_mul (mul_ne_zero (X_sub_C_ne_zero a) C.charpoly_monic.ne_zero), roots_X_sub_C,
        Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
        block_power_trace, hC]

/-- No diagonalizability hypothesis is needed; characteristic roots retain algebraic multiplicity. -/
theorem matrix_trace_pow_eq_sum_roots {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (q : ℕ) :
    trace (A ^ q) = (A.charpoly.roots.map (fun z => z ^ q)).sum :=
  matrix_trace_pow_root_sum_aux (Fintype.card ι) rfl A q

theorem real_matrix_trace_pow_eq_sum_roots {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (q : ℕ) :
    ((trace (A ^ q) : ℝ) : ℂ) =
      ((A.map Complex.ofReal).charpoly.roots.map (fun z => z ^ q)).sum := by
  have hpow := map_pow (Complex.ofRealHom.mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ) A q
  change (A ^ q).map Complex.ofReal = (A.map Complex.ofReal) ^ q at hpow
  have ht := AddMonoidHom.map_trace Complex.ofRealHom (A ^ q)
  change ((trace (A ^ q) : ℝ) : ℂ) = trace ((A ^ q).map Complex.ofReal) at ht
  rw [ht, hpow]
  exact matrix_trace_pow_eq_sum_roots _ q

end ErdosGyarfas
