import ErdosGyarfas.CoreWalkBounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Convergence of positive matrix resolvents and native core walk generating functions. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset Filter
open scoped Topology Matrix.L2OpNorm

section PositiveResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positivity bounds the partial sums; the finite geometric identity identifies their limit. -/
theorem nonnegative_resolvent_hasSum (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (β : ℝ) (hβ : 0 < β) (hdet : IsUnit (β • (1 : Matrix ι ι ℝ) - B).det)
    (hInv : ∀ i j, 0 ≤ (β • (1 : Matrix ι ι ℝ) - B)⁻¹ i j) :
    HasSum (fun k : ℕ => β⁻¹ ^ (k + 1) • B ^ k) (β • (1 : Matrix ι ι ℝ) - B)⁻¹ := by
  classical
  let M := β • (1 : Matrix ι ι ℝ) - B
  let f (k : ℕ) : Matrix ι ι ℝ := β⁻¹ ^ (k + 1) • B ^ k
  have hBn (n : ℕ) : ∀ i j, 0 ≤ (B ^ n) i j := by
    induction n with
    | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ih i k) (hB k j)
  have hs : Summable f := by
    apply Pi.summable.mpr
    intro i
    apply Pi.summable.mpr
    intro j
    apply summable_of_sum_range_le (fun n => mul_nonneg (pow_nonneg (inv_nonneg.mpr hβ.le) _) (hBn n i j))
    intro N
    have hh := matrixPartialResolvent_le_inverse B hB β hβ hdet hInv N i j
    rw [matrixPartialResolvent_sum] at hh
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, f] using hh
  let S := ∑' k, f k
  have hpartial : Tendsto (fun N => matrixPartialResolvent B β N) atTop (𝓝 S) := by
    have hh := hs.hasSum.tendsto_sum_nat
    simpa only [matrixPartialResolvent_sum, f, S] using hh
  have hrem (N : ℕ) : (β⁻¹ • B) ^ N = β • f N := by
    dsimp [f]
    rw [smul_pow, smul_smul]
    congr 1
    rw [pow_succ]
    field_simp
  have hzero : Tendsto (fun N => (β⁻¹ • B) ^ N) atTop (𝓝 (0 : Matrix ι ι ℝ)) := by
    have hh := hs.tendsto_atTop_zero.const_smul β
    simpa only [← hrem, smul_zero] using hh
  have hleft : Tendsto (fun N => M * matrixPartialResolvent B β N) atTop (𝓝 (M * S)) :=
    tendsto_const_nhds.mul hpartial
  have hright : Tendsto (fun N => M * matrixPartialResolvent B β N) atTop (𝓝 (1 : Matrix ι ι ℝ)) := by
    have hh := (tendsto_const_nhds (x := (1 : Matrix ι ι ℝ))).sub hzero
    simp only [sub_zero] at hh
    exact hh.congr' (Eventually.of_forall fun N => (matrixPartialResolvent_mul B β (ne_of_gt hβ) N).symm)
  have he : M * S = 1 := tendsto_nhds_unique hleft hright
  have hS : S = M⁻¹ := by
    have hh := congrArg (fun X => M⁻¹ * X) he
    dsimp only at hh
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.one_mul, Matrix.mul_one] at hh
  change HasSum f M⁻¹
  rw [← hS]
  exact hs.hasSum

theorem matrix_l2_norm_le_of_sq_bound (A : Matrix ι ι ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x : ι → ℝ, (∑ v, (A *ᵥ x) v ^ 2) ≤ C ^ 2 * ∑ v, x v ^ 2) : ‖A‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have hs := hbound (WithLp.equiv 2 (ι → ℝ) x)
  have hnorm : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
    simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
      Matrix.toEuclideanCLM_piLp_equiv_symm, Matrix.piLp_equiv_toEuclideanCLM, Matrix.toLin'_apply] using hs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp (by
    simpa only [mul_pow] using hnorm)

end PositiveResolvent

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def coreWalkMatrix (r : ℕ) : Matrix V V ℝ := fun u v => (nonbacktrackingWalks G r u v).card

theorem coreWalkMatrix_zero : coreWalkMatrix G 0 = 1 := by
  classical
  ext u v
  by_cases huv : u = v
  · subst v
    simp [coreWalkMatrix, nonbacktrackingWalks, SimpleGraph.finsetWalkLength, Finset.filter_singleton, Nonbacktracking]
  · simp [coreWalkMatrix, nonbacktrackingWalks, SimpleGraph.finsetWalkLength, Finset.filter_singleton, Nonbacktracking, huv]

theorem coreWalkMatrix_succ (r : ℕ) : coreWalkMatrix G (r + 1) =
    tailMatrix G * nonbacktrackingMatrix G ^ r * (headMatrix G).transpose := by
  ext u v
  exact (matrix_pow_eq_card_nonbacktrackingWalks G r u v).symm

theorem core_nonbacktracking_generating_hasSum (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) :
    HasSum (fun k : ℕ => β⁻¹ ^ (k + 1) • nonbacktrackingMatrix G ^ k)
      (β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G)⁻¹ := by
  classical
  have hβp : 0 < β := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hβ)
  have hB (d e : G.Dart) : 0 ≤ nonbacktrackingMatrix G d e := by
    dsimp [nonbacktrackingMatrix]
    split_ifs <;> norm_num
  have hInv (d e : G.Dart) : 0 ≤ (β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G)⁻¹ d e := by
    have he := core_nonbacktracking_inv_mulVec_nonneg G hc hd hz R hR hr β hβ
      (Pi.single e 1) (by intro i; simp only [Pi.single_apply]; split_ifs <;> norm_num) d
    simpa only [mulVec_single_one] using he
  exact nonnegative_resolvent_hasSum _ hB β hβp
    (isUnit_iff_ne_zero.mpr (ne_of_gt (core_nonbacktracking_det_pos G hc hd hz R hR hr β hβ))) hInv

set_option maxHeartbeats 800000 in
/-- The native core walk series converges in the Euclidean operator-norm topology. -/
theorem core_walk_generating_hasSum (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) :
    HasSum (fun r : ℕ => β⁻¹ ^ r • coreWalkMatrix G r) ((β - β⁻¹) • (coreMatrix G β)⁻¹) := by
  classical
  let F : Matrix G.Dart G.Dart ℝ →+ Matrix V V ℝ := {
    toFun := fun X => tailMatrix G * X * (headMatrix G).transpose
    map_zero' := by simp
    map_add' := by intro X Y; rw [Matrix.mul_add, Matrix.add_mul] }
  have hF : Continuous F := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have he := (core_nonbacktracking_generating_hasSum G hc hd hz R hR hr β hβ).map F hF
  change HasSum (fun k => tailMatrix G * (β⁻¹ ^ (k + 1) • nonbacktrackingMatrix G ^ k) * (headMatrix G).transpose)
    (tailMatrix G * (β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G)⁻¹ * (headMatrix G).transpose) at he
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← coreWalkMatrix_succ] at he
  have hall := (hasSum_nat_add_iff (f := fun r : ℕ => β⁻¹ ^ r • coreWalkMatrix G r) 1).mp he
  simp only [sum_range_one, pow_zero, one_smul, coreWalkMatrix_zero] at hall
  have hform : tailMatrix G * (β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G)⁻¹ *
      (headMatrix G).transpose + 1 = (β - β⁻¹) • (coreMatrix G β)⁻¹ := by
    simpa only [add_comm] using core_walk_resolvent G hc hd hz R hR hr β hβ
  rw [hform] at hall
  exact hall

theorem core_walk_generating_norm_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2) :
    ‖∑' r : ℕ, β⁻¹ ^ r • coreWalkMatrix G r‖ ≤ (3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) := by
  rw [(core_walk_generating_hasSum G hc hd hz R hR hr β hβ).tsum_eq]
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hN : ‖(coreMatrix G β)⁻¹‖ ≤ c := matrix_l2_norm_le_of_sq_bound _ c hc0
    (fun x => coreMatrix_inv_sq_le G hc hd hz R hR hr β hβ x)
  have hβ1 : 1 < β := (core_cutoff_gt_one R hR).trans_le hβ
  have hβp : 0 < β := by linarith
  have hinv1 : β⁻¹ ≤ 1 := by rw [← one_div β]; exact (div_le_iff₀ hβp).mpr (by linarith)
  have hinvhalf : (1 / 2 : ℝ) ≤ β⁻¹ := by rw [← one_div β]; gcongr
  have hs0 : 0 ≤ β - β⁻¹ := by linarith
  have hs2 : β - β⁻¹ ≤ 3 / 2 := by linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  exact (mul_le_mul_of_nonneg_left hN hs0).trans (mul_le_mul_of_nonneg_right hs2 hc0)

/-- Symmetry turns the inverse's column estimate into the required row estimate. -/
theorem coreMatrix_inv_row_sq_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (u : V) :
    (∑ v : V, (coreMatrix G β)⁻¹ u v ^ 2) ≤ (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 := by
  classical
  have hs := coreMatrix_inv_sq_le G hc hd hz R hR hr β hβ (Pi.single u 1)
  have hsym : ((coreMatrix G β)⁻¹).transpose = (coreMatrix G β)⁻¹ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (coreMatrix_isHermitian G β).inv
  have he (v : V) : (coreMatrix G β)⁻¹ v u = (coreMatrix G β)⁻¹ u v := by
    exact congrArg (fun A : Matrix V V ℝ => A u v) hsym
  simpa only [mulVec_single_one, Matrix.transpose_apply, he, Pi.single_apply,
    ite_pow, one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sum_ite_eq', mem_univ,
    if_true, mul_one] using hs

/-- Every finite nonnegative walk sum satisfies the same squared row bound as its limit. -/
theorem core_finite_walk_row_sq_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (N : ℕ) (u : V) :
    (∑ v : V, ((if u = v then (1 : ℝ) else 0) +
      ∑ k ∈ range N, β⁻¹ ^ (k + 1) * (nonbacktrackingWalks G (k + 1) u v).card) ^ 2) ≤
      ((3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) ^ 2 := by
  classical
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  have hβ1 : 1 < β := (core_cutoff_gt_one R hR).trans_le hβ
  have hβp : 0 < β := by linarith
  have hinv1 : β⁻¹ ≤ 1 := by rw [← one_div β]; exact (div_le_iff₀ hβp).mpr (by linarith)
  have hinvhalf : (1 / 2 : ℝ) ≤ β⁻¹ := by rw [← one_div β]; gcongr
  have hs0 : 0 ≤ β - β⁻¹ := by linarith
  have hs2 : β - β⁻¹ ≤ 3 / 2 := by linarith
  calc
    _ ≤ ∑ v : V, ((β - β⁻¹) * (coreMatrix G β)⁻¹ u v) ^ 2 := by
      apply sum_le_sum
      intro v _
      have hn : 0 ≤ (if u = v then (1 : ℝ) else 0) +
          ∑ k ∈ range N, β⁻¹ ^ (k + 1) * (nonbacktrackingWalks G (k + 1) u v).card := by
        apply add_nonneg
        · split_ifs <;> norm_num
        · exact sum_nonneg fun k _ => by positivity
      exact pow_le_pow_left₀ hn (core_finite_walk_sum_le G hc hd hz R hR hr β hβ N u v) 2
    _ = (β - β⁻¹) ^ 2 * ∑ v : V, (coreMatrix G β)⁻¹ u v ^ 2 := by
      simp only [mul_pow, mul_sum]
    _ ≤ (3 / 2 : ℝ) ^ 2 * c ^ 2 := mul_le_mul
      (pow_le_pow_left₀ hs0 hs2 2) (coreMatrix_inv_row_sq_le G hc hd hz R hR hr β hβ u)
      (sum_nonneg fun v _ => sq_nonneg _) (by norm_num)
    _ = _ := by dsimp [c]; ring

/-- Squaring each normalized coefficient separately only decreases the row budget. -/
theorem core_walk_square_sum_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (N : ℕ) (u : V) :
    (∑ r ∈ range (N + 1), ∑ v : V,
      (β⁻¹ ^ r * (nonbacktrackingWalks G r u v).card) ^ 2) ≤
      ((3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) ^ 2 := by
  classical
  have hβp : 0 < β := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hβ)
  have hzcount (v : V) : ((nonbacktrackingWalks G 0 u v).card : ℝ) =
      if u = v then 1 else 0 := by
    exact congrArg (fun A : Matrix V V ℝ => A u v) (coreWalkMatrix_zero G)
  calc
    _ = ∑ v : V, ∑ r ∈ range (N + 1),
        (β⁻¹ ^ r * (nonbacktrackingWalks G r u v).card) ^ 2 := sum_comm
    _ ≤ ∑ v : V, (∑ r ∈ range (N + 1),
        β⁻¹ ^ r * (nonbacktrackingWalks G r u v).card) ^ 2 := by
      apply sum_le_sum
      intro v _
      exact sum_sq_le_sq_sum_of_nonneg (fun r _ => by positivity)
    _ = ∑ v : V, ((if u = v then (1 : ℝ) else 0) +
        ∑ k ∈ range N, β⁻¹ ^ (k + 1) * (nonbacktrackingWalks G (k + 1) u v).card) ^ 2 := by
      apply sum_congr rfl
      intro v _
      rw [sum_range_succ']
      simp only [pow_zero, one_mul, hzcount, add_comm]
    _ ≤ _ := core_finite_walk_row_sq_le G hc hd hz R hR hr β hβ hβ2 N u

end ErdosGyarfas
