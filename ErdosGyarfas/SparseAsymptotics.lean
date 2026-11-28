import ErdosGyarfas.SparseDichotomy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform explicit bounds and eventual hypotheses for the source's asymptotic conclusions. -/

namespace ErdosGyarfas

open Filter Asymptotics SimpleGraph

/-- The radius and budget have the stated joint dependence on order and rank. -/
theorem sparseBudget_uniform_bound {n R : ℕ} (hn : 4 ≤ n) (hR : 3 ≤ R) :
    (sparseBudget n R : ℝ) ≤
      12312 * (R : ℝ) ^ 3 * (log₂ (log₂ n) + log₂ R) := by
  let t := log₂ n
  let u := log₂ (t + 2)
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  have ht : 2 ≤ t := (log₂_nat_bounds hn).1
  have hu : 2 ≤ u := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by dsimp [t]; linarith : 0 < t + 2)).mpr
    norm_num
    linarith
  have hRr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc : c ≤ 16 * (R : ℝ) ^ 2 := by
    dsimp [c]
    rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
    nlinarith
  have hlogR : 1 ≤ log₂ R := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < R)).mpr
    norm_num
    linarith
  have hclog : log₂ (c + 1) ≤ 5 + 2 * log₂ R := by
    have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < c + 1) (show c + 1 ≤ 32 * (R : ℝ) ^ 2 by nlinarith)
    have h32 : Real.logb 2 (32 : ℝ) = 5 := by
      have he := Real.logb_pow (2 : ℝ) 2 5
      norm_num at he
      exact he
    simpa [Real.logb_mul (by norm_num : (32 : ℝ) ≠ 0) (by positivity : (R : ℝ) ^ 2 ≠ 0),
      Real.logb_pow, h32, log₂] using he
  have hu2 : u ≤ 2 * log₂ t := by
    have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by linarith : 0 < t + 2) (show t + 2 ≤ t ^ 2 by nlinarith)
    simpa [u, log₂, Real.logb_pow] using he
  have hbracket : u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10 ≤
      12 * (u + log₂ R) := by
    have hl := log₂_add_two_le_self hu
    linarith
  have hh : (sparseRadius n R : ℝ) ≤ 769 * (R : ℝ) ^ 2 * (u + log₂ R) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤
        4 * c * (u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10) by
      have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ u + 2 by linarith)
      have hlc := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ c + 1 by linarith)
      change 0 ≤ 4 * c * (u + Real.logb 2 (u + 2) + 2 * Real.logb 2 (c + 1) + 10)
      positivity)
    change (sparseRadius n R : ℝ) < _ at hceil
    have hm := mul_le_mul_of_nonneg_left hbracket (show 0 ≤ 4 * c by positivity)
    have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ 48 * (u + log₂ R) by linarith)
    nlinarith
  have hb : (sparseBudget n R : ℝ) ≤ 6156 * (R : ℝ) ^ 3 * (u + log₂ R) := by
    have hm := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 8 * R by positivity)
    unfold sparseBudget
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 4 * R)]
    push_cast
    nlinarith [show 4 * (R : ℝ) ≤ 4 * (R : ℝ) ^ 3 * (u + log₂ R) by nlinarith]
  have hb' : (sparseBudget n R : ℝ) ≤ 12312 * (R : ℝ) ^ 3 * (log₂ t + log₂ R) := by
    nlinarith [mul_nonneg (show 0 ≤ (R : ℝ) ^ 3 by positivity) (show 0 ≤ log₂ R by linarith)]
  exact hb'


/-- For all sufficiently large orders, both numerical hypotheses of the witness hold. -/
theorem eventually_logarithmic_witness_parameters :
    ∀ᶠ n : ℕ in atTop, 20 ≤ log₂ (log₂ n + 2) ∧ 3 ≤ witnessRank n := by
  have ht : Tendsto (fun n : ℕ => log₂ n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun n : ℕ => log₂ n + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ht
  have hu : Tendsto (fun n : ℕ => log₂ (log₂ n + 2)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp ht2
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 1048576 by positivity)
  filter_upwards [ht.eventually_ge_atTop 2, hu.eventually_ge_atTop 20, ht2.eventually hs] with n htn hun hsn
  refine ⟨hun, ?_⟩
  have hx : 0 < log₂ n + 2 := by linarith
  have hlx : 0 ≤ Real.log (log₂ n + 2) := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg hlx, id_eq, abs_of_pos hx] at hsn
  have hlog : Real.log (log₂ n + 2) = log₂ (log₂ n + 2) * Real.log 2 := by
    unfold log₂ Real.logb
    field_simp
  rw [hlog] at hsn
  have hsmall : log₂ (log₂ n + 2) ≤ log₂ n / 524288 := by nlinarith
  have hratio : (3 : ℝ) ^ 3 ≤ log₂ n / (4096 * log₂ (log₂ n + 2)) := by
    apply (le_div_iff₀ (by linarith : 0 < 4096 * log₂ (log₂ n + 2))).mpr
    norm_num
    linarith
  have hroot := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3 ^ 3) hratio
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hroot
  norm_num at hroot
  exact Nat.le_floor hroot

/-- The logarithmic subgraph conclusion holds beyond a fixed order, without extra parameter premises. -/
theorem eventually_logarithmic_rank_witness :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → G.IsRegularOfDegree 3 → DyadicFree G →
      ∃ J : G.Subgraph, J.coe.Connected ∧ (Nat.card J.edgeSet : ℝ) < log₂ n ∧
        cycleRank J.coe = witnessRank n + 1 ∧
        (1 / 16 : ℝ) * (log₂ n / log₂ (log₂ n + 2)) ^ (1 / 3 : ℝ) < cycleRank J.coe := by
  filter_upwards [eventually_logarithmic_witness_parameters] with n hn G _ hc h3 hfree
  exact logarithmicRankWitness G hc h3 hfree hn.1 hn.2


theorem sparseBudget_bigO (R : ℕ) (hR : 3 ≤ R) :
    (fun n : ℕ => (sparseBudget n R : ℝ)) =O[atTop]
      (fun n => (R : ℝ) ^ 3 * (log₂ (log₂ n) + log₂ R)) := by
  apply IsBigO.of_bound 12312
  filter_upwards [eventually_ge_atTop 4] with n hn
  have ht := (log₂_nat_bounds hn).1
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ log₂ n by linarith)
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hlR := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hRr
  have hp : 0 ≤ (R : ℝ) ^ 3 * (log₂ (log₂ n) + log₂ R) := by
    change 0 ≤ (R : ℝ) ^ 3 * (Real.logb 2 (log₂ n) + Real.logb 2 R)
    positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ sparseBudget n R by positivity),
    abs_of_nonneg hp, mul_assoc] using sparseBudget_uniform_bound hn hR

/-- Uniform positive constants express the stated logarithmic edge and cube-root rank orders. -/
theorem eventually_logarithmic_rank_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → G.IsRegularOfDegree 3 → DyadicFree G →
        ∃ J : G.Subgraph, J.coe.Connected ∧ (Nat.card J.edgeSet : ℝ) < log₂ n ∧
          C * (log₂ n / log₂ (log₂ n)) ^ (1 / 3 : ℝ) < (cycleRank J.coe : ℝ) := by
  refine ⟨(1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (1 / 3 : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_logarithmic_rank_witness, eventually_ge_atTop 4] with n hw hn G _ hc h3 hf
  obtain ⟨J, hJc, hJe, _, hJr⟩ := hw G hc h3 hf
  refine ⟨J, hJc, hJe, lt_of_le_of_lt ?_ hJr⟩
  have ht := (log₂_nat_bounds hn).1
  have hl : 1 ≤ log₂ (log₂ n) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < log₂ n)).mpr
    simpa using ht
  have hu : 0 < log₂ (log₂ n + 2) := Real.logb_pos (by norm_num) (by linarith)
  have hlog : log₂ (log₂ n + 2) ≤ 2 * log₂ (log₂ n) := by
    have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by linarith : 0 < log₂ n + 2) (show log₂ n + 2 ≤ log₂ n ^ 2 by nlinarith)
    simpa [log₂, Real.logb_pow] using he
  have hdiv : (1 / 2 : ℝ) * (log₂ n / log₂ (log₂ n)) ≤ log₂ n / log₂ (log₂ n + 2) := by
    apply (le_div_iff₀ hu).mpr
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ log₂ n / (2 * log₂ (log₂ n)) by positivity)
    field_simp at hm ⊢
    nlinarith
  have hr := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (1 / 2) * (log₂ n / log₂ (log₂ n)))
    hdiv (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity)] at hr
  nlinarith

end ErdosGyarfas
