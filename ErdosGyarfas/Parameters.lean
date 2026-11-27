import ErdosGyarfas.Statements

/-! Exact parameter calculations for girth and dyadic lengths. -/

namespace ErdosGyarfas

theorem halfGirth_bounds {g : ℕ} (hg : 3 ≤ g) :
    1 ≤ halfGirth g ∧ g - 2 ≤ 2 * halfGirth g ∧ 2 * halfGirth g < g := by
  dsimp [halfGirth]
  omega

theorem roundPowerTwo_bounds {x : ℝ} (hx : 1 ≤ x) :
    x ≤ (roundPowerTwo x : ℝ) ∧ (roundPowerTwo x : ℝ) < 2 * x := by
  have hxpos : 0 < x := by linarith
  have hlog : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have he : (roundPowerTwo x : ℝ) = (2 : ℝ) ^ (⌈Real.logb 2 x⌉₊ : ℝ) := by
    simp [roundPowerTwo, log₂, Real.rpow_natCast]
  constructor
  · rw [he]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hxpos).mp (Nat.le_ceil _)
  · rw [he]
    calc
      (2 : ℝ) ^ (⌈Real.logb 2 x⌉₊ : ℝ) < (2 : ℝ) ^ (Real.logb 2 x + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one hlog)
      _ = 2 * x := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hxpos,
          Real.rpow_one, mul_comm]

theorem roundPowerTwo_isDyadic {x : ℝ} (hx : 2 < x) : IsDyadic (roundPowerTwo x) := by
  refine ⟨⌈log₂ x⌉₊, ?_, rfl⟩
  have hlog : (1 : ℝ) < log₂ x := by
    change 1 < Real.logb 2 x
    apply (Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).mpr
    simpa using hx
  apply Nat.add_one_le_ceil_iff.mpr
  simpa using hlog

theorem dyadic_in_even_interval {t : ℝ} (ht : 6 ≤ t) :
    ∃ q : ℕ, IsDyadic q ∧ 2 * t + 4 ≤ (q : ℝ) ∧ (q : ℝ) < (16 / 3 : ℝ) * t := by
  have hb := roundPowerTwo_bounds (x := 2 * t + 4) (by linarith)
  exact ⟨roundPowerTwo (2 * t + 4), roundPowerTwo_isDyadic (by linarith), hb.1,
    lt_of_lt_of_le hb.2 (by linarith)⟩

/-- The interval alone suffices for the dyadic conclusion, without a connectivity assumption. -/
theorem dyadic_cycle_of_even_interval {V : Type*} (G : SimpleGraph V) {t : ℝ} (ht : 6 ≤ t)
    (hc : ∀ q : ℕ, Even q → 2 * t + 4 ≤ (q : ℝ) →
      (q : ℝ) < (16 / 3 : ℝ) * t → HasCycleLength G q) :
    ∃ q, IsDyadic q ∧ HasCycleLength G q := by
  obtain ⟨q, hq, hlo, hhi⟩ := dyadic_in_even_interval ht
  exact ⟨q, hq, hc q hq.even hlo hhi⟩

end ErdosGyarfas
