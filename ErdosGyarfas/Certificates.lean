import Mathlib.Tactic

/-! Exact rational comparisons used in the cycle certificates. -/

namespace ErdosGyarfas

noncomputable def intervalEndpointOne (H : ℝ) : ℝ :=
  ((3267 / 80 : ℝ) * H ^ 2 + (729 / 4 : ℝ) * H) / 36864

noncomputable def intervalEndpointTwo (H : ℝ) : ℝ :=
  ((2943 / 80 : ℝ) * H ^ 2 + (729 / 32 : ℝ) * H) / 36864

theorem interval_endpoints_lt {H : ℝ} (hH : 0 ≤ H) (hHmax : H < 136 / 5) :
    intervalEndpointOne H < 31 / 32 ∧ intervalEndpointTwo H < 31 / 32 := by
  have hsq : H ^ 2 < (136 / 5 : ℝ) ^ 2 := by nlinarith
  dsimp [intervalEndpointOne, intervalEndpointTwo]
  constructor <;> nlinarith

theorem sparse_error_ratio_lt {E η : ℝ} (hE : E < 1 / 1024) (hη : η < 1 / 8) :
    E / (1 - η) < 1 / 896 := by
  apply (div_lt_iff₀ (by linarith : 0 < 1 - η)).mpr
  linarith

/-- Once the counting identity and estimates hold, the lower bound for cycles is positive. -/
theorem cycle_count_lower_bound {T D c E η : ℝ} {q : ℕ} (hq : 0 < q)
    (hη : η < 1) (hE : E < 1 - η)
    (ht : (1 - η) * (2 : ℝ) ^ q ≤ T)
    (hd : D / T ≤ E / (1 - η)) (hc : T - D = 2 * q * c) :
    (1 - η - E) * (2 : ℝ) ^ q / (2 * q) ≤ c ∧ 0 < c := by
  have hηpos : 0 < 1 - η := by linarith
  have hpow : 0 < (2 : ℝ) ^ q := pow_pos (by norm_num) _
  have hT : 0 < T := lt_of_lt_of_le (mul_pos hηpos hpow) ht
  have hratio : 0 < 1 - E / (1 - η) := by
    have := (div_lt_one hηpos).mpr hE
    linarith
  have hD : D ≤ E / (1 - η) * T := (div_le_iff₀ hT).mp hd
  have hcomp := mul_le_mul_of_nonneg_left ht (le_of_lt hratio)
  have he : (1 - E / (1 - η)) * ((1 - η) * (2 : ℝ) ^ q) =
      (1 - η - E) * (2 : ℝ) ^ q := by field_simp; ring
  rw [he] at hcomp
  have hcount : (1 - η - E) * (2 : ℝ) ^ q ≤ 2 * q * c := by
    nlinarith
  have hqpos : 0 < (2 * q : ℝ) := by positivity
  constructor
  · exact (div_le_iff₀ hqpos).mpr (by nlinarith [hcount])
  · have hleft : 0 < (1 - η - E) * (2 : ℝ) ^ q := mul_pos (by linarith) hpow
    nlinarith

end ErdosGyarfas
