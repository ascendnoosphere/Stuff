import ErdosGyarfas.IntervalCertificate
import Mathlib.Data.Complex.ExponentialBounds

/-! Exact parameters for the smaller-girth cycle interval. -/

namespace ErdosGyarfas

noncomputable def intervalCutoff : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ)

noncomputable def intervalDelta (n q : ℕ) : ℝ := 2 * log₂ n / q

noncomputable def adaptiveCutoff (n q : ℕ) : ℝ := (2 : ℝ) ^ (1 - intervalDelta n q)

theorem intervalCutoff_square : intervalCutoff ^ 2 = 2 * Real.sqrt 2 := by
  unfold intervalCutoff
  rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num only [show (3 / 4 : ℝ) * 2 = 1 + 1 / 2 by norm_num]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem intervalCutoff_bounds : 0 < intervalCutoff ∧ 2 < intervalCutoff ^ 2 ∧ intervalCutoff < 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsnonneg := Real.sqrt_nonneg 2
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_, ?_⟩
  · rw [intervalCutoff_square]
    nlinarith
  · change (2 : ℝ) ^ (3 / 4 : ℝ) < 2
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

theorem intervalCutoff_coefficient : spectralCoefficient intervalCutoff = (3 + Real.sqrt 2) / 2 := by
  unfold spectralCoefficient
  rw [intervalCutoff_square]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos := Real.sqrt_nonneg 2
  have hd : 2 * Real.sqrt 2 - 2 ≠ 0 := by nlinarith
  apply (div_eq_iff hd).mpr
  nlinarith

theorem intervalCutoff_coefficient_lt : spectralCoefficient intervalCutoff < 9 / 4 := by
  rw [intervalCutoff_coefficient]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem log₂_six_bounds : (5 / 2 : ℝ) < log₂ 6 ∧ log₂ 6 < 13 / 5 := by
  have hp (a : ℝ) : (0 : ℝ) < 2 ^ a := Real.rpow_pos_of_pos (by norm_num) _
  have hlow : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = 32 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hhigh : ((2 : ℝ) ^ (13 / 5 : ℝ)) ^ 5 = 8192 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · apply (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 6)).mpr
    nlinarith [hp (5 / 2)]
  · apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 6)).mpr
    by_contra hn
    have hpow := pow_le_pow_left₀ (le_of_lt (hp (13 / 5))) (le_of_not_gt hn) 5
    rw [hhigh] at hpow
    norm_num at hpow

theorem intervalScale_bounds {n : ℕ} (hn : 2 ^ 64 ≤ n) :
    64 ≤ log₂ n ∧ 6 ≤ log₂ (log₂ n) ∧ 27 < intervalScale n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : 64 ≤ log₂ n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hnpos).mpr
    norm_num
    exact hn
  have hl : 6 ≤ log₂ (log₂ n) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < log₂ n)).mpr
    norm_num
    exact ht
  have hlog : log₂ 6 ≤ log₂ (log₂ (log₂ n)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hl
  refine ⟨ht, hl, ?_⟩
  dsimp [intervalScale]
  linarith [log₂_six_bounds.1]

theorem interval_halfGirth_ge_scale {n g : ℕ} (hn : 2 ^ 64 ≤ n)
    (hg : ⌈4 * log₂ (log₂ n) + 4 * log₂ (log₂ (log₂ n)) + 22⌉₊ ≤ g) :
    intervalScale n ≤ (halfGirth g : ℝ) := by
  have hH := (intervalScale_bounds hn).2.2
  have hceil := Nat.le_ceil (4 * log₂ (log₂ n) + 4 * log₂ (log₂ (log₂ n)) + 22)
  have hgc : (⌈4 * log₂ (log₂ n) + 4 * log₂ (log₂ (log₂ n)) + 22⌉₊ : ℝ) ≤ (g : ℝ) := by
    exact_mod_cast hg
  have hg3 : 3 ≤ g := by
    have hr : (3 : ℝ) ≤ g := by dsimp [intervalScale] at hH; linarith
    exact_mod_cast hr
  have hh := (halfGirth_bounds hg3).2.1
  have hround : (g : ℝ) - 2 ≤ 2 * (halfGirth g : ℝ) := by
    have he : ((g - 2 : ℕ) : ℝ) ≤ ((2 * halfGirth g : ℕ) : ℝ) := by exact_mod_cast hh
    simpa only [Nat.cast_sub (by omega : 2 ≤ g), Nat.cast_ofNat, Nat.cast_mul] using he
  dsimp [intervalScale]
  linarith

theorem intervalDelta_bounds {n q : ℕ} (hn : 2 ^ 64 ≤ n)
    (hq : log₂ n * intervalScale n ≤ (q : ℝ)) :
    0 < intervalDelta n q ∧ intervalDelta n q ≤ 2 / intervalScale n ∧ intervalDelta n q < 1 / 12 := by
  obtain ⟨ht, _, hH⟩ := intervalScale_bounds hn
  have htpos : 0 < log₂ n := by linarith
  have hHpos : 0 < intervalScale n := by linarith
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos htpos hHpos) hq
  have hδpos : 0 < intervalDelta n q := div_pos (by linarith) hqpos
  have hδH : intervalDelta n q ≤ 2 / intervalScale n := by
    exact (div_le_div_iff₀ hqpos hHpos).mpr (by nlinarith)
  refine ⟨hδpos, hδH, lt_of_le_of_lt hδH ?_⟩
  apply (div_lt_iff₀ hHpos).mpr
  linarith

theorem adaptiveCutoff_bounds {n q : ℕ} (hn : 2 ^ 64 ≤ n)
    (hq : log₂ n * intervalScale n ≤ (q : ℝ)) :
    intervalCutoff < adaptiveCutoff n q ∧ adaptiveCutoff n q < 2 := by
  have hδ := intervalDelta_bounds hn hq
  constructor
  · change (2 : ℝ) ^ (3 / 4 : ℝ) < (2 : ℝ) ^ (1 - intervalDelta n q)
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [hδ.2.2])
  · change (2 : ℝ) ^ (1 - intervalDelta n q) < 2
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [hδ.1])

theorem adaptive_exact_cancellation {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (heven : Even q) :
    (n : ℝ) * (adaptiveCutoff n q / 2) ^ (q / 2) = 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨k, hk⟩ := heven
  have hqeq : q = 2 * k := by omega
  have hkpos : k ≠ 0 := by omega
  have hc : adaptiveCutoff n q / 2 = (2 : ℝ) ^ (-intervalDelta n q) := by
    unfold adaptiveCutoff
    rw [show 1 - intervalDelta n q = -intervalDelta n q + 1 by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  rw [hc, show q / 2 = k by omega, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he : -intervalDelta n q * (k : ℝ) = -log₂ n := by
    unfold intervalDelta
    rw [hqeq, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  rw [he]
  have hnexp : (n : ℝ) = (2 : ℝ) ^ log₂ n :=
    (Real.rpow_logb (by norm_num) (by norm_num) hnpos).symm
  calc
    _ = (2 : ℝ) ^ log₂ n * 2 ^ (-log₂ n) := congrArg (fun z : ℝ => z * 2 ^ (-log₂ n)) hnexp
    _ = (2 : ℝ) ^ (log₂ n + -log₂ n) := (Real.rpow_add (by norm_num) _ _).symm
    _ = 1 := by simp

theorem interval_eta_lt {n q : ℕ} (hn : 2 ^ 64 ≤ n) (heven : Even q)
    (hq : log₂ n * intervalScale n ≤ (q : ℝ)) :
    2 * (n : ℝ) / (2 : ℝ) ^ (q / 2) < 1 / 32 := by
  obtain ⟨ht, _, hH⟩ := intervalScale_bounds hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨k, hk⟩ := heven
  have hqeq : q = 2 * k := by omega
  have hqr : (q : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hqeq
  have hprod := mul_lt_mul_of_pos_left hH (by linarith : 0 < log₂ n)
  have hexp : log₂ n + 6 < (k : ℝ) := by nlinarith
  have hleft : (2 : ℝ) ^ (log₂ n + 6) = 64 * n := by
    rw [Real.rpow_add (by norm_num)]
    change (2 : ℝ) ^ Real.logb 2 (n : ℝ) * 2 ^ (6 : ℝ) = _
    rw [Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    norm_num
    ring
  have hpower := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
  rw [hleft, Real.rpow_natCast] at hpower
  rw [show q / 2 = k by omega]
  apply (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k)).mpr
  nlinarith

theorem log_two_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

theorem rpow_quarter_lt : (2 : ℝ) ^ (1 / 4 : ℝ) < 6 / 5 := by
  have he : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hn
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5) (le_of_not_gt hn) 4
  rw [he] at hpow
  norm_num at hpow

end ErdosGyarfas
