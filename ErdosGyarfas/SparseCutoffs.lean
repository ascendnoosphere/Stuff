import ErdosGyarfas.AdaptiveParameters
import ErdosGyarfas.SparseCollisionCertificate
import ErdosGyarfas.RankParameters

/-! The adaptive cutoff satisfies the gap and finite-power inequalities in the sparse cycle certificate. -/

namespace ErdosGyarfas

theorem sparse_delta_bounds {n q h : ℕ} (c : ℝ) (hc : 64 ≤ c) (ht : 2 ≤ log₂ n)
    (hh : 64 * c ≤ (h : ℝ)) (hq : 2 * (h : ℝ) * log₂ n ≤ (q : ℝ)) :
    0 < intervalDelta n q ∧ intervalDelta n q * h ≤ 1 ∧ intervalDelta n q ≤ 1 / (64 * c) := by
  have hcpos : 0 < c := by linarith
  have hhpos : (0 : ℝ) < h := by nlinarith
  have htpos : 0 < log₂ n := by linarith
  have hqpos : (0 : ℝ) < q := (mul_pos (mul_pos (by norm_num) hhpos) htpos).trans_le hq
  refine ⟨div_pos (by linarith) hqpos, ?_, ?_⟩
  · change (2 * log₂ n / (q : ℝ)) * h ≤ 1
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hqpos).mpr
    nlinarith only [hq]
  · change 2 * log₂ n / (q : ℝ) ≤ 1 / (64 * c)
    apply (div_le_div_iff₀ hqpos (by positivity : 0 < 64 * c)).mpr
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2 * log₂ n by linarith)
    nlinarith only [hm, hq]

theorem adaptiveCutoff_exp_form (n q : ℕ) :
    adaptiveCutoff n q = 2 * Real.exp (-intervalDelta n q * Real.log 2) := by
  unfold adaptiveCutoff
  rw [Real.rpow_def_of_pos (by norm_num)]
  rw [show Real.log 2 * (1 - intervalDelta n q) = Real.log 2 + (-intervalDelta n q * Real.log 2) by ring,
    Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem adaptiveCutoff_core_gap {n q : ℕ} (c : ℝ) (hc : 64 ≤ c)
    (hd : 0 < intervalDelta n q) (hdc : intervalDelta n q ≤ 1 / (64 * c)) :
    (2 - 1 / c) + 1 / (2 * c) ≤ adaptiveCutoff n q ∧ adaptiveCutoff n q < 2 := by
  have hcpos : 0 < c := by linarith
  have hlog : Real.log 2 < 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  have hlo : 2 * (1 - intervalDelta n q * Real.log 2) ≤ adaptiveCutoff n q := by
    rw [adaptiveCutoff_exp_form]
    have he := Real.add_one_le_exp (-intervalDelta n q * Real.log 2)
    linarith
  have hdlog := mul_le_mul_of_nonneg_left hlog.le hd.le
  have hd64 : intervalDelta n q ≤ (1 / c) / 64 := by
    convert hdc using 1; ring
  have hdiv : 1 / (2 * c) = (1 / c) / 2 := by ring
  constructor
  · rw [hdiv]
    have hi : 0 ≤ 1 / c := by positivity
    nlinarith only [hlo, hdlog, hd64, hi]
  · change (2 : ℝ) ^ (1 - intervalDelta n q) < 2
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

theorem adaptiveCutoff_inverse_ratio (n q : ℕ) :
    2 / adaptiveCutoff n q = (2 : ℝ) ^ intervalDelta n q := by
  calc
    _ = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (1 - intervalDelta n q) := by rw [Real.rpow_one]; rfl
    _ = (2 : ℝ) ^ (1 - (1 - intervalDelta n q)) := (Real.rpow_sub (by norm_num) _ _).symm
    _ = _ := by congr 1; ring

theorem adaptiveCutoff_extra_factor_le {n q h : ℕ} (hdh : intervalDelta n q * h ≤ 1) :
    (2 / adaptiveCutoff n q) ^ (2 * h) ≤ (4 : ℝ) := by
  rw [adaptiveCutoff_inverse_ratio, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he : intervalDelta n q * ((2 * h : ℕ) : ℝ) ≤ 2 := by
    push_cast
    nlinarith only [hdh]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he).trans_eq (by norm_num)

theorem adaptiveCutoff_sparse_power_bounds {n q h : ℕ} (b : ℝ)
    (hdh : intervalDelta n q * h ≤ 1) :
    (b / adaptiveCutoff n q) ^ (2 * h) ≤ 4 * ((b / 2) ^ h) ^ 2 ∧
      (2 / adaptiveCutoff n q ^ 2) ^ h ≤ 4 * (2 : ℝ)⁻¹ ^ h := by
  have hαp : 0 < adaptiveCutoff n q := Real.rpow_pos_of_pos (by norm_num) _
  have hextra := adaptiveCutoff_extra_factor_le hdh
  constructor
  · have he : b / adaptiveCutoff n q = (b / 2) * (2 / adaptiveCutoff n q) := by field_simp
    rw [he, mul_pow, show (b / 2) ^ (2 * h) = ((b / 2) ^ h) ^ 2 by rw [← pow_mul]; congr 1; omega]
    exact (mul_le_mul_of_nonneg_left hextra (sq_nonneg _)).trans_eq (mul_comm _ _)
  · have he : 2 / adaptiveCutoff n q ^ 2 = (2 : ℝ)⁻¹ * (2 / adaptiveCutoff n q) ^ 2 := by field_simp; ring
    rw [he, mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left hextra (by positivity)).trans_eq (mul_comm _ _)

theorem adaptiveCutoff_sparse_gap_bound {n q : ℕ} (c : ℝ) (hc : 64 ≤ c)
    (hd : 0 < intervalDelta n q) (hdc : intervalDelta n q ≤ 1 / (64 * c)) :
    2 - 1 / c < adaptiveCutoff n q ∧
      1 / (1 - (2 - 1 / c) / adaptiveCutoff n q) ≤ 4 * c := by
  have hcpos : 0 < c := by linarith
  obtain ⟨hgap, hα2⟩ := adaptiveCutoff_core_gap c hc hd hdc
  have hi : 1 / c ≤ (1 / 64 : ℝ) := by gcongr
  have hαp : 0 < adaptiveCutoff n q := Real.rpow_pos_of_pos (by norm_num) _
  have hgap0 : 0 < adaptiveCutoff n q - (2 - 1 / c) := by
    have hp : 0 < 1 / (2 * c) := by positivity
    linarith
  refine ⟨by linarith, ?_⟩
  have hden : 0 < 1 - (2 - 1 / c) / adaptiveCutoff n q := by
    have hh := (div_lt_one hαp).mpr (show 2 - 1 / c < adaptiveCutoff n q by linarith)
    linarith
  have he : 1 / (1 - (2 - 1 / c) / adaptiveCutoff n q) =
      adaptiveCutoff n q / (adaptiveCutoff n q - (2 - 1 / c)) := by
    field_simp
    ring
  rw [he]
  apply (div_le_iff₀ hgap0).mpr
  have hm := mul_le_mul_of_nonneg_left (show 1 / (2 * c) ≤ adaptiveCutoff n q - (2 - 1 / c) by linarith)
    (show 0 ≤ 4 * c by positivity)
  have hceq : 4 * c * (1 / (2 * c)) = 2 := by field_simp; ring
  rw [hceq] at hm
  linarith

theorem sparseTraceError_lt_eighth {n q h : ℕ} (hn : 4 ≤ n) (ht : 2 ≤ log₂ n)
    (hh : 4 ≤ h) (hq : 2 * (h : ℝ) * log₂ n ≤ (q : ℝ)) (heven : Even q) :
    sparseTraceError n q < 1 / 8 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨k, hk⟩ := heven
  have hqeq : q = 2 * k := by omega
  have hqr : (q : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hqeq
  have hhr : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hm := mul_le_mul_of_nonneg_right hhr (show 0 ≤ log₂ n by linarith)
  have hexp : log₂ n + 4 < (k : ℝ) := by nlinarith
  have hleft : (2 : ℝ) ^ (log₂ n + 4) = 16 * n := by
    rw [Real.rpow_add (by norm_num)]
    change (2 : ℝ) ^ Real.logb 2 (n : ℝ) * 2 ^ (4 : ℝ) = _
    rw [Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    norm_num
    ring
  have hpower := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
  rw [hleft, Real.rpow_natCast] at hpower
  unfold sparseTraceError
  rw [show q / 2 = k by omega, inv_pow, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k)).mpr
  nlinarith

theorem sparseRadius_ge_core_scale {n R : ℕ} (hn : 4 ≤ n) (hR : 3 ≤ R) :
    64 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (sparseRadius n R : ℝ) := by
  let u := log₂ (log₂ n + 2)
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  have ht := (log₂_nat_bounds hn).1
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hc0 : 0 ≤ c := by linarith
  have hu : 2 ≤ u := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < log₂ n + 2)).mpr
    norm_num
    linarith
  have hlu : 2 ≤ log₂ (u + 2) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < u + 2)).mpr
    norm_num
    linarith
  have hlc : 1 ≤ log₂ (c + 1) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < c + 1)).mpr
    norm_num
    linarith
  have hbr : 16 ≤ u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10 := by linarith
  have he := Nat.le_ceil (4 * c * (u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10))
  have hm := mul_le_mul_of_nonneg_left hbr (show 0 ≤ 4 * c by positivity)
  change 64 * c ≤ _
  change _ ≤ (sparseRadius n R : ℝ) at he
  linarith

theorem sparseLength_parameter_bounds {n R : ℕ} (hn : 4 ≤ n) (hR : 3 ≤ R) :
    2 * (sparseRadius n R : ℝ) * log₂ n ≤ (sparseLength n R : ℝ) ∧
      (sparseLength n R : ℝ) < 4 * (sparseRadius n R : ℝ) * log₂ n ∧
      Even (sparseLength n R) ∧ 4 * sparseRadius n R ≤ sparseLength n R := by
  have ht := (log₂_nat_bounds hn).1
  have hh := sparseRadius_pos ht hR
  have hhr : (1 : ℝ) ≤ sparseRadius n R := by exact_mod_cast hh
  have he := roundPowerTwo_bounds (show 1 ≤ 2 * (sparseRadius n R : ℝ) * log₂ n by nlinarith)
  change 2 * (sparseRadius n R : ℝ) * log₂ n ≤ (sparseLength n R : ℝ) ∧ _ at he
  have hu : (sparseLength n R : ℝ) < 2 * (2 * (sparseRadius n R : ℝ) * log₂ n) := he.2
  refine ⟨he.1, by nlinarith only [hu], (sparseLength_isDyadic ht hR).even, ?_⟩
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * (sparseRadius n R : ℝ) by positivity)
  have hb : (4 : ℝ) * (sparseRadius n R : ℝ) ≤ (sparseLength n R : ℝ) := by nlinarith only [hm, he.1]
  exact_mod_cast hb

end ErdosGyarfas
