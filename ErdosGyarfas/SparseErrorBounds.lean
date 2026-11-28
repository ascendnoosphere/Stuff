import ErdosGyarfas.SparseCutoffs

/-! Logarithmic and exponential estimates for the sparse-rank error bound. -/

namespace ErdosGyarfas

theorem log₂_add_two_le_self {u : ℝ} (hu : 2 ≤ u) : log₂ (u + 2) ≤ u := by
  have hp : 0 < u + 2 := by linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0 : ℝ) < 4))
  rw [Real.log_div hp.ne' (by norm_num)] at ht
  have hln : (2 / 3 : ℝ) < Real.log 2 := log_two_gt_two_thirds
  have hfour : log₂ (4 : ℝ) = 2 := by
    have he := Real.logb_pow (2 : ℝ) 2 2
    norm_num at he
    exact he
  have hd : log₂ (u + 2) - log₂ 4 ≤ u - 2 := by
    unfold log₂ Real.logb
    rw [← sub_div]
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ Real.log 2 - 1 / 4 by linarith)]
  linarith

theorem log₂_add_one_le_sqrt {c : ℝ} (hc : 64 ≤ c) : log₂ (c + 1) ≤ Real.sqrt c := by
  let x := Real.sqrt c
  have hx0 : 0 ≤ x := Real.sqrt_nonneg c
  have hx2 : x ^ 2 = c := Real.sq_sqrt (by linarith)
  have hx8 : 8 ≤ x := by nlinarith
  have hxp : 0 < x := by linarith
  have hln := log_two_gt_two_thirds
  have ht := Real.log_le_sub_one_of_pos (div_pos hxp (by norm_num : (0 : ℝ) < 8))
  rw [Real.log_div hxp.ne' (by norm_num)] at ht
  have height : log₂ (8 : ℝ) = 3 := by
    have he := Real.logb_pow (2 : ℝ) 2 3
    norm_num at he
    exact he
  have hd : log₂ x - log₂ 8 ≤ (x - 8) / 4 := by
    unfold log₂ Real.logb
    rw [← sub_div]
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx8) (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by linarith : 0 < c + 1) (show c + 1 ≤ 2 * x ^ 2 by nlinarith)
  have he' : log₂ (c + 1) ≤ 1 + 2 * log₂ x := by
    change Real.logb 2 (c + 1) ≤ 1 + 2 * Real.logb 2 x
    convert he using 1
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
    norm_num
  change log₂ (c + 1) ≤ x
  nlinarith only [he', hd, height, hx8]

theorem sparseRadius_le_sqrt_core_scale {n R : ℕ} (hn : 4 ≤ n) (hR : 3 ≤ R) :
    (sparseRadius n R : ℝ) ≤
      4 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * Real.sqrt (16 * ((R - 1 : ℕ) : ℝ) ^ 2) *
        (log₂ (log₂ n + 2) + 2) := by
  let u := log₂ (log₂ n + 2)
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let x := Real.sqrt c
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hc0 : 0 ≤ c := by linarith
  have hx2 : x ^ 2 = c := Real.sq_sqrt hc0
  have hx0 : 0 ≤ x := Real.sqrt_nonneg c
  have hx8 : 8 ≤ x := by nlinarith
  have ht := (log₂_nat_bounds hn).1
  have hu : 2 ≤ u := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < log₂ n + 2)).mpr
    norm_num
    linarith
  have hlu : log₂ (u + 2) ≤ u := log₂_add_two_le_self hu
  have hlc : log₂ (c + 1) ≤ x := log₂_add_one_le_sqrt hc64
  have hnonneg : 0 ≤ 4 * c * (u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10) := by
    have h1 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ u + 2 by linarith)
    have h2 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ c + 1 by linarith)
    change 0 ≤ 4 * c * (u + Real.logb 2 (u + 2) + 2 * Real.logb 2 (c + 1) + 10)
    positivity
  have hceil := Nat.ceil_lt_add_one hnonneg
  change (sparseRadius n R : ℝ) < _ at hceil
  have hbr : u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10 ≤ 2 * u + 2 * x + 10 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbr (show 0 ≤ 4 * c by positivity)
  have hxu : 12 ≤ (x - 2) * u := by
    nlinarith [mul_nonneg (show 0 ≤ x - 8 by linarith) (show 0 ≤ u - 2 by linarith)]
  have hcu := mul_nonneg hc0 (show 0 ≤ (x - 2) * u - 12 by linarith)
  change (sparseRadius n R : ℝ) ≤ 4 * c * x * (u + 2)
  nlinarith only [hceil, hmul, hcu, hc64]

theorem core_amplitude_le_rpow (c : ℝ) (hc : 64 ≤ c) (h : ℕ) :
    (((2 - 1 / c) / 2) ^ h : ℝ) ≤ (2 : ℝ) ^ (-(h : ℝ) / (2 * c)) := by
  have hcpos : 0 < c := by linarith
  have hi : 1 / c ≤ (1 / 64 : ℝ) := by gcongr
  have hb0 : 0 ≤ (2 - 1 / c) / 2 := by linarith
  have hx : 0 ≤ 1 / (2 * c) := by positivity
  have hlog : Real.log 2 ≤ 1 := by
    have he := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hlexp : Real.exp (-1 / (2 * c)) ≤ (2 : ℝ) ^ (-1 / (2 * c)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_left hlog hx
    calc
      _ = -(1 / (2 * c) * 1) := by ring
      _ ≤ -(1 / (2 * c) * Real.log 2) := neg_le_neg he
      _ = _ := by ring
  have hbase : (2 - 1 / c) / 2 ≤ (2 : ℝ) ^ (-1 / (2 * c)) := by
    have he := (Real.add_one_le_exp (-1 / (2 * c))).trans hlexp
    convert he using 1; ring
  calc
    _ ≤ ((2 : ℝ) ^ (-1 / (2 * c))) ^ h := pow_le_pow_left₀ hb0 hbase h
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

theorem two_rpow_nat_mul_log₂ (x : ℝ) (hx : 0 < x) (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) * log₂ x) = x ^ k := by
  change (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 x) = x ^ k
  rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hx, Real.rpow_natCast]

theorem sparse_amplitude_denominator_bound {n R : ℕ} (hn : 4 ≤ n) (hR : 3 ≤ R) :
    let t := log₂ n
    let u := log₂ (t + 2)
    let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
    (((2 - 1 / c) / 2) ^ sparseRadius n R : ℝ) ≤
      1 / ((2 : ℝ) ^ 20 * (t + 2) ^ 2 * (u + 2) ^ 2 * (c + 1) ^ 4) := by
  let t := log₂ n
  let u := log₂ (t + 2)
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let B := u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hcpos : 0 < c := by linarith
  have ht : 2 ≤ t := (log₂_nat_bounds hn).1
  have hu : 2 ≤ u := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < t + 2)).mpr
    norm_num
    linarith
  have hlower : 4 * c * B ≤ (sparseRadius n R : ℝ) := Nat.le_ceil _
  have he : 2 * B ≤ (sparseRadius n R : ℝ) / (2 * c) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * c)).mpr
    nlinarith only [hlower]
  have hpu : (2 : ℝ) ^ (2 * u) = (t + 2) ^ 2 := two_rpow_nat_mul_log₂ (t + 2) (by linarith) 2
  have hplu : (2 : ℝ) ^ (2 * log₂ (u + 2)) = (u + 2) ^ 2 := two_rpow_nat_mul_log₂ (u + 2) (by linarith) 2
  have hplc : (2 : ℝ) ^ (4 * log₂ (c + 1)) = (c + 1) ^ 4 := two_rpow_nat_mul_log₂ (c + 1) (by linarith) 4
  have hpow : (2 : ℝ) ^ (2 * B) = (2 : ℝ) ^ 20 * (t + 2) ^ 2 * (u + 2) ^ 2 * (c + 1) ^ 4 := by
    rw [show 2 * B = (20 : ℝ) + 2 * u + 2 * log₂ (u + 2) + 4 * log₂ (c + 1) by dsimp [B]; ring]
    simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hpu, hplu, hplc]
    norm_num only [show (20 : ℝ) = (20 : ℕ) by norm_num, Real.rpow_natCast]
  change (((2 - 1 / c) / 2) ^ sparseRadius n R : ℝ) ≤ _
  calc
    _ ≤ (2 : ℝ) ^ (-(sparseRadius n R : ℝ) / (2 * c)) := core_amplitude_le_rpow c hc64 _
    _ ≤ (2 : ℝ) ^ (-(2 * B)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simpa only [neg_div] using neg_le_neg he)
    _ = _ := by rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hpow, one_div]

theorem core_inverse_power_bound (c : ℝ) (hc : 64 ≤ c) (h : ℕ) (hh : 64 * c ≤ (h : ℝ)) :
    (2 : ℝ)⁻¹ ^ h * c ^ 4 ≤ ((2 - 1 / c) / 2) ^ h := by
  have hcpos : 0 < c := by linarith
  have hi : 1 / c ≤ (1 / 64 : ℝ) := by gcongr
  have hbp : 0 < 2 - 1 / c := by linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt 2 ≤ 2 - 1 / c := by nlinarith [Real.sqrt_nonneg 2]
  have hclog : log₂ c ≤ Real.sqrt c :=
    (Real.logb_le_logb_of_le (by norm_num) hcpos (show c ≤ c + 1 by linarith)).trans (log₂_add_one_le_sqrt hc)
  have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hcpos.le
  have hsc : Real.sqrt c ≤ c := by nlinarith [Real.sqrt_nonneg c]
  have hexp : 4 * log₂ c ≤ (h : ℝ) / 2 := by linarith
  have hpow : c ^ 4 ≤ (2 - 1 / c) ^ h := by
    calc
      _ = (2 : ℝ) ^ (4 * log₂ c) := (two_rpow_nat_mul_log₂ c hcpos 4).symm
      _ ≤ (2 : ℝ) ^ ((h : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = Real.sqrt 2 ^ h := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hb h
  have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (2 : ℝ)⁻¹ ^ h by positivity)
  have he : (2 : ℝ)⁻¹ ^ h * (2 - 1 / c) ^ h = ((2 - 1 / c) / 2) ^ h := by
    rw [← mul_pow]
    congr 1
    ring
  rwa [he] at hm

theorem sparse_amplitude_le_inverse_core {n R : ℕ} (hn : 4 ≤ n) (hR : 3 ≤ R) :
    let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
    (((2 - 1 / c) / 2) ^ sparseRadius n R : ℝ) ≤ 1 / (64 * c) := by
  let t := log₂ n
  let u := log₂ (t + 2)
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hc0 : 0 ≤ c := by linarith
  have ht : 2 ≤ t := (log₂_nat_bounds hn).1
  have hu : 2 ≤ u := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < t + 2)).mpr
    norm_num
    linarith
  have ht2 : (1 : ℝ) ≤ (t + 2) ^ 2 := by nlinarith
  have hu2 : (1 : ℝ) ≤ (u + 2) ^ 2 := by nlinarith
  have hc4 : c ≤ (c + 1) ^ 4 := (show c ≤ c + 1 by linarith).trans
    (le_self_pow₀ (by linarith : 1 ≤ c + 1) (by norm_num : (4 : ℕ) ≠ 0))
  have hden : 64 * c ≤ (2 : ℝ) ^ 20 * (t + 2) ^ 2 * (u + 2) ^ 2 * (c + 1) ^ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ 20 * c := mul_le_mul_of_nonneg_right (by norm_num) hc0
      _ ≤ (2 : ℝ) ^ 20 * (c + 1) ^ 4 := mul_le_mul_of_nonneg_left hc4 (by positivity)
      _ = (2 : ℝ) ^ 20 * 1 * 1 * (c + 1) ^ 4 := by ring
      _ ≤ _ := by gcongr
  exact (sparse_amplitude_denominator_bound hn hR).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < 64 * c) hden)

theorem sparseCollisionError_lt_amplitude {n R h q : ℕ} (hn : 4 ≤ n) (hR : 3 ≤ R)
    (hh : 64 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (h : ℝ))
    (hq : 256 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (q : ℝ))
    (ha : (((2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) / 2) ^ h : ℝ) ≤
      1 / (64 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2))) :
    let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
    let a : ℝ := ((2 - 1 / c) / 2) ^ h
    sparseCollisionError n R h q (2 - 1 / c) < 4 * c * (q : ℝ) ^ 2 * a := by
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let a : ℝ := ((2 - 1 / c) / 2) ^ h
  let d := (2 : ℝ)⁻¹ ^ h
  have hRr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hsub : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  have hc64 : 64 ≤ c := by dsimp [c]; rw [hsub]; nlinarith
  have hcpos : 0 < c := by linarith
  have hRc : (R : ℝ) ≤ c := by dsimp [c]; rw [hsub]; nlinarith
  have hK : ((2 * R - 1 : ℕ) : ℝ) ≤ 2 * c := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * R), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hq256 : (256 : ℝ) ≤ q := by change 256 * c ≤ (q : ℝ) at hq; nlinarith
  have hqp : (0 : ℝ) < q := by linarith
  have hi : 1 / c ≤ (1 / 64 : ℝ) := by gcongr
  have hap : 0 < a := by dsimp [a]; apply pow_pos; linarith
  have hapos : 0 < c * (q : ℝ) ^ 2 * a := by positivity
  have ha1 : a ≤ 1 := by
    exact ha.trans ((div_le_one (by positivity : 0 < 64 * c)).mpr (by nlinarith))
  have hadiv : d / a ≤ 1 / c ^ 4 := by
    apply (div_le_div_iff₀ hap (pow_pos hcpos 4)).mpr
    simpa only [one_mul] using core_inverse_power_bound c hc64 h hh
  have hc2 : 1 ≤ c ^ 2 := by nlinarith
  have hc4 : c ^ 2 ≤ c ^ 4 := by simpa only [← pow_mul] using le_self_pow₀ hc2 (by norm_num : (2 : ℕ) ≠ 0)
  have hda2 : d / a ≤ 1 / c ^ 2 := hadiv.trans
    (div_le_div_of_nonneg_left (by norm_num) (pow_pos hcpos 2) hc4)
  have hda1 : d / a ≤ 1 := hda2.trans ((div_le_one (pow_pos hcpos 2)).mpr hc2)
  have h1 : 16 * c * a ≤ 1 / 4 := by
    have he := (le_div_iff₀ (by positivity : 0 < 64 * c)).mp ha
    nlinarith only [he]
  have h2 : 64 * a / (q : ℝ) ≤ 1 / 4 := by
    apply (div_le_iff₀ hqp).mpr
    nlinarith only [ha1, hq256]
  have h4 : (12 * c ^ 2 / (q : ℝ)) * (d / a) ≤ 1 / 4 := by
    calc
      _ ≤ (12 * c ^ 2 / (q : ℝ)) * (1 / c ^ 2) := mul_le_mul_of_nonneg_left hda2 (by positivity)
      _ = 12 / (q : ℝ) := by field_simp; ring
      _ ≤ _ := (div_le_iff₀ hqp).mpr (by linarith)
  have h5 : (3 * ((2 * R - 1 : ℕ) : ℝ) / ((n : ℝ) * q)) * (d / a) ≤ 1 / 4 := by
    calc
      _ ≤ (3 * ((2 * R - 1 : ℕ) : ℝ) / ((n : ℝ) * q)) * 1 := mul_le_mul_of_nonneg_left hda1 (by positivity)
      _ ≤ 6 * c / ((n : ℝ) * q) := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) * q)).mpr
        have hqc : 256 * c ≤ (q : ℝ) := hq
        have he := mul_le_mul hn4 hqc (by positivity : (0 : ℝ) ≤ 256 * c) (by positivity : (0 : ℝ) ≤ n)
        nlinarith only [he, hcpos]
  have hnorm : sparseCollisionError n R h q (2 - 1 / c) / (c * (q : ℝ) ^ 2 * a) =
      16 * c * a + 64 * a / q + 9 / 4 + (12 * c ^ 2 / q) * (d / a) +
        (3 * ((2 * R - 1 : ℕ) : ℝ) / ((n : ℝ) * q)) * (d / a) := by
    change (16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 + 64 * c * q * a ^ 2 +
      (9 * c / 4) * (q : ℝ) ^ 2 * a + 12 * c ^ 3 * q * d +
      3 * c * ((2 * R - 1 : ℕ) : ℝ) * ((q : ℝ) / n) * d) / (c * (q : ℝ) ^ 2 * a) = _
    field_simp
    ring
  have he : sparseCollisionError n R h q (2 - 1 / c) / (c * (q : ℝ) ^ 2 * a) < 4 := by
    rw [hnorm]
    linarith only [h1, h2, h4, h5]
  have hf := (div_lt_iff₀ hapos).mp he
  convert hf using 1; ring

theorem sparseCollisionError_lt_one_div_1024 {n R : ℕ} (hn : 4 ≤ n) (hR : 3 ≤ R) :
    let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
    sparseCollisionError n R (sparseRadius n R) (sparseLength n R) (2 - 1 / c) < 1 / 1024 := by
  let t := log₂ n
  let u := log₂ (t + 2)
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let x := Real.sqrt c
  let h := sparseRadius n R
  let q := sparseLength n R
  let a : ℝ := ((2 - 1 / c) / 2) ^ h
  let M := 1024 * c ^ 4 * (u + 2) ^ 2 * t ^ 2
  let den := (2 : ℝ) ^ 20 * (t + 2) ^ 2 * (u + 2) ^ 2 * (c + 1) ^ 4
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hcpos : 0 < c := by linarith
  have hx0 : 0 ≤ x := Real.sqrt_nonneg c
  have hx2 : x ^ 2 = c := Real.sq_sqrt hcpos.le
  have ht : 2 ≤ t := (log₂_nat_bounds hn).1
  have hu : 2 ≤ u := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < t + 2)).mpr
    norm_num
    linarith
  have hhr : 64 * c ≤ (h : ℝ) := sparseRadius_ge_core_scale hn hR
  have hbounds := sparseLength_parameter_bounds hn hR
  have hq4h : (4 : ℝ) * h ≤ (q : ℝ) := by exact_mod_cast hbounds.2.2.2
  have hq256 : 256 * c ≤ (q : ℝ) := by nlinarith only [hhr, hq4h]
  have hqu : (q : ℝ) ≤ 4 * (h : ℝ) * t := hbounds.2.1.le
  have hhu : (h : ℝ) ≤ 4 * c * x * (u + 2) := sparseRadius_le_sqrt_core_scale hn hR
  have hi : 1 / c ≤ (1 / 64 : ℝ) := by gcongr
  have ha0 : 0 ≤ a := by dsimp [a]; apply pow_nonneg; linarith
  have hE := sparseCollisionError_lt_amplitude hn hR hhr hq256 (sparse_amplitude_le_inverse_core hn hR)
  have hscale : 4 * c * (q : ℝ) ^ 2 * a ≤ M * a := by
    calc
      _ ≤ 4 * c * (4 * (h : ℝ) * t) ^ 2 * a := by gcongr
      _ ≤ 4 * c * (4 * (4 * c * x * (u + 2)) * t) ^ 2 * a := by gcongr
      _ = 1024 * c ^ 3 * x ^ 2 * (u + 2) ^ 2 * t ^ 2 * a := by ring
      _ = _ := by rw [hx2]; dsimp [M]; ring
  have haden : a ≤ 1 / den := sparse_amplitude_denominator_bound hn hR
  have hdenpos : 0 < den := by dsimp [den]; positivity
  have hcpow : c ^ 4 ≤ (c + 1) ^ 4 := pow_le_pow_left₀ hcpos.le (by linarith) 4
  have htpow : t ^ 2 ≤ (t + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hnum : M ≤ (1 / 1024 : ℝ) * den := by
    calc
      _ = 1024 * c ^ 4 * (u + 2) ^ 2 * t ^ 2 := rfl
      _ ≤ 1024 * (c + 1) ^ 4 * (u + 2) ^ 2 * (t + 2) ^ 2 := by gcongr
      _ = _ := by dsimp [den]; norm_num; ring
  have hMa : M * a ≤ (1 / 1024 : ℝ) := by
    calc
      _ ≤ M * (1 / den) := mul_le_mul_of_nonneg_left haden (by dsimp [M]; positivity)
      _ = M / den := by ring
      _ ≤ _ := (div_le_iff₀ hdenpos).mpr hnum
  exact hE.trans_le (hscale.trans hMa)

end ErdosGyarfas
