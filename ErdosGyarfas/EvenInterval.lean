import ErdosGyarfas.IntervalAnalysis

/-! The smaller-girth interval follows from the adaptive numerical certificate. -/

namespace ErdosGyarfas

open Set SimpleGraph

theorem adaptive_square_ratio (δ : ℝ) :
    2 / ((2 : ℝ) ^ (1 - δ)) ^ 2 = (2 : ℝ) ^ (-1 + 2 * δ) := by
  have hs : ((2 : ℝ) ^ (1 - δ)) ^ 2 = (2 : ℝ) ^ (2 * (1 - δ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hs]
  calc
    _ = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (2 * (1 - δ)) := by rw [Real.rpow_one]
    _ = (2 : ℝ) ^ (1 - 2 * (1 - δ)) := (Real.rpow_sub (by norm_num) _ _).symm
    _ = _ := by congr 1; ring

theorem adaptive_interval_certificate_lt {n g q : ℕ} (hn : 2 ^ 64 ≤ n)
    (hg : ⌈4 * log₂ (log₂ n) + 4 * log₂ (log₂ (log₂ n)) + 22⌉₊ ≤ g)
    (heven : Even q) (hlo : log₂ n * intervalScale n ≤ (q : ℝ))
    (hhi : (q : ℝ) ≤ 2 * log₂ n * intervalScale n) :
    intervalCertificateValue intervalCutoff (adaptiveCutoff n q) (halfGirth g) g n q < 31 / 32 := by
  let t := log₂ n
  let H := intervalScale n
  let h := halfGirth g
  let δ := intervalDelta n q
  let c := adaptiveCutoff n q
  let C := spectralCoefficient intervalCutoff
  let x := (q : ℝ) / (t * H)
  obtain ⟨ht, _, hH⟩ := intervalScale_bounds hn
  have htpos : 0 < t := by dsimp [t]; linarith only [ht]
  have hHpos : 0 < H := by dsimp [H]; linarith only [hH]
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos htpos hHpos) hlo
  have hqnat : 0 < q := by exact_mod_cast hqpos
  have hx : x ∈ Icc 1 2 := by
    exact ⟨(le_div_iff₀ (mul_pos htpos hHpos)).mpr (by simpa using hlo),
      (div_le_iff₀ (mul_pos htpos hHpos)).mpr (by nlinarith [hhi])⟩
  have hxpos : 0 < x := by linarith [hx.1]
  have hqeq : (q : ℝ) = x * t * H := by dsimp [x]; field_simp; ring
  have hδ := intervalDelta_bounds hn hlo
  have hδpos : 0 < δ := hδ.1
  have hδx : δ = 2 / (x * H) := by
    dsimp only [δ, intervalDelta]
    rw [hqeq]
    field_simp
    ring
  have hδH : δ * H = 2 / x := by rw [hδx]; field_simp; ring
  have hδH4 : 4 * δ * H = 8 / x := by rw [mul_assoc, hδH]; ring
  have hδH2 : 2 * δ * H = 4 / x := by rw [mul_assoc, hδH]; ring
  have hhalf : H ≤ (h : ℝ) := interval_halfGirth_ge_scale hn hg
  have hhg : h ≤ g := by dsimp [h, halfGirth]; omega
  have hCpos : 0 < C := by dsimp [C]; rw [intervalCutoff_coefficient]; positivity
  have hCmax : C < 9 / 4 := intervalCutoff_coefficient_lt
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hW : collisionErrorSum intervalCutoff c h g q <
      ((27 / 20 : ℝ) * x * H + 81 / 4) * (2 : ℝ) ^ (-H + 8 / x) := by
    have he := adaptive_collisionErrorSum_lt δ hδ.1 hδ.2.2 h g q hhg
    have hK : 27 / (10 * δ) + 81 / 4 = (27 / 20 : ℝ) * x * H + 81 / 4 := by
      rw [hδx]
      field_simp
      ring
    have hexp : -(1 - 4 * δ) * (h : ℝ) ≤ -H + 8 / x := by
      have hm := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 1 - 4 * δ by linarith only [hδ.2.2])
      nlinarith only [hm, hδH4]
    have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hKpos : 0 ≤ 27 / (10 * δ) + (81 / 4 : ℝ) := by positivity
    exact he.trans_le (by rw [← hK]; exact mul_le_mul_of_nonneg_left hp hKpos)
  have hpower : (2 / c ^ 2) ^ h ≤ (2 : ℝ) ^ (-H) * (2 : ℝ) ^ (4 / x) := by
    change (2 / ((2 : ℝ) ^ (1 - δ)) ^ 2) ^ h ≤ _
    rw [adaptive_square_ratio, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hm := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 1 - 2 * δ by linarith only [hδ.2.2])
    nlinarith only [hm, hδH2]
  have hC2 : C ^ 2 / 3 < 27 / 16 := by nlinarith only [hCpos, hCmax]
  have hterm1 : (C ^ 2 / 3) * (q : ℝ) ^ 2 * (2 / c ^ 2) ^ h <
      intervalNormalization t H * (27 / 16 : ℝ) * x ^ 2 * (2 : ℝ) ^ (4 / x) := by
    calc
      _ < (27 / 16 : ℝ) * (q : ℝ) ^ 2 * (2 / c ^ 2) ^ h :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hC2 (sq_pos_of_pos hqpos))
          (pow_pos (div_pos (by norm_num) (sq_pos_of_pos hcpos)) _)
      _ ≤ (27 / 16 : ℝ) * (q : ℝ) ^ 2 * ((2 : ℝ) ^ (-H) * (2 : ℝ) ^ (4 / x)) :=
        mul_le_mul_of_nonneg_left hpower (by positivity)
      _ = _ := by unfold intervalNormalization; rw [hqeq]; ring
  have hterm2 : C * q * collisionErrorSum intervalCutoff c h g q <
      intervalNormalization t H * (9 / (4 * t)) *
        ((27 / 20 : ℝ) * x ^ 2 + (81 / (4 * H)) * x) * (2 : ℝ) ^ (8 / x) := by
    calc
      _ < C * q * (((27 / 20 : ℝ) * x * H + 81 / 4) * (2 : ℝ) ^ (-H + 8 / x)) :=
        mul_lt_mul_of_pos_left hW (mul_pos hCpos hqpos)
      _ ≤ (9 / 4 : ℝ) * q * (((27 / 20 : ℝ) * x * H + 81 / 4) * (2 : ℝ) ^ (-H + 8 / x)) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_of_lt hCmax) (le_of_lt hqpos))
        positivity
      _ = _ := by
        unfold intervalNormalization
        rw [hqeq, Real.rpow_add (by norm_num)]
        field_simp
        ring
  have hcancel : (n : ℝ) * (c / 2) ^ (q / 2) = 1 :=
    adaptive_exact_cancellation (by omega) hqnat heven
  have hinv : 1 / (2 : ℝ) ^ h ≤ (2 : ℝ) ^ (-H) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hhalf])
  have hterm3 : (3 * C / 4) * n * (q : ℝ) ^ 2 / 2 ^ h * (c / 2) ^ (q / 2) <
      intervalNormalization t H * (27 / 16 : ℝ) * x ^ 2 := by
    have hid : (3 * C / 4) * n * (q : ℝ) ^ 2 / 2 ^ h * (c / 2) ^ (q / 2) =
        (3 * C / 4) * (q : ℝ) ^ 2 / 2 ^ h := by
      calc
        _ = ((3 * C / 4) * (q : ℝ) ^ 2 / 2 ^ h) * ((n : ℝ) * (c / 2) ^ (q / 2)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [hid]
    calc
      _ < (27 / 16 : ℝ) * (q : ℝ) ^ 2 / 2 ^ h :=
        (div_lt_div_iff_of_pos_right (pow_pos (by norm_num : (0 : ℝ) < 2) h)).mpr
          (mul_lt_mul_of_pos_right (by linarith only [hCmax] : 3 * C / 4 < 27 / 16) (sq_pos_of_pos hqpos))
      _ ≤ (27 / 16 : ℝ) * (q : ℝ) ^ 2 * (2 : ℝ) ^ (-H) := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv
          (by positivity : (0 : ℝ) ≤ (27 / 16 : ℝ) * (q : ℝ) ^ 2)
      _ = _ := by unfold intervalNormalization; rw [hqeq]; ring
  have htotal : intervalCertificateValue intervalCutoff c h g n q < intervalEnvelope t H x := by
    have he := add_lt_add (add_lt_add hterm1 hterm2) hterm3
    convert he using 1
    unfold intervalEnvelope
    ring
  exact htotal.trans (intervalEnvelope_lt hn x hx)

theorem evenCycleInterval {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    EvenCycleInterval G := by
  intro hn hc hg q heven hlo hhi
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcert := adaptive_interval_certificate_lt hn hg heven hlo hhi
  have hη := interval_eta_lt hn heven hlo
  have hcut := adaptiveCutoff_bounds hn hlo
  have hh := halfGirth_bounds (cubic_girth_ge_three G hc)
  have hq3 : 3 ≤ q := by
    obtain ⟨ht, _, hH⟩ := intervalScale_bounds hn
    have he := mul_lt_mul_of_pos_left hH (show 0 < log₂ n by linarith)
    have hqr : (3 : ℝ) ≤ q := by nlinarith
    exact_mod_cast hqr
  apply cubic_cycle_of_spectral_certificate G hc intervalCutoff (adaptiveCutoff n q)
    intervalCutoff_bounds.1 intervalCutoff_bounds.2.1 (le_of_lt hcut.1) hcut.2
    (halfGirth G.girth) q (by omega) hh.2.2 hq3 heven
  simpa only [Fintype.card_fin] using
    lt_trans hcert (show (31 / 32 : ℝ) < 1 - 2 * n / (2 : ℝ) ^ (q / 2) by linarith)

end ErdosGyarfas
