import ErdosGyarfas.GeometricError
import ErdosGyarfas.Certificates
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Convexity and endpoint bounds for the interval certificate. -/

namespace ErdosGyarfas

open Set Filter
open scoped Topology

theorem hasDerivAt_exp_const_div (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.exp (c / y)) (Real.exp (c / x) * (-c / x ^ 2)) x := by
  simpa only [zero_mul, mul_one, zero_sub] using
    ((hasDerivAt_const x c).div (hasDerivAt_id x) hx).exp

theorem hasDerivAt_sq_mul_exp_div (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y ^ 2 * Real.exp (c / y)) (Real.exp (c / x) * (2 * x - c)) x := by
  convert ((hasDerivAt_id x).pow 2).mul (hasDerivAt_exp_const_div c x hx) using 1
  field_simp
  ring

theorem hasDerivAt_sq_exp_first (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.exp (c / y) * (2 * y - c))
      (Real.exp (c / x) * ((c / x - 1) ^ 2 + 1)) x := by
  convert (hasDerivAt_exp_const_div c x hx).mul ((hasDerivAt_id x).const_mul 2 |>.sub_const c) using 1
  field_simp
  ring

theorem hasDerivAt_mul_exp_div (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y * Real.exp (c / y)) (Real.exp (c / x) * (1 - c / x)) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_exp_const_div c x hx) using 1
  field_simp
  ring

theorem hasDerivAt_exp_first (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.exp (c / y) * (1 - c / y))
      (c ^ 2 / x ^ 3 * Real.exp (c / x)) x := by
  convert (hasDerivAt_exp_const_div c x hx).mul
    ((hasDerivAt_const x 1).sub ((hasDerivAt_const x c).div (hasDerivAt_id x) hx)) using 1
  field_simp
  ring

theorem hasDerivAt_deriv_sq_mul_exp_div (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (deriv (fun y : ℝ => y ^ 2 * Real.exp (c / y)))
      (Real.exp (c / x) * ((c / x - 1) ^ 2 + 1)) x := by
  apply (hasDerivAt_sq_exp_first c x hx).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (hasDerivAt_sq_mul_exp_div c y hy).deriv

theorem hasDerivAt_deriv_mul_exp_div (c x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (deriv (fun y : ℝ => y * Real.exp (c / y)))
      (c ^ 2 / x ^ 3 * Real.exp (c / x)) x := by
  apply (hasDerivAt_exp_first c x hx).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (hasDerivAt_mul_exp_div c y hy).deriv

theorem convexOn_sq_mul_exp_div (c : ℝ) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ 2 * Real.exp (c / x)) := by
  apply convexOn_of_deriv2_nonneg' (convex_Ioi 0)
    (fun x hx => (hasDerivAt_sq_mul_exp_div c x (ne_of_gt hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hasDerivAt_deriv_sq_mul_exp_div c x (ne_of_gt hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  change 0 ≤ deriv (deriv (fun y : ℝ => y ^ 2 * Real.exp (c / y))) x
  rw [(hasDerivAt_deriv_sq_mul_exp_div c x (ne_of_gt hx)).deriv]
  positivity

theorem convexOn_mul_exp_div (c : ℝ) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x * Real.exp (c / x)) := by
  apply convexOn_of_deriv2_nonneg' (convex_Ioi 0)
    (fun x hx => (hasDerivAt_mul_exp_div c x (ne_of_gt hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hasDerivAt_deriv_mul_exp_div c x (ne_of_gt hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  change 0 ≤ deriv (deriv (fun y : ℝ => y * Real.exp (c / y))) x
  rw [(hasDerivAt_deriv_mul_exp_div c x (ne_of_gt hx)).deriv]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hx) _)) (Real.exp_nonneg _)

noncomputable def intervalNormalization (t H : ℝ) : ℝ := t ^ 2 * H ^ 2 * (2 : ℝ) ^ (-H)

noncomputable def intervalEnvelope (t H x : ℝ) : ℝ := intervalNormalization t H *
  ((27 / 16 : ℝ) * x ^ 2 * (2 : ℝ) ^ (4 / x) + (27 / 16 : ℝ) * x ^ 2 +
    (9 / (4 * t)) * ((27 / 20 : ℝ) * x ^ 2 + (81 / (4 * H)) * x) * (2 : ℝ) ^ (8 / x))

theorem intervalNormalization_nonneg (t H : ℝ) : 0 ≤ intervalNormalization t H := by
  unfold intervalNormalization
  positivity

theorem convexOn_intervalEnvelope (t H : ℝ) (ht : 0 < t) (hH : 0 < H) :
    ConvexOn ℝ (Ioi 0) (intervalEnvelope t H) := by
  have hsq : ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ 2) :=
    (convexOn_pow (n := 2)).subset Ioi_subset_Ici_self (convex_Ioi 0)
  have he := ((((convexOn_sq_mul_exp_div (4 * Real.log 2)).smul (by norm_num : (0 : ℝ) ≤ 27 / 16)).add
    (hsq.smul (by norm_num : (0 : ℝ) ≤ 27 / 16))).add
      ((((convexOn_sq_mul_exp_div (8 * Real.log 2)).smul (by norm_num : (0 : ℝ) ≤ 27 / 20)).add
        ((convexOn_mul_exp_div (8 * Real.log 2)).smul (by positivity : (0 : ℝ) ≤ 81 / (4 * H)))).smul
          (by positivity : (0 : ℝ) ≤ 9 / (4 * t)))).smul (intervalNormalization_nonneg t H)
  convert he using 1
  ext x
  simp only [intervalEnvelope, Pi.add_apply, smul_eq_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [show Real.log 2 * (4 / x) = (4 * Real.log 2) / x by ring,
    show Real.log 2 * (8 / x) = (8 * Real.log 2) / x by ring]
  ring

theorem intervalEnvelope_le_endpoints (t H x : ℝ) (ht : 0 < t) (hH : 0 < H)
    (hx : x ∈ Icc 1 2) : intervalEnvelope t H x ≤ max (intervalEnvelope t H 1) (intervalEnvelope t H 2) := by
  have he := (convexOn_intervalEnvelope t H ht hH).le_on_segment'
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
    (show 0 ≤ 2 - x by linarith [hx.2]) (show 0 ≤ x - 1 by linarith [hx.1])
    (show 2 - x + (x - 1) = 1 by ring)
  simpa only [smul_eq_mul, show (2 - x) * 1 + (x - 1) * 2 = x by ring] using he

theorem intervalEnvelope_at_one (t H : ℝ) :
    intervalEnvelope t H 1 = intervalNormalization t H *
      ((459 / 16 : ℝ) + (576 / t) * ((27 / 20 : ℝ) + 81 / (4 * H))) := by
  norm_num [intervalEnvelope]
  ring_nf
  simp

theorem intervalEnvelope_at_two (t H : ℝ) :
    intervalEnvelope t H 2 = intervalNormalization t H *
      ((135 / 4 : ℝ) + (36 / t) * ((27 / 5 : ℝ) + 81 / (2 * H))) := by
  norm_num [intervalEnvelope]
  ring_nf
  simp

theorem intervalEnvelope_lt_of_normalization (t H a x : ℝ) (ht : 64 ≤ t) (ha : 0 < a)
    (haH : a ≤ H) (hamax : a < 136 / 5)
    (hZ : intervalNormalization t H ≤ a ^ 2 / 36864) (hx : x ∈ Icc 1 2) :
    intervalEnvelope t H x < 31 / 32 := by
  have htpos : 0 < t := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le ha haH
  have hZnonneg := intervalNormalization_nonneg t H
  have hE := interval_endpoints_lt (le_of_lt ha) hamax
  have he1 : intervalEnvelope t H 1 ≤ intervalEndpointOne a := by
    rw [intervalEnvelope_at_one]
    calc
      _ ≤ (a ^ 2 / 36864) * ((459 / 16 : ℝ) + (576 / 64) * ((27 / 20 : ℝ) + 81 / (4 * a))) := by
        gcongr
      _ = _ := by unfold intervalEndpointOne; field_simp; ring
  have he2 : intervalEnvelope t H 2 ≤ intervalEndpointTwo a := by
    rw [intervalEnvelope_at_two]
    calc
      _ ≤ (a ^ 2 / 36864) * ((135 / 4 : ℝ) + (36 / 64) * ((27 / 5 : ℝ) + 81 / (2 * a))) := by
        gcongr
      _ = _ := by unfold intervalEndpointTwo; field_simp; ring
  exact (intervalEnvelope_le_endpoints t H x htpos hHpos hx).trans_lt
    (max_lt (he1.trans_lt hE.1) (he2.trans_lt hE.2))

theorem intervalScale_ratio_bound (l : ℝ) (hl : 6 ≤ l) :
    (2 * l + 2 * log₂ l + 10) / l ≤ (22 + 2 * log₂ 6) / 6 := by
  have hlpos : 0 < l := by linarith
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htangent := Real.log_le_sub_one_of_pos (div_pos hlpos (by norm_num : (0 : ℝ) < 6))
  rw [Real.log_div (ne_of_gt hlpos) (by norm_num)] at htangent
  have hlogbound : Real.log l - Real.log 6 ≤ (l - 6) * Real.log 2 / 4 := by
    have he := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (le_of_lt log_two_gt_two_thirds))
    nlinarith
  have he : log₂ l - log₂ 6 = (Real.log l - Real.log 6) / Real.log 2 := by
    unfold log₂ Real.logb
    ring
  have hdiff : log₂ l - log₂ 6 ≤ (l - 6) / 4 := by
    rw [he]
    exact (div_le_iff₀ hlogpos).mpr (by nlinarith [hlogbound])
  apply (div_le_div_iff₀ hlpos (by norm_num : (0 : ℝ) < 6)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 7 + 2 * log₂ 6 by linarith [log₂_six_bounds.1])]

theorem intervalNormalization_eq {n : ℕ} (hn : 2 ^ 64 ≤ n) :
    intervalNormalization (log₂ n) (intervalScale n) =
      (intervalScale n / log₂ (log₂ n)) ^ 2 / 1024 := by
  obtain ⟨ht, hl, _⟩ := intervalScale_bounds hn
  have htpos : 0 < log₂ n := by linarith
  have hlpos : 0 < log₂ (log₂ n) := by linarith
  have htlog : (2 : ℝ) ^ log₂ (log₂ n) = log₂ n :=
    Real.rpow_logb (by norm_num) (by norm_num) htpos
  have hllog : (2 : ℝ) ^ log₂ (log₂ (log₂ n)) = log₂ (log₂ n) :=
    Real.rpow_logb (by norm_num) (by norm_num) hlpos
  have hexp : (2 : ℝ) ^ intervalScale n = 1024 * log₂ n ^ 2 * log₂ (log₂ n) ^ 2 := by
    rw [show intervalScale n = log₂ (log₂ n) + log₂ (log₂ n) +
      log₂ (log₂ (log₂ n)) + log₂ (log₂ (log₂ n)) + 10 by unfold intervalScale; ring]
    simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), htlog, hllog]
    norm_num
    ring
  unfold intervalNormalization
  rw [Real.rpow_neg (by norm_num), hexp]
  field_simp
  ring

theorem intervalEnvelope_lt {n : ℕ} (hn : 2 ^ 64 ≤ n) (x : ℝ) (hx : x ∈ Icc 1 2) :
    intervalEnvelope (log₂ n) (intervalScale n) x < 31 / 32 := by
  obtain ⟨ht, hl, hH⟩ := intervalScale_bounds hn
  let a : ℝ := 22 + 2 * log₂ 6
  have ha : 0 < a := by dsimp [a]; linarith [log₂_six_bounds.1]
  have hamax : a < 136 / 5 := by dsimp [a]; linarith [log₂_six_bounds.2]
  have hlog : log₂ 6 ≤ log₂ (log₂ (log₂ n)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hl
  have haH : a ≤ intervalScale n := by dsimp [a, intervalScale]; linarith
  have hratio := intervalScale_ratio_bound (log₂ (log₂ n)) hl
  have hZ : intervalNormalization (log₂ n) (intervalScale n) ≤ a ^ 2 / 36864 := by
    rw [intervalNormalization_eq hn]
    have hnonneg : 0 ≤ intervalScale n / log₂ (log₂ n) := div_nonneg (by linarith) (by linarith)
    have hratio' : intervalScale n / log₂ (log₂ n) ≤ a / 6 := hratio
    have hsq := pow_le_pow_left₀ hnonneg hratio' 2
    calc
      _ ≤ (a / 6) ^ 2 / 1024 := div_le_div_of_nonneg_right hsq (by norm_num)
      _ = _ := by ring
  exact intervalEnvelope_lt_of_normalization _ _ a x ht ha haH hamax hZ hx

end ErdosGyarfas
