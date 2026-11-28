import ErdosGyarfas.AdaptiveParameters
import Mathlib.Algebra.GeomSum

/-! Finite geometric sums bound the error term without an infinite-series hypothesis. -/

namespace ErdosGyarfas

open Finset

theorem sum_min_geometric_Icc_le (a C x y : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hx : 1 < x) (hy : 0 ≤ y) (hy1 : y < 1) (g k R : ℕ) :
    (∑ r ∈ Icc g k, min (a * x ^ r) (C * y ^ r)) ≤
      a * (x ^ R - 1) / (x - 1) + C * y ^ R / (1 - y) := by
  classical
  let S := Icc g k
  let f := fun r : ℕ => min (a * x ^ r) (C * y ^ r)
  have hhead : (∑ r ∈ S.filter (fun r => r < R), f r) ≤ ∑ r ∈ range R, a * x ^ r := by
    calc
      _ ≤ ∑ r ∈ S.filter (fun r => r < R), a * x ^ r :=
        sum_le_sum fun r _ => min_le_left _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun r hr => mem_range.mpr (mem_filter.mp hr).2)
        (fun r _ _ => mul_nonneg ha (pow_nonneg (by linarith) _))
  have htail : (∑ r ∈ S.filter (fun r => ¬ r < R), f r) ≤ ∑ r ∈ Ico R (k + 1), C * y ^ r := by
    calc
      _ ≤ ∑ r ∈ S.filter (fun r => ¬ r < R), C * y ^ r :=
        sum_le_sum fun r _ => min_le_right _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
        intro r hr
        obtain ⟨hrS, hrR⟩ := mem_filter.mp hr
        exact mem_Ico.mpr ⟨by omega, by have := (mem_Icc.mp hrS).2; omega⟩)
        (fun r _ _ => mul_nonneg hC (pow_nonneg hy _))
  calc
    _ = (∑ r ∈ S.filter (fun r => r < R), f r) +
        ∑ r ∈ S.filter (fun r => ¬ r < R), f r :=
      (sum_filter_add_sum_filter_not S (fun r => r < R) f).symm
    _ ≤ (∑ r ∈ range R, a * x ^ r) + ∑ r ∈ Ico R (k + 1), C * y ^ r := add_le_add hhead htail
    _ = a * (x ^ R - 1) / (x - 1) + C * ∑ r ∈ Ico R (k + 1), y ^ r := by
      rw [← mul_sum, ← mul_sum, geom_sum_eq (ne_of_gt hx)]
      ring
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hy hy1 (m := R) (n := k + 1)) hC
      simpa only [mul_div_assoc] using add_le_add_left he (a * (x ^ R - 1) / (x - 1))

theorem collisionErrorSum_geometric_le (b c : ℝ) (hb : 0 < b) (hb2 : 2 < b ^ 2)
    (hbc : b < c) (hc : c < 2) (h g q R : ℕ) (hg : h ≤ g) :
    collisionErrorSum b c h g q ≤
      ((3 / 2 : ℝ) / 2 ^ h) * ((2 / c) ^ R - 1) / (2 / c - 1) +
        spectralCoefficient b * (b / c) ^ R / (1 - b / c) := by
  classical
  have hcpos : 0 < c := lt_trans hb hbc
  have hC := spectralCoefficient_nonneg b hb2
  have hpoint (r : ℕ) (hr : r ∈ Icc g (q / 2)) :
      returnError b h r / c ^ r ≤
        min (((3 / 2 : ℝ) / 2 ^ h) * (2 / c) ^ r) (spectralCoefficient b * (b / c) ^ r) := by
    have hrh : h ≤ r := hg.trans (mem_Icc.mp hr).1
    have hpow : (2 : ℝ) ^ (r - h) = 2 ^ r / 2 ^ h := by
      apply (eq_div_iff (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) h))).mpr
      rw [← pow_add, Nat.sub_add_cancel hrh]
    apply le_min
    · calc
        _ ≤ returnCap h r / c ^ r :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = _ := by unfold returnCap; rw [hpow, div_pow]; ring
    · calc
        _ ≤ spectralCoefficient b * b ^ r / c ^ r :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = _ := by rw [div_pow]; ring
  exact (sum_le_sum hpoint).trans (sum_min_geometric_Icc_le _ _ _ _ (by positivity) hC
    ((lt_div_iff₀ hcpos).mpr (by simpa using hc)) (by positivity)
    ((div_lt_one hcpos).mpr hbc) g (q / 2) R)

theorem rpow_sub_one_gt (a : ℝ) (ha : 0 < a) : (2 / 3 : ℝ) * a < (2 : ℝ) ^ a - 1 := by
  have he : 1 + a * Real.log 2 ≤ (2 : ℝ) ^ a := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    simpa only [mul_comm, add_comm] using Real.add_one_le_exp (a * Real.log 2)
  have hlog := mul_lt_mul_of_pos_left log_two_gt_two_thirds ha
  nlinarith

theorem geometric_first_constant_lt (δ : ℝ) (hδ : 0 < δ) (hδmax : δ < 1 / 12) :
    (3 / 2 : ℝ) * (2 : ℝ) ^ (3 * δ) / ((2 : ℝ) ^ δ - 1) < 27 / (10 * δ) := by
  have hden := rpow_sub_one_gt δ hδ
  have hdenpos : 0 < (2 : ℝ) ^ δ - 1 := by linarith
  have hnum : (2 : ℝ) ^ (3 * δ) < 6 / 5 :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith : 3 * δ < 1 / 4)).trans rpow_quarter_lt
  apply (div_lt_div_iff₀ hdenpos (by positivity : 0 < 10 * δ)).mpr
  have hmul := mul_lt_mul_of_pos_right hnum hδ
  nlinarith

theorem geometric_second_constant_lt (d : ℝ) (hd : 1 / 6 < d) :
    spectralCoefficient intervalCutoff * (2 : ℝ) ^ (-3 * d) /
      (1 - (2 : ℝ) ^ (-d)) < 81 / 4 := by
  have hdpos : 0 < d := by linarith
  have hzpos : (0 : ℝ) < 2 ^ d := Real.rpow_pos_of_pos (by norm_num) _
  have hdenbig := rpow_sub_one_gt d hdpos
  have hden : (0 : ℝ) < 2 ^ d - 1 := by linarith
  have hi : (0 : ℝ) ≤ ((2 : ℝ) ^ d)⁻¹ := le_of_lt (inv_pos.mpr hzpos)
  have hi1 : ((2 : ℝ) ^ d)⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_one hzpos).mpr (by linarith)
  have hi2 : (((2 : ℝ) ^ d)⁻¹) ^ 2 ≤ 1 := by nlinarith
  have hC := spectralCoefficient_nonneg intervalCutoff intervalCutoff_bounds.2.1
  have hpow : (2 : ℝ) ^ (-3 * d) = (((2 : ℝ) ^ d)⁻¹) ^ 3 := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) d,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  calc
    _ = spectralCoefficient intervalCutoff * (((2 : ℝ) ^ d)⁻¹) ^ 2 / ((2 : ℝ) ^ d - 1) := by
      rw [hpow, Real.rpow_neg (by norm_num)]
      field_simp
      ring
    _ ≤ spectralCoefficient intervalCutoff / ((2 : ℝ) ^ d - 1) := by
      exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hi2 hC]) (le_of_lt hden)
    _ < _ := (div_lt_iff₀ hden).mpr (by nlinarith [intervalCutoff_coefficient_lt])

theorem adaptive_collisionErrorSum_lt (δ : ℝ) (hδ : 0 < δ) (hδmax : δ < 1 / 12)
    (h g q : ℕ) (hg : h ≤ g) :
    collisionErrorSum intervalCutoff ((2 : ℝ) ^ (1 - δ)) h g q <
      (27 / (10 * δ) + 81 / 4) * (2 : ℝ) ^ (-(1 - 4 * δ) * (h : ℝ)) := by
  let c : ℝ := (2 : ℝ) ^ (1 - δ)
  let d : ℝ := 1 / 4 - δ
  let R : ℕ := 4 * h + 3
  let F : ℝ := (2 : ℝ) ^ (-(1 - 4 * δ) * (h : ℝ))
  have hd : 1 / 6 < d := by dsimp [d]; linarith
  have hbc : intervalCutoff < c := by
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : 3 / 4 < 1 - δ)
  have hc : c < 2 := by
    change (2 : ℝ) ^ (1 - δ) < 2
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hx : 2 / c = (2 : ℝ) ^ δ := by
    calc
      _ = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (1 - δ) := by dsimp [c]; rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 - (1 - δ)) := (Real.rpow_sub (by norm_num) _ _).symm
      _ = _ := by congr 1; ring
  have hy : intervalCutoff / c = (2 : ℝ) ^ (-d) := by
    calc
      _ = (2 : ℝ) ^ ((3 / 4 : ℝ) - (1 - δ)) := (Real.rpow_sub (by norm_num) _ _).symm
      _ = _ := by congr 1; dsimp [d]; ring
  have hxR : ((2 : ℝ) ^ δ) ^ R / (2 : ℝ) ^ h = F * (2 : ℝ) ^ (3 * δ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ δ) R,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) h]
    dsimp only [F]
    rw [← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    dsimp only [R]
    push_cast
    ring
  have hyR : ((2 : ℝ) ^ (-d)) ^ R = F * (2 : ℝ) ^ (-3 * d) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-d)) R, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [F]
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    dsimp only [d, R]
    push_cast
    ring
  have hden : 0 < (2 : ℝ) ^ δ - 1 := by have he := rpow_sub_one_gt δ hδ; linarith
  have he := collisionErrorSum_geometric_le intervalCutoff c intervalCutoff_bounds.1
    intervalCutoff_bounds.2.1 hbc hc h g q R hg
  rw [hx, hy] at he
  have hfirst : ((3 / 2 : ℝ) / 2 ^ h) * (((2 : ℝ) ^ δ) ^ R - 1) / ((2 : ℝ) ^ δ - 1) ≤
      ((3 / 2 : ℝ) / 2 ^ h) * ((2 : ℝ) ^ δ) ^ R / ((2 : ℝ) ^ δ - 1) := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (by positivity))
      (le_of_lt hden)
  have hfirstEq : ((3 / 2 : ℝ) / 2 ^ h) * ((2 : ℝ) ^ δ) ^ R / ((2 : ℝ) ^ δ - 1) =
      F * ((3 / 2 : ℝ) * (2 : ℝ) ^ (3 * δ) / ((2 : ℝ) ^ δ - 1)) := by
    rw [show ((3 / 2 : ℝ) / 2 ^ h) * ((2 : ℝ) ^ δ) ^ R =
      (3 / 2 : ℝ) * (((2 : ℝ) ^ δ) ^ R / 2 ^ h) by ring, hxR]
    ring
  have hupper : collisionErrorSum intervalCutoff c h g q ≤
      F * ((3 / 2 : ℝ) * (2 : ℝ) ^ (3 * δ) / ((2 : ℝ) ^ δ - 1) +
        spectralCoefficient intervalCutoff * (2 : ℝ) ^ (-3 * d) / (1 - (2 : ℝ) ^ (-d))) := by
    calc
      _ ≤ _ := he.trans (add_le_add_right hfirst _)
      _ = _ := by rw [hfirstEq, hyR]; ring
  have hK := add_lt_add (geometric_first_constant_lt δ hδ hδmax) (geometric_second_constant_lt d hd)
  have hfinal := mul_lt_mul_of_pos_left hK (show 0 < F from Real.rpow_pos_of_pos (by norm_num) _)
  exact hupper.trans_lt (by simpa only [F, mul_comm] using hfinal)

end ErdosGyarfas
