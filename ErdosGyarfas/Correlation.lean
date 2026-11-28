import Mathlib.Tactic

/-! Weighted correlation, including zero total weight. -/

namespace ErdosGyarfas

open Finset

/-- The weighted Chebyshev inequality used for local spectral moments. -/
theorem weighted_correlation {ι : Type*} (s : Finset ι) (t a b : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (a i - a j) * (b i - b j)) :
    (∑ i ∈ s, t i * a i) * (∑ i ∈ s, t i * b i) ≤
      (∑ i ∈ s, t i) * (∑ i ∈ s, t i * a i * b i) := by
  have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, t i * t j * ((a i - a j) * (b i - b j)) := by
    exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (ht i hi) (ht j hj)) (hab i hi j hj)
  have he : (∑ i ∈ s, ∑ j ∈ s, t i * t j * ((a i - a j) * (b i - b j))) =
      2 * ((∑ i ∈ s, t i) * (∑ i ∈ s, t i * a i * b i) -
        (∑ i ∈ s, t i * a i) * (∑ i ∈ s, t i * b i)) := by
    simp_rw [show ∀ i j, t i * t j * ((a i - a j) * (b i - b j)) =
      (t i * a i * b i) * t j - (t i * a i) * (t j * b j) -
        (t i * b i) * (t j * a j) + t i * (t j * a j * b j) by
      intros; ring]
    simp_rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    ring
  rw [he] at hn
  linarith

theorem cutoff_power_le (c x y : ℝ) (n : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (if c < x then x ^ n else 0) ≤ (if c < y then y ^ n else 0) := by
  by_cases hcx : c < x
  · have hcy : c < y := lt_of_lt_of_le hcx hxy
    simpa only [hcx, hcy, ↓reduceIte] using pow_le_pow_left₀ hx hxy n
  · simp only [hcx, ↓reduceIte]
    split_ifs
    · exact pow_nonneg (hx.trans hxy) _
    · exact le_rfl

/-- A cutoff preserves the order of nonnegative powers, including a zero total weight. -/
theorem weighted_power_cutoff {ι : Type*} (S : Finset ι) (w β : ι → ℝ) (c : ℝ)
    (h r s : ℕ) (hr : 2 * h ≤ r) (hs : 2 * h ≤ s)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hβ : ∀ i ∈ S, 0 ≤ β i) :
    (∑ i ∈ S, w i * β i ^ r) *
        (∑ i ∈ S, if c < β i then w i * β i ^ s else 0) ≤
      (∑ i ∈ S, w i * β i ^ (2 * h)) *
        (∑ i ∈ S, if c < β i then w i * β i ^ (r + s - 2 * h) else 0) := by
  classical
  have hcorr := weighted_correlation S (fun i => w i * β i ^ (2 * h))
    (fun i => β i ^ (r - 2 * h))
    (fun i => if c < β i then β i ^ (s - 2 * h) else 0)
    (fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hβ i hi) _)) (by
      intro i hi j hj
      rcases le_total (β i) (β j) with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ (hβ i hi) hij _))
          (sub_nonpos.mpr (cutoff_power_le c _ _ _ (hβ i hi) hij))
      · exact mul_nonneg
          (sub_nonneg.mpr (pow_le_pow_left₀ (hβ j hj) hji _))
          (sub_nonneg.mpr (cutoff_power_le c _ _ _ (hβ j hj) hji)))
  have ha : (∑ i ∈ S, (w i * β i ^ (2 * h)) * β i ^ (r - 2 * h)) =
      ∑ i ∈ S, w i * β i ^ r := by
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
  have hb : (∑ i ∈ S, (w i * β i ^ (2 * h)) *
      (if c < β i then β i ^ (s - 2 * h) else 0)) =
      ∑ i ∈ S, if c < β i then w i * β i ^ s else 0 := by
    apply sum_congr rfl
    intro i _
    split_ifs
    · rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hs]
    · exact mul_zero _
  have hab : (∑ i ∈ S, (w i * β i ^ (2 * h)) * β i ^ (r - 2 * h) *
      (if c < β i then β i ^ (s - 2 * h) else 0)) =
      ∑ i ∈ S, if c < β i then w i * β i ^ (r + s - 2 * h) else 0 := by
    apply sum_congr rfl
    intro i _
    split_ifs
    · rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add,
        show 2 * h + (r - 2 * h + (s - 2 * h)) = r + s - 2 * h by omega]
    · exact mul_zero _
  simpa only [ha, hb, hab] using hcorr

end ErdosGyarfas
