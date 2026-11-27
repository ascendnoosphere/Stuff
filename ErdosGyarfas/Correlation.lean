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

end ErdosGyarfas
