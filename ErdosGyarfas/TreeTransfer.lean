import ErdosGyarfas.Polynomials
import Mathlib.Algebra.GeomSum

/-! The scalar transfer sequence for eigenfunctions on binary tree layers. -/

namespace ErdosGyarfas

open Finset

def treeTransfer (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * treeTransfer a (n + 1) - 2 * treeTransfer a n

theorem treeTransfer_factor (t u a ε d x y : ℝ) (ht : t ≠ 0) :
    t * (a * x - ε * y) - u * (d * x) = t * ((a - (u / t) * d) * x - ε * y) := by
  field_simp [ht]
  ring

theorem treeTransfer_root_step (β : ℝ) (hβ : β ≠ 0) (n : ℕ) :
    treeTransfer (β + 2 / β) (n + 1) =
      β * treeTransfer (β + 2 / β) n + (2 / β) ^ n := by
  induction n with
  | zero => simp [treeTransfer]
  | succ n ih =>
    change (β + 2 / β) * treeTransfer (β + 2 / β) (n + 1) - 2 * treeTransfer (β + 2 / β) n = _
    rw [ih, pow_succ]
    field_simp [hβ]
    ring

theorem treeTransfer_pos (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    0 < treeTransfer (β + 2 / β) (n + 1) := by
  induction n with
  | zero => norm_num [treeTransfer]
  | succ n ih =>
    rw [treeTransfer_root_step β (ne_of_gt hβ)]
    exact add_pos_of_pos_of_nonneg (mul_pos hβ ih) (pow_nonneg (by positivity) _)

theorem treeTransfer_root_lower (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    β ^ n ≤ treeTransfer (β + 2 / β) (n + 1) := by
  induction n with
  | zero => simp [treeTransfer]
  | succ n ih =>
    rw [treeTransfer_root_step β (ne_of_gt hβ), pow_succ]
    have hh := mul_le_mul_of_nonneg_left ih hβ.le
    have hp : 0 ≤ (2 / β) ^ (n + 1) := by positivity
    nlinarith only [hh, hp]

theorem treeTransfer_ratio_le (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    treeTransfer (β + 2 / β) n / treeTransfer (β + 2 / β) (n + 1) ≤ 1 / β := by
  apply (div_le_div_iff₀ (treeTransfer_pos β hβ n) hβ).mpr
  have hh := treeTransfer_root_step β (ne_of_gt hβ) n
  have hp : 0 ≤ (2 / β) ^ n := by positivity
  nlinarith only [hh, hp]

/-- The layer formula uses only the eigenfunction equations up to the buffer depth. -/
theorem treeTransfer_solution (a y d : ℝ) (S : ℕ → ℝ) (h : ℕ)
    (hfirst : S 1 = y) (hsecond : 2 ≤ h → S 2 = a * y - d)
    (hrec : ∀ n, n + 3 ≤ h → S (n + 3) = a * S (n + 2) - 2 * S (n + 1))
    (n : ℕ) (hn : n + 1 ≤ h) :
    S (n + 1) = treeTransfer a (n + 1) * y - treeTransfer a n * d := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [treeTransfer, one_mul, zero_mul, sub_zero] using hfirst
  | one => simpa only [treeTransfer, mul_one, mul_zero, sub_zero, one_mul] using hsecond hn
  | more n ih ih' =>
    rw [hrec n hn, ih (by omega), ih' (by omega)]
    simp only [treeTransfer]
    ring

/-- Changing the sign at successive layers handles negative adjacency eigenvalues. -/
theorem treeTransfer_signed_solution (a ε d : ℝ) (hε : ε = 1 ∨ ε = -1) (S : ℕ → ℝ) (h : ℕ)
    (hsecond : 2 ≤ h → S 2 = (ε * a) * S 1 - d)
    (hrec : ∀ n, n + 3 ≤ h → S (n + 3) = (ε * a) * S (n + 2) - 2 * S (n + 1))
    (n : ℕ) (hn : n + 1 ≤ h) :
    ε ^ (n + 1) * S (n + 1) =
      treeTransfer a (n + 1) * (ε * S 1) - treeTransfer a n * d := by
  let T (j : ℕ) := ε ^ j * S j
  have ht1 : T 1 = ε * S 1 := by simp [T]
  have ht2 (hh : 2 ≤ h) : T 2 = a * (ε * S 1) - d := by
    dsimp [T]
    rw [hsecond hh]
    rcases hε with rfl | rfl <;> norm_num
  have htr (j : ℕ) (hj : j + 3 ≤ h) : T (j + 3) = a * T (j + 2) - 2 * T (j + 1) := by
    dsimp [T]
    rw [hrec j hj]
    rcases hε with rfl | rfl
    · simp
    · simp only [pow_succ]
      ring
  exact treeTransfer_solution a (ε * S 1) d T h ht1 ht2 htr n hn

/-- A finite geometric sum retains the exact final factor needed by the mass bound. -/
theorem geometric_mass_lower (c z : ℝ) (hc : 1 ≤ c ^ 2) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) (h : ℕ) :
    z ^ h ≤ c ^ 2 + ∑ j ∈ range h, z ^ j := by
  have hh := geom_sum_mul_add (z - 1) h
  have hz : z - 1 + 1 = z := by ring
  rw [hz] at hh
  have hs : 0 ≤ ∑ j ∈ range h, z ^ j := sum_nonneg fun _ _ => pow_nonneg hz0 _
  nlinarith only [hh, hs, hc, mul_nonneg (by linarith only [hz2] : 0 ≤ 2 - z) hs]

theorem tree_mass_from_layers (c β X M : ℝ) (hc : 1 ≤ c ^ 2) (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hX : 0 ≤ X) (h : ℕ)
    (hlayers : X + (∑ j ∈ range h, (β ^ 2 / 2) ^ j) * (X / c ^ 2) ≤ M) :
    X ≤ c ^ 2 * (2 / β ^ 2) ^ h * M := by
  have hcpos : 0 < c ^ 2 := by linarith
  have hz0 : 0 ≤ β ^ 2 / 2 := by positivity
  have hz2 : β ^ 2 / 2 ≤ 2 := by nlinarith
  have hg := geometric_mass_lower c (β ^ 2 / 2) hc hz0 hz2 h
  have hgX := mul_le_mul_of_nonneg_right hg (div_nonneg hX hcpos.le)
  have hmain : (β ^ 2 / 2) ^ h * X ≤ c ^ 2 * M := by
    have haux : (β ^ 2 / 2) ^ h * (X / c ^ 2) ≤ M := by
      calc
        _ ≤ (c ^ 2 + ∑ j ∈ range h, (β ^ 2 / 2) ^ j) * (X / c ^ 2) := hgX
        _ = X + (∑ j ∈ range h, (β ^ 2 / 2) ^ j) * (X / c ^ 2) := by
          field_simp [ne_of_gt hcpos]
          ring
        _ ≤ M := hlayers
    exact (div_le_iff₀ hcpos).mp (by simpa only [mul_div_assoc] using haux) |>.trans_eq (mul_comm _ _)
  have hfac : 0 < (2 / β ^ 2) ^ h := by positivity
  have hinv : (2 / β ^ 2) ^ h * (β ^ 2 / 2) ^ h = 1 := by
    rw [← mul_pow]
    have he : (2 / β ^ 2) * (β ^ 2 / 2) = 1 := by field_simp
    rw [he, one_pow]
  have hh := mul_le_mul_of_nonneg_left hmain hfac.le
  calc
    X = (2 / β ^ 2) ^ h * ((β ^ 2 / 2) ^ h * X) := by rw [← mul_assoc, hinv, one_mul]
    _ ≤ (2 / β ^ 2) ^ h * (c ^ 2 * M) := hh
    _ = c ^ 2 * (2 / β ^ 2) ^ h * M := by ring

end ErdosGyarfas
