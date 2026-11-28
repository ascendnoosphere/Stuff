import ErdosGyarfas.SpectralTrace
import ErdosGyarfas.Correlation

/-! Local moments and ordered powers give the two-cutoff correlation bound. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem spectralHigh_filter {b c : ℝ} (hbc : b ≤ c) :
    (spectralHigh G b).filter (fun i => c < spectralRoot (adjacencyEigenvalues G i)) =
      spectralHigh G c := by
  classical
  ext i
  simp only [spectralHigh, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hi, _⟩, hc⟩
    exact ⟨hi, hc⟩
  · rintro ⟨hi, hc⟩
    exact ⟨⟨hi, lt_of_le_of_lt hbc hc⟩, hc⟩

theorem highSpectralSum_nonneg (b : ℝ) (r : ℕ) (u : V) : 0 ≤ highSpectralSum G b r u :=
  sum_nonneg fun i _ => mul_nonneg (spectralWeight_nonneg G u i) (pow_nonneg (spectralRoot_nonneg _) _)

theorem sum_highSpectralSum (b : ℝ) (r : ℕ) :
    (∑ u : V, highSpectralSum G b r u) = highSpectralTotal G b r := by
  classical
  unfold highSpectralSum highSpectralTotal
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, sum_vertex_spectralWeight, one_mul]

theorem spectral_correlation_pointwise_of_moment
    (b c : ℝ) (hbc : b ≤ c) (h r s : ℕ)
    (hr : 2 * h ≤ r) (hs : 2 * h ≤ s) (u : V) (M : ℝ)
    (hM : highSpectralSum G b (2 * h) u ≤ M) :
    highSpectralSum G b r u * highSpectralSum G c s u ≤
      M * highSpectralSum G c (r + s - 2 * h) u := by
  classical
  have heq (k : ℕ) : (∑ i ∈ spectralHigh G b,
      if c < spectralRoot (adjacencyEigenvalues G i) then
        spectralWeight G u i * spectralRoot (adjacencyEigenvalues G i) ^ k else 0) =
      highSpectralSum G c k u := by
    rw [← sum_filter, spectralHigh_filter G hbc]
    rfl
  have he := weighted_power_cutoff (spectralHigh G b) (spectralWeight G u)
    (fun i => spectralRoot (adjacencyEigenvalues G i)) c h r s hr hs
    (fun i _ => spectralWeight_nonneg G u i) (fun i _ => spectralRoot_nonneg _)
  rw [heq s, heq (r + s - 2 * h)] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    hM (highSpectralSum_nonneg G _ _ _))

theorem cubic_spectral_correlation_pointwise (hc : G.IsRegularOfDegree 3)
    (b c : ℝ) (hbc : b ≤ c) (h r s : ℕ) (hpos : 0 < h) (hshort : 2 * h < G.girth)
    (hr : 2 * h ≤ r) (hs : 2 * h ≤ s) (u : V) :
    highSpectralSum G b r u * highSpectralSum G c s u ≤
      (2 / 3 : ℝ) * 2 ^ h * highSpectralSum G c (r + s - 2 * h) u :=
  spectral_correlation_pointwise_of_moment G b c hbc h r s hr hs u _
    (cubic_weighted_spectral_moment G hc b h u hpos hshort)

theorem highSpectralTotal_sub_le (c : ℝ) (hc : 0 < c) (q d : ℕ) (hq : d ≤ q) :
    highSpectralTotal G c (q - d) ≤ highSpectralTotal G c q / c ^ d := by
  classical
  have hpoint (i : V) (hi : i ∈ spectralHigh G c) :
      spectralRoot (adjacencyEigenvalues G i) ^ (q - d) ≤
        spectralRoot (adjacencyEigenvalues G i) ^ q / c ^ d := by
    simp only [spectralHigh, mem_filter, mem_univ, true_and] at hi
    apply (le_div_iff₀ (pow_pos hc _)).mpr
    calc
      _ ≤ spectralRoot (adjacencyEigenvalues G i) ^ (q - d) *
          spectralRoot (adjacencyEigenvalues G i) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hc) (le_of_lt hi.2) _)
          (pow_nonneg (spectralRoot_nonneg _) _)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hq]
  calc
    _ ≤ ∑ i ∈ spectralHigh G c, spectralRoot (adjacencyEigenvalues G i) ^ q / c ^ d :=
      sum_le_sum hpoint
    _ = _ := by rw [← sum_div]; rfl

theorem spectral_correlation_of_moment (b c : ℝ) (hbc : b ≤ c) (hcpos : 0 < c)
    (h r s : ℕ) (hr : 2 * h ≤ r) (hs : 2 * h ≤ s) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ u : V, highSpectralSum G b (2 * h) u ≤ M) :
    (∑ u : V, highSpectralSum G b r u * highSpectralSum G c s u) ≤
      (M / c ^ (2 * h)) * highSpectralTotal G c (r + s) := by
  calc
    _ ≤ ∑ u : V, M * highSpectralSum G c (r + s - 2 * h) u :=
      sum_le_sum fun u _ => spectral_correlation_pointwise_of_moment G b c hbc h r s hr hs u M (hM u)
    _ = M * highSpectralTotal G c (r + s - 2 * h) := by rw [← mul_sum, sum_highSpectralSum]
    _ ≤ M * (highSpectralTotal G c (r + s) / c ^ (2 * h)) :=
      mul_le_mul_of_nonneg_left (highSpectralTotal_sub_le G c hcpos _ (2 * h) (by omega)) hM0
    _ = _ := by ring

/-- This is the local spectral correlation estimate used in the cycle interval certificate. -/
theorem cubic_spectral_correlation (hc : G.IsRegularOfDegree 3) (b c : ℝ) (hbc : b ≤ c)
    (hcpos : 0 < c) (h r s : ℕ) (hpos : 0 < h) (hshort : 2 * h < G.girth)
    (hr : 2 * h ≤ r) (hs : 2 * h ≤ s) :
    (∑ u : V, highSpectralSum G b r u * highSpectralSum G c s u) ≤
      (2 / 3 : ℝ) * (2 / c ^ 2) ^ h * highSpectralTotal G c (r + s) := by
  calc
    _ ≤ ∑ u : V, (2 / 3 : ℝ) * 2 ^ h * highSpectralSum G c (r + s - 2 * h) u :=
      sum_le_sum fun u _ => cubic_spectral_correlation_pointwise G hc b c hbc h r s hpos hshort hr hs u
    _ = (2 / 3 : ℝ) * 2 ^ h * highSpectralTotal G c (r + s - 2 * h) := by
      rw [← mul_sum, sum_highSpectralSum]
    _ ≤ (2 / 3 : ℝ) * 2 ^ h * (highSpectralTotal G c (r + s) / c ^ (2 * h)) :=
      mul_le_mul_of_nonneg_left (highSpectralTotal_sub_le G c hcpos _ (2 * h) (by omega)) (by positivity)
    _ = _ := by rw [div_pow, ← pow_mul]; ring

end ErdosGyarfas
