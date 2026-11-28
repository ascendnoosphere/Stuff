import ErdosGyarfas.LocalWalkMoments
import ErdosGyarfas.IntervalCertificate

/-! The low-rank local moment gives the two-cutoff spectral estimates for sparse witnesses. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_local_weighted_spectral_moment_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (b : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hb2 : b ≤ 2)
    (u : V) : highSpectralSum G b (2 * h) u ≤
      ((16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 2 / 3) * b ^ (2 * h) := by
  calc
    _ ≤ (4 / 9 : ℝ) * (walkPolynomial (G.adjMatrix ℝ) h ^ 2) u u :=
      cubic_weighted_spectral_moment_le_square G h3 b h u hh
    _ ≤ (4 / 9 : ℝ) * (((9 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 3 / 2) * b ^ (2 * h)) :=
      mul_le_mul_of_nonneg_left (cubic_local_polynomial_moment_le_of_ball_rank hc h3 h R hh hR horder hball b hb hb2 u) (by norm_num)
    _ = _ := by ring

theorem cubic_local_weighted_spectral_moment (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (b : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hb2 : b ≤ 2)
    (u : V) : highSpectralSum G b (2 * h) u ≤
      ((16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 2 / 3) * b ^ (2 * h) :=
  cubic_local_weighted_spectral_moment_of_ball_rank G hc h3 h R hh hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) b hb hb2 u

theorem cubic_local_spectral_correlation_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hb2 : b ≤ 2)
    (hbα : b ≤ α) (hα : 0 < α) (r s : ℕ) (hr : 2 * h ≤ r) (hs : 2 * h ≤ s) :
    (∑ u : V, highSpectralSum G b r u * highSpectralSum G α s u) ≤
      ((16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 2 / 3) * (b / α) ^ (2 * h) *
        highSpectralTotal G α (r + s) := by
  have hb0 : 0 ≤ b := (by norm_num : (0 : ℝ) ≤ 1).trans ((core_cutoff_gt_one R hR).trans_le hb).le
  calc
    _ ≤ ((((16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 2 / 3) * b ^ (2 * h)) / α ^ (2 * h)) *
        highSpectralTotal G α (r + s) := spectral_correlation_of_moment G b α hbα hα h r s hr hs _
      (by positivity) (fun u => cubic_local_weighted_spectral_moment_of_ball_rank G hc h3 h R hh hR horder hball b hb hb2 u)
    _ = _ := by rw [div_pow]; ring

theorem cubic_local_spectral_correlation (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hb2 : b ≤ 2)
    (hbα : b ≤ α) (hα : 0 < α) (r s : ℕ) (hr : 2 * h ≤ r) (hs : 2 * h ≤ s) :
    (∑ u : V, highSpectralSum G b r u * highSpectralSum G α s u) ≤
      ((16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 2 / 3) * (b / α) ^ (2 * h) *
        highSpectralTotal G α (r + s) :=
  cubic_local_spectral_correlation_of_ball_rank G hc h3 h R hh hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) b α hb hb2 hbα hα r s hr hs

theorem cubic_sparse_return_spectral_le (h3 : G.IsRegularOfDegree 3)
    (R : ℕ) (hR : 3 ≤ R) (b α : ℝ)
    (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b ≤ α) (hα2 : α ≤ 2)
    (r : ℕ) (hr : 0 < r) (u : V) :
    ((nonbacktrackingWalks G r u u).card : ℝ) ≤ 2 * highSpectralSum G α r u + 2 * α ^ r := by
  have hb1 := (core_cutoff_gt_one R hR).trans_le hb
  have hbp : 0 < b := by linarith
  have hbsq := core_cutoff_sq_gt_three R hR b hb
  have hαp : 0 < α := hbp.trans_le hbα
  have hC : spectralCoefficient b ≤ 2 := by
    dsimp [spectralCoefficient]
    apply (div_le_iff₀ (by linarith : 0 < b ^ 2 - 2)).mpr
    nlinarith
  calc
    _ ≤ spectralCoefficient b * highSpectralSum G α r u + spectralCoefficient b * α ^ r :=
      cubic_return_two_cutoff_bound G h3 b α hbp (by linarith) hbα hα2 r hr u
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hC (highSpectralSum_nonneg G α r u))
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hαp.le _))

end ErdosGyarfas
