import ErdosGyarfas.Parameters
import Mathlib.Data.Complex.ExponentialBounds

/-! Exact radius, edge budget, and rank bounds for the logarithmic witness. -/

namespace ErdosGyarfas

theorem log₂_add_two_le_quarter {u : ℝ} (hu : 20 ≤ u) : log₂ (u + 2) ≤ u / 4 := by
  have hp : 0 < u + 2 := by linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0 : ℝ) < 22))
  rw [Real.log_div (ne_of_gt hp) (by norm_num)] at ht
  have hln : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog22 : log₂ 22 ≤ 5 := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 22)).mpr
    norm_num
  have hd : log₂ (u + 2) - log₂ 22 ≤ (u - 20) / 4 := by
    unfold log₂ Real.logb
    rw [← sub_div]
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ Real.log 2 - 2 / 3 by linarith)]
  linarith

theorem witnessRank_cube_le {n : ℕ} (ht : 0 ≤ log₂ n)
    (hu : 0 < log₂ (log₂ n + 2)) :
    (witnessRank n : ℝ) ^ 3 ≤ log₂ n / (4096 * log₂ (log₂ n + 2)) := by
  have hx : 0 ≤ log₂ n / (4096 * log₂ (log₂ n + 2)) := div_nonneg ht (by positivity)
  have hf := Nat.floor_le (Real.rpow_nonneg hx (1 / 3 : ℝ))
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
    ⌊(log₂ n / (4096 * log₂ (log₂ n + 2))) ^ (1 / 3 : ℝ)⌋₊) hf 3
  have he : ((log₂ n / (4096 * log₂ (log₂ n + 2))) ^ (1 / 3 : ℝ)) ^ 3 =
      log₂ n / (4096 * log₂ (log₂ n + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  simpa only [he, witnessRank] using hpow

theorem witnessRank_strict_lower {n : ℕ} (ht : 0 ≤ log₂ n)
    (hu : 0 < log₂ (log₂ n + 2)) :
    (1 / 16 : ℝ) * (log₂ n / log₂ (log₂ n + 2)) ^ (1 / 3 : ℝ) <
      (witnessRank n : ℝ) + 1 := by
  have he : (log₂ n / (4096 * log₂ (log₂ n + 2))) ^ (1 / 3 : ℝ) =
      (1 / 16 : ℝ) * (log₂ n / log₂ (log₂ n + 2)) ^ (1 / 3 : ℝ) := by
    rw [show log₂ n / (4096 * log₂ (log₂ n + 2)) =
      (1 / 16 : ℝ) ^ 3 * (log₂ n / log₂ (log₂ n + 2)) by ring]
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ 3)
      (div_nonneg ht (le_of_lt hu)), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    norm_num
  rw [← he]
  exact Nat.lt_floor_add_one _

theorem sparseRadius_pos {n R : ℕ} (ht : 2 ≤ log₂ n) (hR : 3 ≤ R) :
    0 < sparseRadius n R := by
  have hu : 2 ≤ log₂ (log₂ n + 2) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
      (by linarith : 0 < log₂ n + 2)).mpr
    norm_num
    linarith
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show 1 ≤ log₂ (log₂ n + 2) + 2 by linarith)
  have hc : (0 : ℝ) < 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < (R - 1 : ℕ) := by exact_mod_cast (show 0 < R - 1 by omega)
    positivity
  have hlc := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show
    1 ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 + 1 by linarith)
  unfold sparseRadius
  apply Nat.ceil_pos.mpr
  dsimp only
  apply mul_pos (by positivity)
  change 0 < log₂ (log₂ n + 2) + log₂ (log₂ (log₂ n + 2) + 2) +
    2 * log₂ (16 * ((R - 1 : ℕ) : ℝ) ^ 2 + 1) + 10
  change 0 ≤ log₂ (log₂ (log₂ n + 2) + 2) at hl
  change 0 ≤ log₂ (16 * ((R - 1 : ℕ) : ℝ) ^ 2 + 1) at hlc
  linarith

theorem sparseLength_isDyadic {n R : ℕ} (ht : 2 ≤ log₂ n) (hR : 3 ≤ R) :
    IsDyadic (sparseLength n R) := by
  have hh := sparseRadius_pos ht hR
  have hhr : (1 : ℝ) ≤ sparseRadius n R := by exact_mod_cast hh
  apply roundPowerTwo_isDyadic
  nlinarith

theorem sparseRadius_le_logarithmic {n : ℕ} (ht : 2 ≤ log₂ n)
    (hu : 20 ≤ log₂ (log₂ n + 2)) (hR : 3 ≤ witnessRank n) :
    (sparseRadius n (witnessRank n) : ℝ) ≤
      257 * (witnessRank n : ℝ) ^ 2 * log₂ (log₂ n + 2) := by
  let R := witnessRank n
  let u := log₂ (log₂ n + 2)
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  have hRr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hup : 0 < u := by dsimp [u]; linarith
  have hcube : (R : ℝ) ^ 3 ≤ log₂ n := by
    have hb := witnessRank_cube_le (by linarith : 0 ≤ log₂ n) hup
    have hd : 1 ≤ 4096 * u := by dsimp [u]; linarith
    exact hb.trans (div_le_self (by linarith) hd)
  have hlogR : log₂ R ≤ u / 3 := by
    have he : log₂ ((R : ℝ) ^ 3) ≤ u :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (show
        (R : ℝ) ^ 3 ≤ log₂ n + 2 by linarith)
    change Real.logb 2 ((R : ℝ) ^ 3) ≤ u at he
    rw [Real.logb_pow] at he
    norm_num only [Nat.cast_ofNat] at he
    change Real.logb 2 (R : ℝ) ≤ u / 3
    linarith
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc : c ≤ 16 * (R : ℝ) ^ 2 := by
    have hm : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
    dsimp [c]
    rw [hm]
    nlinarith
  have hclog : log₂ (c + 1) ≤ 5 + 2 * log₂ R := by
    have h32 : Real.logb 2 (32 : ℝ) = 5 := by
      have he := Real.logb_pow (2 : ℝ) 2 5
      norm_num at he
      exact he
    have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < c + 1) (show c + 1 ≤ 32 * (R : ℝ) ^ 2 by nlinarith)
    change Real.logb 2 (c + 1) ≤ _
    convert he using 1
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
    simp only [h32, log₂, Nat.cast_ofNat]
  have hbracket : u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10 ≤ 4 * u := by
    have hl := log₂_add_two_le_quarter hu
    change log₂ (u + 2) ≤ u / 4 at hl
    dsimp [u] at hu ⊢
    dsimp [u] at hl hclog hlogR
    linarith
  have hh : (sparseRadius n R : ℝ) < 16 * c * u + 1 := by
    have hnonneg : 0 ≤ 4 * c * (u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10) := by
      have h1 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ u + 2 by linarith)
      have h2 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show 1 ≤ c + 1 by linarith)
      change 0 ≤ 4 * c * (u + Real.logb 2 (u + 2) + 2 * Real.logb 2 (c + 1) + 10)
      positivity
    have hceil := Nat.ceil_lt_add_one hnonneg
    have hmul := mul_le_mul_of_nonneg_left hbracket (show 0 ≤ 4 * c by positivity)
    change (sparseRadius n R : ℝ) < _ at hceil
    linarith
  calc
    _ ≤ 16 * c * u + 1 := le_of_lt hh
    _ ≤ 256 * (R : ℝ) ^ 2 * u + 1 := by nlinarith
    _ ≤ _ := by nlinarith [show 1 ≤ (R : ℝ) ^ 2 * u by nlinarith]

theorem sparseBudget_lt_logarithmic {n : ℕ} (ht : 2 ≤ log₂ n)
    (hu : 20 ≤ log₂ (log₂ n + 2)) (hR : 3 ≤ witnessRank n) :
    (sparseBudget n (witnessRank n) : ℝ) < log₂ n := by
  let R := witnessRank n
  let u := log₂ (log₂ n + 2)
  let h := sparseRadius n R
  change 20 ≤ u at hu
  have hRr : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hh := sparseRadius_le_logarithmic ht hu hR
  have hcube := witnessRank_cube_le (n := n) (by linarith : 0 ≤ log₂ n) (by linarith : 0 < u)
  have hcu : (R : ℝ) ^ 3 * u ≤ log₂ n / 4096 := by
    have he := (le_div_iff₀ (by linarith : 0 < 4096 * u)).mp hcube
    nlinarith
  have hbudget : (sparseBudget n R : ℝ) < 8 * (R : ℝ) * h + 4 * R := by
    unfold sparseBudget
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 4 * R)]
    push_cast
    nlinarith [show (0 : ℝ) ≤ h by positivity]
  calc
    _ < 8 * (R : ℝ) * h + 4 * R := hbudget
    _ ≤ 2056 * (R : ℝ) ^ 3 * u + 4 * R := by
      change (h : ℝ) ≤ 257 * (R : ℝ) ^ 2 * u at hh
      nlinarith
    _ ≤ 2057 * (R : ℝ) ^ 3 * u := by
      have he : 4 ≤ (R : ℝ) ^ 2 * u := by nlinarith
      have hm := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    _ ≤ (2057 / 4096 : ℝ) * log₂ n := by linarith
    _ < log₂ n := by linarith

theorem log₂_nat_bounds {n : ℕ} (hn : 4 ≤ n) : 2 ≤ log₂ n ∧ log₂ n < n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : 2 ≤ log₂ n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hnpos).mpr
    norm_num
    exact hn
  refine ⟨ht, ?_⟩
  have htangent := Real.log_le_sub_one_of_pos (div_pos hnpos (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div (ne_of_gt hnpos) (by norm_num)] at htangent
  have hln : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : Real.log n = log₂ n * Real.log 2 := by
    unfold log₂ Real.logb
    exact (div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).symm
  rw [he] at htangent
  nlinarith [mul_nonneg (show 0 ≤ log₂ n - 1 by linarith)
    (show 0 ≤ Real.log 2 - 2 / 3 by linarith)]

theorem witnessRank_order_bound {n : ℕ} (hn : 4 ≤ n)
    (hu : 20 ≤ log₂ (log₂ n + 2)) (hR : 3 ≤ witnessRank n) :
    2 * (witnessRank n - 1) < n := by
  have ht := log₂_nat_bounds hn
  have hb := witnessRank_cube_le (le_trans (by norm_num) ht.1) (by linarith)
  have hcube : (witnessRank n : ℝ) ^ 3 ≤ log₂ n :=
    hb.trans (div_le_self (by linarith [ht.1]) (by linarith))
  have hRr : (3 : ℝ) ≤ witnessRank n := by exact_mod_cast hR
  have hsmall : 2 * (witnessRank n : ℝ) ≤ (witnessRank n : ℝ) ^ 3 := by
    have hs : 2 ≤ (witnessRank n : ℝ) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ witnessRank n by positivity)
    nlinarith
  have he : (2 : ℝ) * witnessRank n < n := lt_of_le_of_lt (hsmall.trans hcube) ht.2
  have hnR : 2 * witnessRank n < n := by exact_mod_cast he
  omega

/-- The corollary follows from the dichotomy; the dichotomy is an explicit premise. -/
theorem logarithmicRankWitness_of_sparseRankDichotomy {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hd : SparseRankDichotomy G) :
    LogarithmicRankWitness G := by
  intro hc hreg hfree hu hR
  letI : Nonempty (Fin n) := hc.nonempty
  have hn : 4 ≤ n := by simpa only [Fintype.card_fin] using cubic_order_ge_four G hreg
  have ht := (log₂_nat_bounds hn).1
  have horder := witnessRank_order_bound hn hu hR
  rcases hd (witnessRank n) hR horder hc hreg with hcycle | ⟨J, hJc, hJr, hJe⟩
  · exact (hfree _ (sparseLength_isDyadic ht hR) hcycle).elim
  refine ⟨J, hJc, ?_, hJr, ?_⟩
  · have he : (Nat.card J.edgeSet : ℝ) ≤ sparseBudget n (witnessRank n) := by exact_mod_cast hJe
    exact he.trans_lt (sparseBudget_lt_logarithmic ht hu hR)
  · rw [hJr, Nat.cast_add, Nat.cast_one]
    exact witnessRank_strict_lower (by linarith) (by linarith)

end ErdosGyarfas
