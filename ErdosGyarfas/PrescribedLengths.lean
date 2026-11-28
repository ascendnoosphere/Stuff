import ErdosGyarfas.CyclicTrace
import ErdosGyarfas.RepeatedVertices
import ErdosGyarfas.TraceBounds

/-! Checked prescribed even cycle lengths under the girth-dependent inequality. -/

namespace ErdosGyarfas

open SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_trace_gt_half (hc : G.IsRegularOfDegree 3) (q : ℕ) (heven : Even q)
    (hlen : 2 * log₂ (Fintype.card V) + 4 ≤ (q : ℝ)) :
    (2 : ℝ) ^ (q - 1) < Matrix.trace (nonbacktrackingMatrix G ^ q) := by
  obtain ⟨k, hk⟩ := heven
  have hq : q = 2 * k := by omega
  have hqr : (q : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hq
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hlog : 0 ≤ log₂ (Fintype.card V) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have hkr : log₂ (Fintype.card V) + 2 ≤ (k : ℝ) := by linarith
  have hkpos : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hfour : 4 * (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      _ = (2 : ℝ) ^ (log₂ (Fintype.card V) + 2) := by
        rw [Real.rpow_add (by norm_num)]
        change _ = (2 : ℝ) ^ Real.logb 2 (Fintype.card V) * 2 ^ (2 : ℝ)
        rw [Real.rpow_logb (by norm_num) (by norm_num) hn]
        norm_num
        ring
      _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hkr
      _ = _ := Real.rpow_natCast _ _
  have ht := cubic_trace_even_lower G hc k hkpos
  have hpow : (2 : ℝ) ^ (2 * k) = (2 ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  have hhalf : (2 : ℝ) ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
    ring
  have hm := mul_le_mul_of_nonneg_right hfour (by positivity : (0 : ℝ) ≤ 2 ^ k)
  rw [hq]
  nlinarith

theorem cubic_hasCycleLength_of_prescribed (hc : G.IsRegularOfDegree 3) (q : ℕ)
    (heven : Even q) (hlen : 2 * log₂ (Fintype.card V) + 4 ≤ (q : ℝ))
    (hgap : (9 / 2 : ℝ) * Fintype.card V * (q : ℝ) ^ 2 <
      (2 : ℝ) ^ (2 * halfGirth G.girth)) : HasCycleLength G q := by
  have hlog : 0 ≤ log₂ (Fintype.card V) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have hq3 : 3 ≤ q := by
    have : (3 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  have ht := cubic_trace_gt_half G hc q heven hlen
  apply hasCycleLength_of_nonsimple_lt_trace G q hq3
  by_cases hsmall : q < 2 * G.girth
  · rw [nonsimpleClosed_eq_empty_of_lt_two_girth G q hsmall]
    simpa only [Finset.card_empty, Nat.cast_zero] using
      lt_trans (pow_pos (by norm_num : (0 : ℝ) < 2) (q - 1)) ht
  have hh := halfGirth_bounds (cubic_girth_ge_three G hc)
  have hqh : 2 * halfGirth G.girth ≤ q := by omega
  have hpow : (2 : ℝ) ^ (2 * halfGirth G.girth) *
      2 ^ (q - 2 * halfGirth G.girth) = 2 ^ q := by
    rw [← pow_add, Nat.add_sub_of_le hqh]
  have hm := mul_lt_mul_of_pos_right hgap
    (pow_pos (by norm_num : (0 : ℝ) < 2) (q - 2 * halfGirth G.girth))
  rw [hpow] at hm
  have hhalf : (2 : ℝ) ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
    ring
  have hd := cubic_card_nonsimpleClosed_real_le G hc q
  exact hd.trans_lt (lt_trans (by nlinarith) ht)

/-- The first source document's main statement now has an actual proof. -/
theorem prescribedEvenLengths {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    PrescribedEvenLengths G := by
  intro hn hc q heven hlen hgap
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply cubic_hasCycleLength_of_prescribed G hc q heven
  · simpa only [Fintype.card_fin] using hlen
  · simpa only [Fintype.card_fin] using hgap

theorem log₂_nat_ge_six {n : ℕ} (hn : 64 ≤ n) : 6 ≤ log₂ n := by
  have hnr : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hnpos).mpr
  norm_num
  exact hn

/-- The inequality and open interval formulations have the same endpoint. -/
theorem prescribed_inequality_iff (n q h : ℕ) (hn : 0 < n) :
    (9 / 2 : ℝ) * n * (q : ℝ) ^ 2 < (2 : ℝ) ^ (2 * h) ↔
      (q : ℝ) < Real.sqrt 2 / 3 * (2 : ℝ) ^ h / Real.sqrt n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hspos : 0 < Real.sqrt 2 / 3 * (2 : ℝ) ^ h / Real.sqrt n := by positivity
  have hsq : (Real.sqrt 2 / 3 * (2 : ℝ) ^ h / Real.sqrt n) ^ 2 =
      ((2 / 9 : ℝ) * (2 ^ h) ^ 2) / n := by
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (le_of_lt hnpos)]
    norm_num
  have hpow : (2 : ℝ) ^ (2 * h) = (2 ^ h) ^ 2 := by rw [mul_comm 2 h, pow_mul]
  rw [← sq_lt_sq₀ (by positivity : (0 : ℝ) ≤ q) (le_of_lt hspos), hsq, lt_div_iff₀ hnpos, hpow]
  constructor <;> intro he <;> nlinarith

/-- The stronger girth bound gives the full interval and its dyadic cycle. -/
theorem originalGirthCorollary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    OriginalGirthCorollary G := by
  intro hn hc hgir
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have ht := log₂_nat_ge_six hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htpos : 0 < log₂ n := by linarith
  have hg := cubic_girth_ge_three G hc
  have hh := halfGirth_bounds hg
  have hround : (G.girth : ℝ) - 2 ≤ ((2 * halfGirth G.girth : ℕ) : ℝ) := by
    have hr : ((G.girth - 2 : ℕ) : ℝ) ≤ ((2 * halfGirth G.girth : ℕ) : ℝ) := by
      exact_mod_cast hh.2.1
    simpa only [Nat.cast_sub (by omega : 2 ≤ G.girth), Nat.cast_ofNat] using hr
  have hexp : log₂ n + log₂ (log₂ n) + log₂ (log₂ n) + 7 ≤
      ((2 * halfGirth G.girth : ℕ) : ℝ) := by linarith
  have hcalc : (2 : ℝ) ^ (log₂ n + log₂ (log₂ n) + log₂ (log₂ n) + 7) =
      128 * n * log₂ n ^ 2 := by
    simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    change (2 : ℝ) ^ Real.logb 2 (n : ℝ) *
      2 ^ Real.logb 2 (log₂ n) * 2 ^ Real.logb 2 (log₂ n) * 2 ^ (7 : ℝ) = _
    rw [Real.rpow_logb (by norm_num) (by norm_num) hnpos,
      Real.rpow_logb (by norm_num) (by norm_num) htpos]
    norm_num
    ring
  have hlarge : 128 * (n : ℝ) * log₂ n ^ 2 ≤ (2 : ℝ) ^ (2 * halfGirth G.girth) := by
    calc
      _ = (2 : ℝ) ^ (log₂ n + log₂ (log₂ n) + log₂ (log₂ n) + 7) := hcalc.symm
      _ ≤ (2 : ℝ) ^ (((2 * halfGirth G.girth : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = _ := Real.rpow_natCast _ _
  have hcycles : ∀ q : ℕ, Even q → 2 * log₂ n + 4 ≤ (q : ℝ) →
      (q : ℝ) < (16 / 3 : ℝ) * log₂ n → HasCycleLength G q := by
    intro q heven hlo hhi
    apply prescribedEvenLengths G hn hc q heven hlo
    have hsq : (q : ℝ) ^ 2 < ((16 / 3 : ℝ) * log₂ n) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q]
    calc
      _ < (9 / 2 : ℝ) * n * ((16 / 3 : ℝ) * log₂ n) ^ 2 :=
        mul_lt_mul_of_pos_left hsq (by positivity)
      _ = 128 * n * log₂ n ^ 2 := by ring
      _ ≤ _ := hlarge
  exact ⟨hcycles, dyadic_cycle_of_even_interval G ht hcycles⟩

end ErdosGyarfas
