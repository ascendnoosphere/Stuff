import ErdosGyarfas.CyclicTrace
import ErdosGyarfas.RepeatedVertices
import ErdosGyarfas.SpectralCorrelation

/-! A finite cycle certificate combines graph counts with the two spectral cutoffs. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset

noncomputable def spectralCoefficient (b : ℝ) : ℝ := (b ^ 2 - 1) / (b ^ 2 - 2)

noncomputable def returnCap (h r : ℕ) : ℝ := (3 / 2 : ℝ) * 2 ^ (r - h)

noncomputable def returnError (b : ℝ) (h r : ℕ) : ℝ :=
  min (returnCap h r) (spectralCoefficient b * b ^ r)

noncomputable def collisionErrorSum (b c : ℝ) (h g q : ℕ) : ℝ :=
  ∑ r ∈ Icc g (q / 2), returnError b h r / c ^ r

noncomputable def intervalCertificateValue (b c : ℝ) (h g n q : ℕ) : ℝ :=
  (spectralCoefficient b ^ 2 / 3) * (q : ℝ) ^ 2 * (2 / c ^ 2) ^ h +
    spectralCoefficient b * q * collisionErrorSum b c h g q +
    (3 * spectralCoefficient b / 4) * n * (q : ℝ) ^ 2 / 2 ^ h * (c / 2) ^ (q / 2)

theorem spectralCoefficient_nonneg (b : ℝ) (hb : 2 < b ^ 2) : 0 ≤ spectralCoefficient b :=
  div_nonneg (by linarith) (by linarith)

theorem returnError_nonneg (b : ℝ) (hb : 0 ≤ b) (hb2 : 2 < b ^ 2) (h r : ℕ) :
    0 ≤ returnError b h r :=
  le_min (by dsimp [returnCap]; positivity)
    (mul_nonneg (spectralCoefficient_nonneg b hb2) (pow_nonneg hb _))

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_return_mixed_bound (hc : G.IsRegularOfDegree 3) (b : ℝ) (hb : 0 < b)
    (hb2 : 2 < b ^ 2) (hbmax : b ≤ 2) (h r : ℕ) (hshort : 2 * h < G.girth)
    (hr : G.girth ≤ r) (u : V) :
    ((nonbacktrackingWalks G r u u).card : ℝ) ≤
      spectralCoefficient b * highSpectralSum G b r u + returnError b h r := by
  have hcap : ((nonbacktrackingWalks G r u u).card : ℝ) ≤ returnCap h r :=
    cubic_card_return_real_le G hc r h u (by omega) hshort
  have hspec := cubic_return_spectral_bound G hc b hb hb2 hbmax r (by omega) u
  have hnonneg : 0 ≤ spectralCoefficient b * highSpectralSum G b r u :=
    mul_nonneg (spectralCoefficient_nonneg b hb2) (highSpectralSum_nonneg G b r u)
  unfold returnError
  by_cases hmin : returnCap h r ≤ spectralCoefficient b * b ^ r
  · rw [min_eq_left hmin]
    linarith
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hmin))]
    exact hspec

theorem cubic_return_two_cutoff_bound (hc : G.IsRegularOfDegree 3) (b c : ℝ) (hb : 0 < b)
    (hb2 : 2 < b ^ 2) (hbc : b ≤ c) (hcmax : c ≤ 2) (r : ℕ) (hr : 0 < r) (u : V) :
    ((nonbacktrackingWalks G r u u).card : ℝ) ≤
      spectralCoefficient b * highSpectralSum G c r u + spectralCoefficient b * c ^ r := by
  have hcpos : 0 < c := lt_of_lt_of_le hb hbc
  have hc2 : 2 < c ^ 2 := by nlinarith
  have he := cubic_return_spectral_bound G hc c hcpos hc2 hcmax r hr u
  calc
    _ ≤ spectralCoefficient c * (highSpectralSum G c r u + c ^ r) := by simpa [spectralCoefficient, mul_add] using he
    _ ≤ spectralCoefficient b * (highSpectralSum G c r u + c ^ r) :=
      mul_le_mul_of_nonneg_right (root_coefficient_antitone b c hb hb2 hbc)
        (add_nonneg (highSpectralSum_nonneg G c r u) (pow_nonneg (le_of_lt hcpos) r))
    _ = _ := by ring

theorem cubic_return_product_bound (hc : G.IsRegularOfDegree 3) (b c : ℝ) (hb : 0 < b)
    (hb2 : 2 < b ^ 2) (hbc : b ≤ c) (hcmax : c ≤ 2) (h r s : ℕ)
    (hshort : 2 * h < G.girth) (hr : G.girth ≤ r) (hs : G.girth ≤ s) (u : V) :
    ((nonbacktrackingWalks G r u u).card : ℝ) * (nonbacktrackingWalks G s u u).card ≤
      spectralCoefficient b ^ 2 * (highSpectralSum G b r u * highSpectralSum G c s u) +
        spectralCoefficient b * returnError b h r * highSpectralSum G c s u +
        spectralCoefficient b * returnCap h r * c ^ s := by
  have hC := spectralCoefficient_nonneg b hb2
  have hcpos : 0 < c := lt_of_lt_of_le hb hbc
  have hfs := cubic_return_two_cutoff_bound G hc b c hb hb2 hbc hcmax s (by omega) u
  have hfr := cubic_return_mixed_bound G hc b hb hb2 (hbc.trans hcmax) h r hshort hr u
  have hcap : ((nonbacktrackingWalks G r u u).card : ℝ) ≤ returnCap h r :=
    cubic_card_return_real_le G hc r h u (by omega) hshort
  calc
    _ ≤ ((nonbacktrackingWalks G r u u).card : ℝ) *
        (spectralCoefficient b * highSpectralSum G c s u + spectralCoefficient b * c ^ s) :=
      mul_le_mul_of_nonneg_left hfs (Nat.cast_nonneg _)
    _ = (spectralCoefficient b * highSpectralSum G c s u) * (nonbacktrackingWalks G r u u).card +
        (spectralCoefficient b * c ^ s) * (nonbacktrackingWalks G r u u).card := by ring
    _ ≤ (spectralCoefficient b * highSpectralSum G c s u) *
        (spectralCoefficient b * highSpectralSum G b r u + returnError b h r) +
        (spectralCoefficient b * c ^ s) * returnCap h r :=
      add_le_add (mul_le_mul_of_nonneg_left hfr (mul_nonneg hC (highSpectralSum_nonneg G c s u)))
        (mul_le_mul_of_nonneg_left hcap (mul_nonneg hC (pow_nonneg (le_of_lt hcpos) _)))
    _ = _ := by ring

theorem returnCap_mul_pow_le (c : ℝ) (hc : 0 < c) (hcmax : c ≤ 2)
    (h q r : ℕ) (hrh : h ≤ r) (hrq : r ≤ q / 2) :
    returnCap h r * c ^ (q - r) ≤ (3 / 2 : ℝ) * 2 ^ (q - h) * (c / 2) ^ (q / 2) := by
  have hrq' : r ≤ q := by omega
  have hpow : (2 : ℝ) ^ (q - h) = 2 ^ (r - h) * 2 ^ (q - r) := by
    rw [← pow_add, show r - h + (q - r) = q - h by omega]
  have he : returnCap h r * c ^ (q - r) =
      (3 / 2 : ℝ) * 2 ^ (q - h) * (c / 2) ^ (q - r) := by
    rw [hpow, div_pow]
    unfold returnCap
    field_simp
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_of_le_one (by positivity) (by linarith : c / 2 ≤ 1) (by omega)

theorem cubic_return_product_sum_bound (hc : G.IsRegularOfDegree 3) (b c : ℝ) (hb : 0 < b)
    (hb2 : 2 < b ^ 2) (hbc : b ≤ c) (hcmax : c ≤ 2) (h q r : ℕ) (hpos : 0 < h)
    (hshort : 2 * h < G.girth) (hr : r ∈ Icc G.girth (q / 2)) :
    (∑ u : V, ((nonbacktrackingWalks G r u u).card : ℝ) * (nonbacktrackingWalks G (q - r) u u).card) ≤
      (spectralCoefficient b ^ 2 * (2 / 3 : ℝ) * (2 / c ^ 2) ^ h +
        spectralCoefficient b * (returnError b h r / c ^ r)) * highSpectralTotal G c q +
        (3 * spectralCoefficient b / 2) * Fintype.card V * 2 ^ (q - h) * (c / 2) ^ (q / 2) := by
  classical
  obtain ⟨hrg, hrq⟩ := mem_Icc.mp hr
  have hsg : G.girth ≤ q - r := by omega
  have hcpos : 0 < c := lt_of_lt_of_le hb hbc
  have hC := spectralCoefficient_nonneg b hb2
  have hL := returnError_nonneg b (le_of_lt hb) hb2 h r
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun u _ =>
    cubic_return_product_bound G hc b c hb hb2 hbc hcmax h r (q - r) hshort hrg hsg u)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sum_highSpectralSum] at hsum
  have hcorr := cubic_spectral_correlation G hc b c hbc hcpos h r (q - r) hpos hshort (by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega : r ≤ q)] at hcorr
  have hsecond := highSpectralTotal_sub_le G c hcpos q r (by omega)
  have hthird := returnCap_mul_pow_le c hcpos hcmax h q r (by omega) hrq
  calc
    _ ≤ spectralCoefficient b ^ 2 * (∑ u : V, highSpectralSum G b r u * highSpectralSum G c (q - r) u) +
        spectralCoefficient b * returnError b h r * highSpectralTotal G c (q - r) +
        Fintype.card V * (spectralCoefficient b * returnCap h r * c ^ (q - r)) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hsum
    _ ≤ spectralCoefficient b ^ 2 * ((2 / 3 : ℝ) * (2 / c ^ 2) ^ h * highSpectralTotal G c q) +
        spectralCoefficient b * returnError b h r * (highSpectralTotal G c q / c ^ r) +
        Fintype.card V * (spectralCoefficient b * ((3 / 2 : ℝ) * 2 ^ (q - h) * (c / 2) ^ (q / 2))) := by
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_left hcorr (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hsecond (mul_nonneg hC hL))
      · have he := mul_le_mul_of_nonneg_left hthird
          (mul_nonneg (Nat.cast_nonneg (Fintype.card V)) hC)
        simpa only [mul_assoc] using he
    _ = _ := by ring

theorem cubic_nonsimple_spectral_bound [Nonempty V] (hc : G.IsRegularOfDegree 3)
    (b c : ℝ) (hb : 0 < b) (hb2 : 2 < b ^ 2) (hbc : b ≤ c) (hcmax : c ≤ 2)
    (h q : ℕ) (hpos : 0 < h) (hshort : 2 * h < G.girth) :
    ((nonsimpleClosed G q).card : ℝ) ≤
      ((spectralCoefficient b ^ 2 / 3) * (q : ℝ) ^ 2 * (2 / c ^ 2) ^ h +
        spectralCoefficient b * q * collisionErrorSum b c h G.girth q) * highSpectralTotal G c q +
        (3 * spectralCoefficient b / 4) * Fintype.card V * (q : ℝ) ^ 2 *
          2 ^ (q - h) * (c / 2) ^ (q / 2) := by
  classical
  let A := spectralCoefficient b ^ 2 * (2 / 3 : ℝ) * (2 / c ^ 2) ^ h
  let S := highSpectralTotal G c q
  let E := (3 * spectralCoefficient b / 2) * Fintype.card V *
    2 ^ (q - h) * (c / 2) ^ (q / 2)
  have hcpos : 0 < c := lt_of_lt_of_le hb hbc
  have hC := spectralCoefficient_nonneg b hb2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hS : 0 ≤ S := highSpectralTotal_nonneg G hc c q
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hd : ((nonsimpleClosed G q).card : ℝ) ≤ (q : ℝ) *
      ∑ r ∈ Icc G.girth (q / 2), ∑ u : V,
        ((nonbacktrackingWalks G r u u).card : ℝ) * (nonbacktrackingWalks G (q - r) u u).card := by
    exact_mod_cast card_nonsimpleClosed_le G q
  have hN : ((Icc G.girth (q / 2)).card : ℝ) ≤ (q : ℝ) / 2 := by
    have hg := cubic_girth_ge_three G hc
    have hn : 2 * (Icc G.girth (q / 2)).card ≤ q := by rw [Nat.card_Icc]; omega
    have hnr : (2 : ℝ) * (Icc G.girth (q / 2)).card ≤ q := by exact_mod_cast hn
    linarith
  calc
    _ ≤ (q : ℝ) * ∑ r ∈ Icc G.girth (q / 2),
        ((A + spectralCoefficient b * (returnError b h r / c ^ r)) * S + E) :=
      hd.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun r hr => cubic_return_product_sum_bound G hc b c hb hb2 hbc hcmax h q r hpos hshort hr) hq0)
    _ = (q : ℝ) * (((Icc G.girth (q / 2)).card : ℝ) * A * S +
        spectralCoefficient b * collisionErrorSum b c h G.girth q * S +
        ((Icc G.girth (q / 2)).card : ℝ) * E) := by
      simp only [add_mul, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul,
        collisionErrorSum]
    _ ≤ (q : ℝ) * (((q : ℝ) / 2) * A * S +
        spectralCoefficient b * collisionErrorSum b c h G.girth q * S + ((q : ℝ) / 2) * E) := by
      apply mul_le_mul_of_nonneg_left _ hq0
      exact add_le_add
        (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hA) hS) _)
        (mul_le_mul_of_nonneg_right hN hE)
    _ = _ := by dsimp only [A, S, E]; ring

/-- A finite numerical inequality gives a genuine simple cycle in the native graph. -/
theorem cubic_cycle_of_spectral_certificate [Nonempty V] (hc : G.IsRegularOfDegree 3)
    (b c : ℝ) (hb : 0 < b) (hb2 : 2 < b ^ 2) (hbc : b ≤ c) (hcmax : c < 2)
    (h q : ℕ) (hpos : 0 < h) (hshort : 2 * h < G.girth) (hq3 : 3 ≤ q) (heven : Even q)
    (hcert : intervalCertificateValue b c h G.girth (Fintype.card V) q <
      1 - 2 * Fintype.card V / (2 : ℝ) ^ (q / 2)) : HasCycleLength G q := by
  classical
  let A := (spectralCoefficient b ^ 2 / 3) * (q : ℝ) ^ 2 * (2 / c ^ 2) ^ h +
    spectralCoefficient b * q * collisionErrorSum b c h G.girth q
  let B := (3 * spectralCoefficient b / 4) * Fintype.card V * (q : ℝ) ^ 2 /
    2 ^ h * (c / 2) ^ (q / 2)
  let η := 2 * Fintype.card V / (2 : ℝ) ^ (q / 2)
  let p := (2 : ℝ) ^ q
  let S := highSpectralTotal G c q
  have hcpos : 0 < c := lt_of_lt_of_le hb hbc
  have hC := spectralCoefficient_nonneg b hb2
  have hW : 0 ≤ collisionErrorSum b c h G.girth q :=
    sum_nonneg fun r _ => div_nonneg (returnError_nonneg b (le_of_lt hb) hb2 h r) (by positivity)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have herror : A + B < 1 - η := hcert
  have hηlt : η < 1 := by linarith
  obtain ⟨k, hk⟩ := heven
  have hq : q = 2 * k := by omega
  have hhalf : q / 2 = k := by omega
  have hηp : η * p = 2 * Fintype.card V * (2 : ℝ) ^ k := by
    dsimp only [η, p]
    rw [hhalf, hq, mul_comm 2 k, pow_mul]
    field_simp
    ring
  have hT : S - η * p ≤ Matrix.trace (nonbacktrackingMatrix G ^ q) := by
    have he := cubic_trace_high_lower G hc c k (by omega)
    rw [← hq, ← hηp] at he
    exact he
  have hS : p ≤ S := highSpectralTotal_ge_two_pow G hc c hcmax q
  have hTpos : 0 < Matrix.trace (nonbacktrackingMatrix G ^ q) := by
    have he := mul_pos (sub_pos.mpr hηlt) hp
    nlinarith
  apply hasCycleLength_of_nonsimple_lt_trace G q hq3
  by_cases hsmall : q < 2 * G.girth
  · rw [nonsimpleClosed_eq_empty_of_lt_two_girth G q hsmall]
    simpa only [Finset.card_empty, Nat.cast_zero] using hTpos
  have hqh : h ≤ q := by omega
  have hpow : (2 : ℝ) ^ (q - h) = 2 ^ q / 2 ^ h := by
    apply (eq_div_iff (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) h))).mpr
    rw [← pow_add, Nat.sub_add_cancel hqh]
  have hD : ((nonsimpleClosed G q).card : ℝ) ≤ A * S + B * p := by
    have he := cubic_nonsimple_spectral_bound G hc b c hb hb2 hbc (le_of_lt hcmax) h q hpos hshort
    rw [hpow] at he
    convert he using 1
    dsimp only [A, B, S, p]
    ring
  have hSA := mul_le_mul_of_nonneg_left hS (show 0 ≤ 1 - A by linarith)
  have hgap := mul_lt_mul_of_pos_right herror hp
  nlinarith

end ErdosGyarfas
