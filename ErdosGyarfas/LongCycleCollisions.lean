import ErdosGyarfas.ShortCycleCollisions
import Mathlib.Algebra.GeomSum

/-! Long marked cycles are bounded by local returns and the two-cutoff correlation. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

noncomputable def sparseReturnCap (c b : ℝ) (h r : ℕ) : ℝ :=
  (9 / 4 : ℝ) * c * 2 ^ r * (b / 2) ^ h

noncomputable def sparseReturnError (c b : ℝ) (h r : ℕ) : ℝ :=
  min (sparseReturnCap c b h r) (2 * b ^ r)

theorem sparseReturnError_nonneg (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (h r : ℕ) :
    0 ≤ sparseReturnError c b h r := le_min (by dsimp [sparseReturnCap]; positivity) (by positivity)

theorem sparseReturnError_geometric_le (c b α : ℝ) (hb : 0 ≤ b) (hbα : b < α)
    (h q : ℕ) : (∑ r ∈ Icc (2 * h + 2) (q / 2), sparseReturnError c b h r / α ^ r) ≤
      2 * (b / α) ^ (2 * h) / (1 - b / α) := by
  have hα : 0 < α := hb.trans_lt hbα
  have hratio : 0 ≤ b / α := div_nonneg hb hα.le
  have hratio1 : b / α < 1 := (div_lt_one hα).mpr hbα
  calc
    _ ≤ ∑ r ∈ Icc (2 * h + 2) (q / 2), (2 * b ^ r) / α ^ r :=
      sum_le_sum fun r _ => div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg hα.le _)
    _ = 2 * ∑ r ∈ Icc (2 * h + 2) (q / 2), (b / α) ^ r := by simp only [div_pow, mul_div_assoc, mul_sum]
    _ ≤ 2 * ∑ r ∈ Ico (2 * h) (q / 2 + 1), (b / α) ^ r := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        have hh := mem_Icc.mp hr
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro r _ _; positivity
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hratio hratio1
        (m := 2 * h) (n := q / 2 + 1)) (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [mul_div_assoc] using he

theorem cubic_tail_power_le (n : ℝ) (hn : 0 ≤ n) (α : ℝ) (hα : 0 < α) (hα2 : α ≤ 2)
    (q r : ℕ) (hr : r ≤ q / 2) (hcancel : n * (α / 2) ^ (q / 2) ≤ 1) :
    n * (2 : ℝ) ^ r * α ^ (q - r) ≤ 2 ^ q := by
  have hrq : r ≤ q := by omega
  have hpow : (2 : ℝ) ^ q = 2 ^ r * 2 ^ (q - r) := by rw [← pow_add, Nat.add_sub_of_le hrq]
  have he : (2 : ℝ) ^ r * α ^ (q - r) = 2 ^ q * (α / 2) ^ (q - r) := by
    rw [hpow, div_pow]
    field_simp
    ring
  have hp : (α / 2) ^ (q - r) ≤ (α / 2) ^ (q / 2) :=
    pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
  calc
    _ = 2 ^ q * (n * (α / 2) ^ (q - r)) := by rw [mul_assoc, he]; ring
    _ ≤ 2 ^ q * (n * (α / 2) ^ (q / 2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp hn) (by positivity)
    _ ≤ 2 ^ q * 1 := mul_le_mul_of_nonneg_left hcancel (by positivity)
    _ = _ := mul_one _

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def longMarkedCollisions (h q : ℕ) : ℝ :=
  q * ∑ r ∈ Icc (2 * h + 2) (q / 2), ∑ v : V,
    ((simpleRootedCycles G r v).card : ℝ) * (nonbacktrackingWalks G (q - r) v v).card

theorem simpleRootedCycles_card_le_nonbacktrackingWalks (r : ℕ) (v : V) :
    (simpleRootedCycles G r v).card ≤ (nonbacktrackingWalks G r v v).card := by
  apply card_le_card
  intro p hp
  obtain ⟨hlen, hcycle⟩ := (mem_simpleRootedCycles G r v p).mp hp
  exact (mem_nonbacktrackingWalks G r v v p).mpr ⟨hlen, isCycle_nonbacktracking hcycle⟩

theorem cubic_sparse_return_mixed_le_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (b : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hb2 : b ≤ 2)
    (r : ℕ) (hr : h + 1 ≤ r) (u : V) :
    ((nonbacktrackingWalks G r u u).card : ℝ) ≤ 2 * highSpectralSum G b r u +
      sparseReturnError (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r := by
  have hcap := cubic_local_return_le_of_ball_rank G hc h3 h R hR horder hball b hb hb2 r hr u
  have hspec := cubic_sparse_return_spectral_le G h3 R hR b b hb le_rfl hb2 r (by omega) u
  have hH := highSpectralSum_nonneg G b r u
  unfold sparseReturnError
  by_cases he : sparseReturnCap (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r ≤ 2 * b ^ r
  · rw [min_eq_left he]
    exact hcap.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) hH))
  · rw [min_eq_right (le_of_lt (lt_of_not_ge he))]
    exact hspec

theorem cubic_sparse_return_mixed_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (b : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hb2 : b ≤ 2)
    (r : ℕ) (hr : h + 1 ≤ r) (u : V) :
    ((nonbacktrackingWalks G r u u).card : ℝ) ≤ 2 * highSpectralSum G b r u +
      sparseReturnError (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r :=
  cubic_sparse_return_mixed_le_of_ball_rank G hc h3 h R hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) b hb hb2 r hr u

theorem cubic_sparse_return_product_le_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b ≤ α) (hα2 : α ≤ 2)
    (r s : ℕ) (hr : h + 1 ≤ r) (hs : 0 < s) (u : V) :
    ((nonbacktrackingWalks G r u u).card : ℝ) * (nonbacktrackingWalks G s u u).card ≤
      4 * (highSpectralSum G b r u * highSpectralSum G α s u) +
      2 * sparseReturnError (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * highSpectralSum G α s u +
      2 * sparseReturnCap (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * α ^ s := by
  have hbp : 0 < b := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hb)
  have hαp := hbp.trans_le hbα
  have hfs := cubic_sparse_return_spectral_le G h3 R hR b α hb hbα hα2 s hs u
  have hfr := cubic_sparse_return_mixed_le_of_ball_rank G hc h3 h R hR horder hball b hb (hbα.trans hα2) r hr u
  have hcap := cubic_local_return_le_of_ball_rank G hc h3 h R hR horder hball b hb (hbα.trans hα2) r hr u
  calc
    _ ≤ ((nonbacktrackingWalks G r u u).card : ℝ) * (2 * highSpectralSum G α s u + 2 * α ^ s) :=
      mul_le_mul_of_nonneg_left hfs (by positivity)
    _ = (2 * highSpectralSum G α s u) * (nonbacktrackingWalks G r u u).card +
        (2 * α ^ s) * (nonbacktrackingWalks G r u u).card := by ring
    _ ≤ (2 * highSpectralSum G α s u) * (2 * highSpectralSum G b r u +
        sparseReturnError (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r) +
        (2 * α ^ s) * sparseReturnCap (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r :=
      add_le_add (mul_le_mul_of_nonneg_left hfr (mul_nonneg (by norm_num) (highSpectralSum_nonneg G α s u)))
        (mul_le_mul_of_nonneg_left hcap (by positivity))
    _ = _ := by ring

theorem cubic_sparse_return_product_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b ≤ α) (hα2 : α ≤ 2)
    (r s : ℕ) (hr : h + 1 ≤ r) (hs : 0 < s) (u : V) :
    ((nonbacktrackingWalks G r u u).card : ℝ) * (nonbacktrackingWalks G s u u).card ≤
      4 * (highSpectralSum G b r u * highSpectralSum G α s u) +
      2 * sparseReturnError (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * highSpectralSum G α s u +
      2 * sparseReturnCap (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * α ^ s :=
  cubic_sparse_return_product_le_of_ball_rank G hc h3 h R hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) b α hb hbα hα2 r s hr hs u

theorem cubic_sparse_return_product_sum_le_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b ≤ α) (hα2 : α ≤ 2)
    (q r : ℕ) (hr : r ∈ Icc (2 * h + 2) (q / 2)) :
    (∑ u : V, ((nonbacktrackingWalks G r u u).card : ℝ) * (nonbacktrackingWalks G (q - r) u u).card) ≤
      (4 * (((16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 2 / 3) * (b / α) ^ (2 * h)) +
        2 * (sparseReturnError (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r / α ^ r)) * highSpectralTotal G α q +
      (Fintype.card V : ℝ) * (2 * sparseReturnCap (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * α ^ (q - r)) := by
  obtain ⟨hrh, hrq⟩ := mem_Icc.mp hr
  have hrq' : r ≤ q := by omega
  have hbp : 0 < b := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hb)
  have hαp := hbp.trans_le hbα
  have hL := sparseReturnError_nonneg (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b (by positivity) hbp.le h r
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun u _ => cubic_sparse_return_product_le_of_ball_rank G hc h3
    h R hR horder hball b α hb hbα hα2 r (q - r) (by omega) (by omega) u)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sum_highSpectralSum] at hsum
  have hcorr := cubic_local_spectral_correlation_of_ball_rank G hc h3 h R hh hR horder hball b α hb
    (hbα.trans hα2) hbα hαp r (q - r) (by omega) (by omega)
  rw [Nat.add_sub_of_le hrq'] at hcorr
  have hsecond := highSpectralTotal_sub_le G α hαp q r hrq'
  calc
    _ ≤ 4 * (∑ u : V, highSpectralSum G b r u * highSpectralSum G α (q - r) u) +
        2 * sparseReturnError (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * highSpectralTotal G α (q - r) +
        (Fintype.card V : ℝ) * (2 * sparseReturnCap (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * α ^ (q - r)) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hsum
    _ ≤ 4 * ((((16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 2 / 3) * (b / α) ^ (2 * h)) * highSpectralTotal G α q) +
        2 * sparseReturnError (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * (highSpectralTotal G α q / α ^ r) +
        (Fintype.card V : ℝ) * (2 * sparseReturnCap (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * α ^ (q - r)) :=
      add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left hcorr (by norm_num))
        (mul_le_mul_of_nonneg_left hsecond (mul_nonneg (by norm_num) hL))) _
    _ = _ := by ring

theorem cubic_sparse_return_product_sum_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b ≤ α) (hα2 : α ≤ 2)
    (q r : ℕ) (hr : r ∈ Icc (2 * h + 2) (q / 2)) :
    (∑ u : V, ((nonbacktrackingWalks G r u u).card : ℝ) * (nonbacktrackingWalks G (q - r) u u).card) ≤
      (4 * (((16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 + 2 / 3) * (b / α) ^ (2 * h)) +
        2 * (sparseReturnError (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r / α ^ r)) * highSpectralTotal G α q +
      (Fintype.card V : ℝ) * (2 * sparseReturnCap (16 * ((R - 1 : ℕ) : ℝ) ^ 2) b h r * α ^ (q - r)) :=
  cubic_sparse_return_product_sum_le_of_ball_rank G hc h3 h R hh hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) b α hb hbα hα2 q r hr

theorem longMarkedCollisions_le_of_ball_rank (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b < α) (hα2 : α ≤ 2)
    (q : ℕ) (hscale : (b / α) ^ (2 * h) ≤ 4 * ((b / 2) ^ h) ^ 2)
    (hgap : 1 / (1 - b / α) ≤ 4 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2))
    (hcancel : (Fintype.card V : ℝ) * (α / 2) ^ (q / 2) ≤ 1) :
    let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
    let a : ℝ := (b / 2) ^ h
    longMarkedCollisions G h q ≤
      (16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 + 64 * c * q * a ^ 2) * highSpectralTotal G α q +
        (9 * c / 4) * (q : ℝ) ^ 2 * a * 2 ^ q := by
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let a : ℝ := (b / 2) ^ h
  let S := Icc (2 * h + 2) (q / 2)
  let Sq := highSpectralTotal G α q
  let A := 4 * ((c ^ 2 + 2 / 3) * (b / α) ^ (2 * h)) * Sq
  let T := (9 / 2 : ℝ) * c * a * 2 ^ q
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hr2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hM : c ^ 2 + 2 / 3 ≤ 2 * c ^ 2 := by nlinarith
  have hbp : 0 < b := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hb)
  have hαp := hbp.trans hbα
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hSq : 0 ≤ Sq := highSpectralTotal_nonneg G h3 α q
  have hratio0 : 0 ≤ b / α := by positivity
  have hratio1 : b / α < 1 := (div_lt_one hαp).mpr hbα
  have hcard : (S.card : ℝ) ≤ (q : ℝ) / 2 := by
    have he : 2 * S.card ≤ q := by dsimp [S]; rw [Nat.card_Icc]; omega
    have heR : (2 : ℝ) * (S.card : ℝ) ≤ q := by exact_mod_cast he
    linarith
  have hE : (∑ r ∈ S, sparseReturnError c b h r / α ^ r) ≤ 32 * c * a ^ 2 := by
    calc
      _ ≤ 2 * (b / α) ^ (2 * h) / (1 - b / α) := sparseReturnError_geometric_le c b α hbp.le hbα h q
      _ = 2 * ((b / α) ^ (2 * h) * (1 / (1 - b / α))) := by ring
      _ ≤ 2 * ((4 * a ^ 2) * (4 * c)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hscale hgap (one_div_nonneg.mpr (by linarith)) (by positivity)) (by norm_num)
      _ = _ := by ring
  have hpoint (r : ℕ) (hr : r ∈ S) :
      (∑ u : V, ((simpleRootedCycles G r u).card : ℝ) * (nonbacktrackingWalks G (q - r) u u).card) ≤
        A + 2 * (sparseReturnError c b h r / α ^ r) * Sq + T := by
    have hrq := (mem_Icc.mp hr).2
    have htail := cubic_tail_power_le (Fintype.card V : ℝ) (by positivity) α hαp hα2 q r hrq hcancel
    have htl : (Fintype.card V : ℝ) * (2 * sparseReturnCap c b h r * α ^ (q - r)) ≤ T := by
      calc
        _ = ((9 / 2 : ℝ) * c * a) * ((Fintype.card V : ℝ) * 2 ^ r * α ^ (q - r)) := by dsimp [sparseReturnCap, a]; ring
        _ ≤ ((9 / 2 : ℝ) * c * a) * 2 ^ q := mul_le_mul_of_nonneg_left htail (by positivity)
        _ = _ := rfl
    calc
      _ ≤ ∑ u : V, ((nonbacktrackingWalks G r u u).card : ℝ) * (nonbacktrackingWalks G (q - r) u u).card := by
        apply sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast simpleRootedCycles_card_le_nonbacktrackingWalks G r u
      _ ≤ (4 * ((c ^ 2 + 2 / 3) * (b / α) ^ (2 * h)) +
          2 * (sparseReturnError c b h r / α ^ r)) * Sq +
          (Fintype.card V : ℝ) * (2 * sparseReturnCap c b h r * α ^ (q - r)) :=
        cubic_sparse_return_product_sum_le_of_ball_rank G hc h3 h R hh hR horder hball b α hb hbα.le hα2 q r hr
      _ ≤ (4 * ((c ^ 2 + 2 / 3) * (b / α) ^ (2 * h)) +
          2 * (sparseReturnError c b h r / α ^ r)) * Sq + T := add_le_add_left htl _
      _ = _ := by dsimp [A]; ring
  have hcoeff : 4 * ((c ^ 2 + 2 / 3) * (b / α) ^ (2 * h)) ≤ 32 * c ^ 2 * a ^ 2 := by
    calc
      _ ≤ 4 * ((2 * c ^ 2) * (4 * a ^ 2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hM hscale (pow_nonneg hratio0 _) (by positivity)) (by norm_num)
      _ = _ := by ring
  have hfirst : (q : ℝ) * S.card * A ≤ 16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 * Sq := by
    calc
      _ = (q : ℝ) * S.card * (4 * ((c ^ 2 + 2 / 3) * (b / α) ^ (2 * h))) * Sq := by dsimp [A]; ring
      _ ≤ (q : ℝ) * ((q : ℝ) / 2) * (32 * c ^ 2 * a ^ 2) * Sq :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hcard (by positivity)) hcoeff (by positivity) (by positivity)) hSq
      _ = _ := by ring
  have hsecond : 2 * (q : ℝ) * (∑ r ∈ S, sparseReturnError c b h r / α ^ r) * Sq ≤ 64 * c * q * a ^ 2 * Sq := by
    calc
      _ ≤ 2 * (q : ℝ) * (32 * c * a ^ 2) * Sq := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE (by positivity)) hSq
      _ = _ := by ring
  have hthird : (q : ℝ) * S.card * T ≤ (9 * c / 4) * (q : ℝ) ^ 2 * a * 2 ^ q := by
    calc
      _ ≤ (q : ℝ) * ((q : ℝ) / 2) * T := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard (by positivity)) (by dsimp [T]; positivity)
      _ = _ := by dsimp [T]; ring
  change longMarkedCollisions G h q ≤
    (16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 + 64 * c * q * a ^ 2) * Sq + (9 * c / 4) * (q : ℝ) ^ 2 * a * 2 ^ q
  calc
    _ ≤ (q : ℝ) * ∑ r ∈ S, (A + 2 * (sparseReturnError c b h r / α ^ r) * Sq + T) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hpoint) (by positivity)
    _ = (q : ℝ) * S.card * A + 2 * q * (∑ r ∈ S, sparseReturnError c b h r / α ^ r) * Sq + (q : ℝ) * S.card * T := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
      ring
    _ ≤ (16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 * Sq) + (64 * c * q * a ^ 2 * Sq) + (9 * c / 4) * (q : ℝ) ^ 2 * a * 2 ^ q :=
      add_le_add (add_le_add hfirst hsecond) hthird
    _ = _ := by ring

theorem longMarkedCollisions_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b < α) (hα2 : α ≤ 2)
    (q : ℕ) (hscale : (b / α) ^ (2 * h) ≤ 4 * ((b / 2) ^ h) ^ 2)
    (hgap : 1 / (1 - b / α) ≤ 4 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2))
    (hcancel : (Fintype.card V : ℝ) * (α / 2) ^ (q / 2) ≤ 1) :
    let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
    let a : ℝ := (b / 2) ^ h
    longMarkedCollisions G h q ≤
      (16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 + 64 * c * q * a ^ 2) * highSpectralTotal G α q +
        (9 * c / 4) * (q : ℝ) ^ 2 * a * 2 ^ q :=
  longMarkedCollisions_le_of_ball_rank G hc h3 h R hh hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno) b α hb hbα hα2 q hscale hgap hcancel

end ErdosGyarfas
