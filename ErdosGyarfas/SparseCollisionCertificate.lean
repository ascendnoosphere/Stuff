import ErdosGyarfas.LongCycleCollisions
import ErdosGyarfas.CyclicTrace
import ErdosGyarfas.CycleCounting

/-! The short and long marked-cycle bounds combine into a finite sparse-rank cycle certificate. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix
open scoped Classical

noncomputable def sparseTraceError (n q : ℕ) : ℝ := 2 * n * (2 : ℝ)⁻¹ ^ (q / 2)

noncomputable def sparseCollisionError (n R h q : ℕ) (b : ℝ) : ℝ :=
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let a : ℝ := (b / 2) ^ h
  16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 + 64 * c * q * a ^ 2 +
    (9 * c / 4) * (q : ℝ) ^ 2 * a + 12 * c ^ 3 * q * (2 : ℝ)⁻¹ ^ h +
    3 * c * ((2 * R - 1 : ℕ) : ℝ) * ((q : ℝ) / n) * (2 : ℝ)⁻¹ ^ h

theorem sparseTraceError_mul_pow (n q : ℕ) (heven : Even q) :
    sparseTraceError n q * (2 : ℝ) ^ q = 2 * n * (2 : ℝ) ^ (q / 2) := by
  have hq : q = q / 2 + q / 2 := by obtain ⟨k, hk⟩ := heven; omega
  have hc : (2 : ℝ)⁻¹ ^ (q / 2) * 2 ^ (q / 2) = 1 := by rw [← mul_pow]; norm_num
  change (2 * n * (2 : ℝ)⁻¹ ^ (q / 2)) * 2 ^ q = _
  conv_lhs => arg 2; rw [hq, pow_add]
  calc
    _ = (2 * n) * ((2 : ℝ)⁻¹ ^ (q / 2) * 2 ^ (q / 2)) * 2 ^ (q / 2) := by ring
    _ = _ := by rw [hc, mul_one]

theorem normalized_collision_bounds (D T P η E : ℝ) (hP : 0 < P) (hE : 0 ≤ E)
    (herror : E < 1 - η) (htrace : (1 - η) * P ≤ T) (hscaled : (1 - η) * D ≤ E * T) :
    0 < T ∧ D / T ≤ E / (1 - η) ∧ (1 - η - E) * P ≤ T - D := by
  have hη : 0 < 1 - η := by linarith
  have hT : 0 < T := (mul_pos hη hP).trans_le htrace
  have hratio : D / T ≤ E / (1 - η) := (div_le_div_iff₀ hT hη).mpr (by
    simpa only [mul_comm] using hscaled)
  have hD : D ≤ E / (1 - η) * T := (div_le_iff₀ hT).mp hratio
  have hdiff : (1 - E / (1 - η)) * T ≤ T - D := by nlinarith only [hD]
  have hfactor : 0 ≤ 1 - E / (1 - η) := by
    have he := (div_lt_one hη).mpr herror
    linarith
  refine ⟨hT, hratio, ?_⟩
  calc
    _ = (1 - E / (1 - η)) * ((1 - η) * P) := by field_simp; ring
    _ ≤ (1 - E / (1 - η)) * T := mul_le_mul_of_nonneg_left htrace hfactor
    _ ≤ _ := hdiff

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem nonsimpleClosed_le_short_add_long (h q : ℕ) (hh : 0 < h) :
    ((nonsimpleClosed G q).card : ℝ) ≤ shortMarkedCollisions G h q + longMarkedCollisions G h q := by
  have he : Icc 3 (q / 2) = Icc 3 (min (2 * h + 1) (q / 2)) ∪ Icc (2 * h + 2) (q / 2) := by
    ext r
    simp only [mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc 3 (min (2 * h + 1) (q / 2))) (Icc (2 * h + 2) (q / 2)) := by
    apply disjoint_left.mpr
    intro r hr hs
    have hh1 := (mem_Icc.mp hr).2.trans (min_le_left _ _)
    have hh2 := (mem_Icc.mp hs).1
    omega
  have hb : ((nonsimpleClosed G q).card : ℝ) ≤ (q : ℝ) *
      ∑ r ∈ Icc 3 (q / 2), ∑ v : V, ((simpleRootedCycles G r v).card : ℝ) *
        (nonbacktrackingWalks G (q - r) v v).card := by
    exact_mod_cast card_nonsimpleClosed_le_simpleCycles G q
  rw [he, sum_union hd, mul_add] at hb
  exact hb

theorem nonsimple_sparse_spectral_bound_of_estimates (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (hsums : ShortCycleEstimates G h R)
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b < α) (hα2 : α ≤ 2)
    (q : ℕ) (hq : 4 * h ≤ q)
    (hscale : (b / α) ^ (2 * h) ≤ 4 * ((b / 2) ^ h) ^ 2)
    (hgap : 1 / (1 - b / α) ≤ 4 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2))
    (hcancel : (Fintype.card V : ℝ) * (α / 2) ^ (q / 2) ≤ 1)
    (hshort : (2 / α ^ 2) ^ h ≤ 4 * (2 : ℝ)⁻¹ ^ h) :
    let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
    let a : ℝ := (b / 2) ^ h
    ((nonsimpleClosed G q).card : ℝ) ≤
      (16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 + 64 * c * q * a ^ 2 + 12 * c ^ 3 * q * (2 : ℝ)⁻¹ ^ h) *
          highSpectralTotal G α q +
      (9 * c / 4) * (q : ℝ) ^ 2 * a * 2 ^ q +
      3 * c * ((2 * R - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * q * (2 : ℝ)⁻¹ ^ h * α ^ q := by
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let a : ℝ := (b / 2) ^ h
  let Sq := highSpectralTotal G α q
  have hSq : 0 ≤ Sq := highSpectralTotal_nonneg G h3 α q
  have hs := shortMarkedCollisions_le_of_sums G h3 h R hR hsums q (by omega) α (hb.trans hbα.le) hα2
  have hl := longMarkedCollisions_le_of_ball_rank G hc h3 h R hh hR horder hball b α hb hbα hα2 q hscale hgap hcancel
  have hsb : shortMarkedCollisions G h q ≤ 12 * c ^ 3 * q * (2 : ℝ)⁻¹ ^ h * Sq +
      3 * c * ((2 * R - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * q * (2 : ℝ)⁻¹ ^ h * α ^ q := by
    apply hs.trans
    apply add_le_add_right
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshort
      (by dsimp [c]; positivity : 0 ≤ 3 * c ^ 3 * q)) hSq
    convert hm using 1; ring
  have he := (nonsimpleClosed_le_short_add_long G h q hh).trans (add_le_add hsb hl)
  convert he using 1; dsimp only [c, a, Sq]; ring

theorem nonsimple_sparse_spectral_bound (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b < α) (hα2 : α ≤ 2)
    (q : ℕ) (hq : 4 * h ≤ q)
    (hscale : (b / α) ^ (2 * h) ≤ 4 * ((b / 2) ^ h) ^ 2)
    (hgap : 1 / (1 - b / α) ≤ 4 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2))
    (hcancel : (Fintype.card V : ℝ) * (α / 2) ^ (q / 2) ≤ 1)
    (hshort : (2 / α ^ 2) ^ h ≤ 4 * (2 : ℝ)⁻¹ ^ h) :
    let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
    let a : ℝ := (b / 2) ^ h
    ((nonsimpleClosed G q).card : ℝ) ≤
      (16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 + 64 * c * q * a ^ 2 + 12 * c ^ 3 * q * (2 : ℝ)⁻¹ ^ h) *
          highSpectralTotal G α q +
      (9 * c / 4) * (q : ℝ) ^ 2 * a * 2 ^ q +
      3 * c * ((2 * R - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * q * (2 : ℝ)⁻¹ ^ h * α ^ q :=
  nonsimple_sparse_spectral_bound_of_estimates G hc h3 h R hh hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno)
    (short_cycle_sums_of_no_witness G hc h3 h R hh hR horder hno)
    b α hb hbα hα2 q hq hscale hgap hcancel hshort

theorem cubic_sparse_cycle_count_certificate_of_estimates (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (hsums : ShortCycleEstimates G h R)
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b < α) (hα2 : α < 2)
    (q : ℕ) (heven : Even q) (hq : 4 * h ≤ q)
    (hscale : (b / α) ^ (2 * h) ≤ 4 * ((b / 2) ^ h) ^ 2)
    (hgap : 1 / (1 - b / α) ≤ 4 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2))
    (hcancel : (Fintype.card V : ℝ) * (α / 2) ^ (q / 2) = 1)
    (hshort : (2 / α ^ 2) ^ h ≤ 4 * (2 : ℝ)⁻¹ ^ h)
    (hη : sparseTraceError (Fintype.card V) q < 1) :
    (1 - sparseTraceError (Fintype.card V) q) * (2 : ℝ) ^ q ≤ Matrix.trace (nonbacktrackingMatrix G ^ q) ∧
      0 < Matrix.trace (nonbacktrackingMatrix G ^ q) ∧
      ((nonsimpleClosed G q).card : ℝ) / Matrix.trace (nonbacktrackingMatrix G ^ q) ≤
        sparseCollisionError (Fintype.card V) R h q b / (1 - sparseTraceError (Fintype.card V) q) ∧
      (sparseCollisionError (Fintype.card V) R h q b < 1 - sparseTraceError (Fintype.card V) q →
      ((1 - sparseTraceError (Fintype.card V) q - sparseCollisionError (Fintype.card V) R h q b) * (2 : ℝ) ^ q) /
        (2 * q) ≤ (cycleCount G q : ℝ)) := by
  letI : Nonempty V := hc.nonempty
  let n := Fintype.card V
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let a : ℝ := (b / 2) ^ h
  let A := 16 * c ^ 2 * (q : ℝ) ^ 2 * a ^ 2 + 64 * c * q * a ^ 2 + 12 * c ^ 3 * q * (2 : ℝ)⁻¹ ^ h
  let B := (9 * c / 4) * (q : ℝ) ^ 2 * a
  let C := 3 * c * ((2 * R - 1 : ℕ) : ℝ) * (n : ℝ) * q * (2 : ℝ)⁻¹ ^ h
  let η := sparseTraceError n q
  let E := sparseCollisionError n R h q b
  let S := highSpectralTotal G α q
  let P := (2 : ℝ) ^ q
  let T := Matrix.trace (nonbacktrackingMatrix G ^ q)
  let D : ℝ := (nonsimpleClosed G q).card
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hbp : 0 < b := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hb)
  have hαp := hbp.trans hbα
  have hq2 : 2 * (q / 2) = q := by obtain ⟨k, hk⟩ := heven; omega
  have hD : D ≤ A * S + B * P + C * α ^ q :=
    nonsimple_sparse_spectral_bound_of_estimates G hc h3 h R hh hR horder hball hsums b α hb hbα hα2.le q hq hscale hgap hcancel.le hshort
  have htrace : S - η * P ≤ T := by
    have he := cubic_trace_high_lower G h3 α (q / 2) (by omega)
    rw [hq2] at he
    change highSpectralTotal G α q - sparseTraceError n q * (2 : ℝ) ^ q ≤ Matrix.trace (nonbacktrackingMatrix G ^ q)
    rw [sparseTraceError_mul_pow n q heven]
    exact he
  have hPS : P ≤ S := highSpectralTotal_ge_two_pow G h3 α hα2 q
  have hη0 : 0 ≤ η := by dsimp [η, sparseTraceError]; positivity
  have hE0 : 0 ≤ E := by dsimp [E, sparseCollisionError]; positivity
  have hηpos : 0 < 1 - η := by change η < 1 at hη; linarith
  have hTP : (1 - η) * P ≤ T := by nlinarith only [hPS, htrace]
  have hTS : (1 - η) * S ≤ T := by
    have he := mul_le_mul_of_nonneg_left hPS hη0
    nlinarith only [he, htrace]
  have hTpos : 0 < T := lt_of_lt_of_le (mul_pos hηpos (by dsimp [P]; positivity)) hTP
  have hcancelq : (n : ℝ) * (α / 2) ^ q = 1 / n := by
    have he := congrArg (fun x : ℝ => x ^ 2) hcancel
    dsimp only at he
    rw [mul_pow, ← pow_mul, show q / 2 * 2 = q by omega, one_pow] at he
    apply (eq_div_iff hn.ne').mpr
    calc
      _ = (n : ℝ) ^ 2 * (α / 2) ^ q := by ring
      _ = 1 := he
  have hEeq : A + B + C * (α / 2) ^ q = E := by
    calc
      _ = A + B + (3 * c * ((2 * R - 1 : ℕ) : ℝ) * q * (2 : ℝ)⁻¹ ^ h) * ((n : ℝ) * (α / 2) ^ q) := by dsimp [C]; ring
      _ = E := by rw [hcancelq]; dsimp [A, B, E, sparseCollisionError, c, a]; ring
  have hpow : α ^ q = P * (α / 2) ^ q := by
    dsimp [P]
    rw [div_pow]
    field_simp
  have hscaled : (1 - η) * D ≤ E * T := by
    calc
      _ ≤ (1 - η) * (A * S + B * P + C * α ^ q) := mul_le_mul_of_nonneg_left hD hηpos.le
      _ = A * ((1 - η) * S) + B * ((1 - η) * P) + (C * (α / 2) ^ q) * ((1 - η) * P) := by rw [hpow]; ring
      _ ≤ A * T + B * T + (C * (α / 2) ^ q) * T := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hTS (by dsimp [A, c, a]; positivity))
          (mul_le_mul_of_nonneg_left hTP (by dsimp [B, c, a]; positivity)))
        (mul_le_mul_of_nonneg_left hTP (by dsimp [C, c]; positivity))
      _ = E * T := by rw [← add_mul, ← add_mul, hEeq]
  have hratio : D / T ≤ E / (1 - η) := (div_le_div_iff₀ hTpos hηpos).mpr (by
    simpa only [mul_comm] using hscaled)
  refine ⟨hTP, hTpos, hratio, ?_⟩
  intro herror
  obtain ⟨_, _, hdiff⟩ := normalized_collision_bounds D T P η E (by dsimp [P]; positivity) hE0 herror hTP hscaled
  exact cycleCount_lower_of_trace_difference G q (by omega) _ hdiff

theorem cubic_sparse_cycle_count_certificate (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b < α) (hα2 : α < 2)
    (q : ℕ) (heven : Even q) (hq : 4 * h ≤ q)
    (hscale : (b / α) ^ (2 * h) ≤ 4 * ((b / 2) ^ h) ^ 2)
    (hgap : 1 / (1 - b / α) ≤ 4 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2))
    (hcancel : (Fintype.card V : ℝ) * (α / 2) ^ (q / 2) = 1)
    (hshort : (2 / α ^ 2) ^ h ≤ 4 * (2 : ℝ)⁻¹ ^ h)
    (herror : sparseCollisionError (Fintype.card V) R h q b < 1 - sparseTraceError (Fintype.card V) q) :
    (1 - sparseTraceError (Fintype.card V) q) * (2 : ℝ) ^ q ≤ Matrix.trace (nonbacktrackingMatrix G ^ q) ∧
      0 < Matrix.trace (nonbacktrackingMatrix G ^ q) ∧
      ((nonsimpleClosed G q).card : ℝ) / Matrix.trace (nonbacktrackingMatrix G ^ q) ≤
        sparseCollisionError (Fintype.card V) R h q b / (1 - sparseTraceError (Fintype.card V) q) ∧
      ((1 - sparseTraceError (Fintype.card V) q - sparseCollisionError (Fintype.card V) R h q b) * (2 : ℝ) ^ q) /
        (2 * q) ≤ (cycleCount G q : ℝ) := by
  have hbp : 0 < b := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hb)
  have hE0 : 0 ≤ sparseCollisionError (Fintype.card V) R h q b := by
    unfold sparseCollisionError
    positivity
  have hη : sparseTraceError (Fintype.card V) q < 1 := by linarith
  obtain ⟨htrace, hpos, hratio, hcount⟩ := cubic_sparse_cycle_count_certificate_of_estimates
    G hc h3 h R hh hR horder (fun v => ball_rank_le_of_no_sparse_witness G hc v h R (by omega) hno)
    (short_cycle_sums_of_no_witness G hc h3 h R hh hR horder hno)
    b α hb hbα hα2 q heven hq hscale hgap hcancel hshort hη
  exact ⟨htrace, hpos, hratio, hcount herror⟩

theorem cubic_sparse_cycle_certificate (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (b α : ℝ) (hb : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ b) (hbα : b < α) (hα2 : α < 2)
    (q : ℕ) (heven : Even q) (hq : 4 * h ≤ q)
    (hscale : (b / α) ^ (2 * h) ≤ 4 * ((b / 2) ^ h) ^ 2)
    (hgap : 1 / (1 - b / α) ≤ 4 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2))
    (hcancel : (Fintype.card V : ℝ) * (α / 2) ^ (q / 2) = 1)
    (hshort : (2 / α ^ 2) ^ h ≤ 4 * (2 : ℝ)⁻¹ ^ h)
    (herror : sparseCollisionError (Fintype.card V) R h q b < 1 - sparseTraceError (Fintype.card V) q) :
    HasCycleLength G q := by
  have hcount := (cubic_sparse_cycle_count_certificate G hc h3 h R hh hR horder hno b α hb hbα hα2 q heven hq
    hscale hgap hcancel hshort herror).2.2.2
  have hqp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpos : 0 < ((1 - sparseTraceError (Fintype.card V) q - sparseCollisionError (Fintype.card V) R h q b) * (2 : ℝ) ^ q) /
      (2 * q) := div_pos (mul_pos (by linarith only [herror]) (by positivity)) (by positivity)
  apply (cycleCount_pos_iff_hasCycleLength G q).mp
  exact_mod_cast hpos.trans_le hcount

end ErdosGyarfas
