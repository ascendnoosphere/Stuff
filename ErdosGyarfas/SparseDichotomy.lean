import ErdosGyarfas.SparseErrorBounds

/-! The prescribed sparse parameters give the rank dichotomy and its logarithmic witness. -/

namespace ErdosGyarfas

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sparse_cycle_count_of_no_witness (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ sparseBudget (Fintype.card V) R) :
    let n := Fintype.card V
    let h := sparseRadius n R
    let q := sparseLength n R
    let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
    let b := 2 - 1 / c
    HasCycleLength G q ∧
      ((1 - sparseTraceError n q - sparseCollisionError n R h q b) * (2 : ℝ) ^ q) / (2 * q) ≤
        (cycleCount G q : ℝ) := by
  letI : Nonempty V := hc.nonempty
  let n := Fintype.card V
  let h := sparseRadius n R
  let q := sparseLength n R
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let b := 2 - 1 / c
  let α := adaptiveCutoff n q
  have hn : 4 ≤ n := cubic_order_ge_four G h3
  have ht := (log₂_nat_bounds hn).1
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hh : 0 < h := sparseRadius_pos ht hR
  have hhscale : 64 * c ≤ (h : ℝ) := sparseRadius_ge_core_scale hn hR
  have hh4 : 4 ≤ h := by
    have he : (4 : ℝ) ≤ h := by nlinarith only [hhscale, hc64]
    exact_mod_cast he
  obtain ⟨hqlower, _, heven, hq4h⟩ := sparseLength_parameter_bounds hn hR
  have hqpos : 0 < q := by change 4 * h ≤ q at hq4h; omega
  obtain ⟨hdpos, hdh, hdc⟩ := sparse_delta_bounds c hc64 ht hhscale hqlower
  obtain ⟨hbα, hgap⟩ := adaptiveCutoff_sparse_gap_bound c hc64 hdpos hdc
  have hα2 : α < 2 := (adaptiveCutoff_core_gap c hc64 hdpos hdc).2
  obtain ⟨hscale, hshort⟩ := adaptiveCutoff_sparse_power_bounds b hdh
  have hcancel : (Fintype.card V : ℝ) * (α / 2) ^ (q / 2) = 1 :=
    adaptive_exact_cancellation (by omega : 0 < n) hqpos heven
  have hη : sparseTraceError n q < 1 / 8 := sparseTraceError_lt_eighth hn ht hh4 hqlower heven
  have hE : sparseCollisionError n R h q b < 1 / 1024 := sparseCollisionError_lt_one_div_1024 hn hR
  have herr : sparseCollisionError n R h q b < 1 - sparseTraceError n q := by linarith
  have hcount := (cubic_sparse_cycle_count_certificate G hc h3 h R hh hR horder hno b α le_rfl hbα hα2 q heven hq4h
    hscale hgap hcancel hshort herr).2.2.2
  have hqp : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hpos : 0 < ((1 - sparseTraceError n q - sparseCollisionError n R h q b) * (2 : ℝ) ^ q) / (2 * q) :=
    div_pos (mul_pos (by linarith only [herr]) (by positivity)) (by positivity)
  exact ⟨(cycleCount_pos_iff_hasCycleLength G q).mp (by exact_mod_cast hpos.trans_le hcount), hcount⟩

theorem sparse_cycle_of_no_witness (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ sparseBudget (Fintype.card V) R) :
    HasCycleLength G (sparseLength (Fintype.card V) R) :=
  (sparse_cycle_count_of_no_witness G hc h3 R hR horder hno).1

theorem sparseRankDichotomy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SparseRankDichotomy G := by
  intro R hR horder hc h3
  by_cases hw : ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧ Nat.card J.edgeSet ≤ sparseBudget n R
  · exact Or.inr hw
  · apply Or.inl
    have he := sparse_cycle_of_no_witness G hc h3 R hR (by simpa only [Fintype.card_fin] using horder)
      (by simpa only [Fintype.card_fin] using hw)
    simpa only [Fintype.card_fin] using he

theorem logarithmicRankWitness {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    LogarithmicRankWitness G :=
  logarithmicRankWitness_of_sparseRankDichotomy G (sparseRankDichotomy G)

end ErdosGyarfas
