import ErdosGyarfas.BufferRank
import ErdosGyarfas.SparseCutoffs

/-! The standalone spectral cycle criterion under the source's ball and forest-buffer hypotheses. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Singly rooted forest buffers imply the rank equalities used by the analytic cycle sums. -/
theorem short_cycle_sums_of_forest_buffers (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (F : Finset G.Subgraph)
    (hcover : CoreCycleCover G h R F)
    (hproper : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hdisjoint : (F : Set G.Subgraph).Pairwise (fun K J =>
      Disjoint (coreNeighborhood G K h).verts (coreNeighborhood G J h).verts))
    (hforest : ∀ K ∈ F, (coreBufferForest G K h).IsAcyclic ∧
      ∀ c : (coreBufferForest G K h).ConnectedComponent, ∃! v, v ∈ c.supp ∧ v.val ∈ K.verts) :
    ShortCycleEstimates G h R := by
  apply short_cycle_sums_of_cover G h3 h R hh hR F hcover hproper hdisjoint
  intro K hK
  exact coreBuffer_rank_eq_of_forest G K (hcover.1 K hK).1 h (hforest K hK).1 (hforest K hK).2

/-- The original criterion permits arbitrary admissible radius and even length parameters. -/
theorem spectral_cycle_criterion (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (R : ℕ) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (h q : ℕ) (hhscale : 64 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (h : ℝ))
    (hq : 2 * (h : ℝ) * log₂ (Fintype.card V) ≤ (q : ℝ)) (heven : Even q)
    (hball : ∀ v : V, cycleRank (ballGraph G v h) ≤ R)
    (F : Finset G.Subgraph) (hcover : CoreCycleCover G h R F)
    (hproper : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hdisjoint : (F : Set G.Subgraph).Pairwise (fun K J =>
      Disjoint (coreNeighborhood G K h).verts (coreNeighborhood G J h).verts))
    (hforest : ∀ K ∈ F, (coreBufferForest G K h).IsAcyclic ∧
      ∀ c : (coreBufferForest G K h).ConnectedComponent, ∃! v, v ∈ c.supp ∧ v.val ∈ K.verts) :
    let n := Fintype.card V
    let b : ℝ := 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2)
    let η := sparseTraceError n q
    let E := sparseCollisionError n R h q b
    0 ≤ η ∧ η < 1 / 8 ∧
      (1 - η) * (2 : ℝ) ^ q ≤ Matrix.trace (nonbacktrackingMatrix G ^ q) ∧
      0 < Matrix.trace (nonbacktrackingMatrix G ^ q) ∧
      ((nonsimpleClosed G q).card : ℝ) / Matrix.trace (nonbacktrackingMatrix G ^ q) ≤ E / (1 - η) ∧
      (E < 1 - η →
        0 < ((1 - η - E) * (2 : ℝ) ^ q) / (2 * q) ∧
        ((1 - η - E) * (2 : ℝ) ^ q) / (2 * q) ≤ (cycleCount G q : ℝ)) := by
  letI : Nonempty V := hc.nonempty
  let n := Fintype.card V
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  change 64 * c ≤ (h : ℝ) at hhscale
  let b : ℝ := 2 - 1 / c
  let α := adaptiveCutoff n q
  let η := sparseTraceError n q
  let E := sparseCollisionError n R h q b
  have hn : 4 ≤ n := cubic_order_ge_four G h3
  have ht := (log₂_nat_bounds hn).1
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hh4 : 4 ≤ h := by
    have hhR : (4 : ℝ) ≤ h := by nlinarith only [hhscale, hc64]
    exact_mod_cast hhR
  have hh : 0 < h := by omega
  have hq4h : 4 * h ≤ q := by
    have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * (h : ℝ) by positivity)
    have heR : (4 : ℝ) * h ≤ q := by nlinarith only [he, hq]
    exact_mod_cast heR
  have hqpos : 0 < q := by omega
  obtain ⟨hdpos, hdh, hdc⟩ := sparse_delta_bounds c hc64 ht hhscale hq
  obtain ⟨hbα, hgap⟩ := adaptiveCutoff_sparse_gap_bound c hc64 hdpos hdc
  have hα2 : α < 2 := (adaptiveCutoff_core_gap c hc64 hdpos hdc).2
  obtain ⟨hscale, hshort⟩ := adaptiveCutoff_sparse_power_bounds b hdh
  have hcancel : (Fintype.card V : ℝ) * (α / 2) ^ (q / 2) = 1 :=
    adaptive_exact_cancellation (by omega : 0 < n) hqpos heven
  have hη : η < 1 / 8 := sparseTraceError_lt_eighth hn ht hh4 hq heven
  have hsums := short_cycle_sums_of_forest_buffers G h3 h R hh hR F hcover hproper hdisjoint hforest
  obtain ⟨htrace, hTpos, hratio, hcount⟩ := cubic_sparse_cycle_count_certificate_of_estimates
    G hc h3 h R hh hR horder hball hsums b α le_rfl hbα hα2 q heven hq4h
    hscale hgap hcancel hshort (by linarith only [hη])
  refine ⟨by dsimp [η, sparseTraceError]; positivity, hη, htrace, hTpos, hratio, ?_⟩
  intro hE
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  refine ⟨?_, hcount hE⟩
  exact div_pos (mul_pos (by linarith only [hE]) (by positivity)) (by positivity)

end ErdosGyarfas
