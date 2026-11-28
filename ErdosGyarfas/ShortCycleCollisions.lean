import ErdosGyarfas.CycleOrientations
import ErdosGyarfas.SparseSpectral
import ErdosGyarfas.ShortCycleSums

/-! The short marked-cycle collision estimate follows from the checked cycle mass sums. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix
open scoped Classical

theorem pow_sub_eq_mul_inv_pow (x : ℝ) (hx : x ≠ 0) (q r : ℕ) (hr : r ≤ q) :
    x ^ (q - r) = x ^ q * x⁻¹ ^ r := by
  have hc : x ^ r * x⁻¹ ^ r = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
  conv_rhs => rw [show q = (q - r) + r by omega, pow_add]
  rw [mul_assoc, hc, mul_one]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def shortMarkedCollisions (h q : ℕ) : ℝ :=
  q * ∑ r ∈ Icc 3 (min (2 * h + 1) (q / 2)), ∑ v : V,
    ((simpleRootedCycles G r v).card : ℝ) * (nonbacktrackingWalks G (q - r) v v).card

theorem shortMarkedCollisions_le_cycle_returns (h q : ℕ) : shortMarkedCollisions G h q ≤
    2 * (q : ℝ) * ∑ C ∈ shortCycleSubgraphs G (2 * h + 1),
      ∑ v : C.verts, ((nonbacktrackingWalks G (q - Nat.card C.edgeSet) v.val v.val).card : ℝ) := by
  have hsub : Icc 3 (min (2 * h + 1) (q / 2)) ⊆ range (2 * h + 1 + 1) := by
    intro r hr
    have hh := (mem_Icc.mp hr).2.trans (min_le_left _ _)
    exact mem_range.mpr (by omega)
  calc
    _ ≤ (q : ℝ) * ∑ r ∈ range (2 * h + 1 + 1), ∑ v : V,
        ((simpleRootedCycles G r v).card : ℝ) * (nonbacktrackingWalks G (q - r) v v).card :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
        (fun r _ _ => sum_nonneg fun v _ => by positivity)) (by positivity)
    _ = _ := by
      rw [simpleRootedCycles_weighted_sum]
      ring

theorem short_cycle_complement_spectral_le (h3 : G.IsRegularOfDegree 3)
    (R : ℕ) (hR : 3 ≤ R) (L q : ℕ) (hLq : L < q) (α : ℝ)
    (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ α) (hα2 : α ≤ 2) :
    (∑ C ∈ shortCycleSubgraphs G L, ∑ v : C.verts,
      ((nonbacktrackingWalks G (q - Nat.card C.edgeSet) v.val v.val).card : ℝ)) ≤
      2 * (∑ i ∈ spectralHigh G α, spectralRoot (adjacencyEigenvalues G i) ^ q *
        ∑ C ∈ shortCycleSubgraphs G L, (spectralRoot (adjacencyEigenvalues G i))⁻¹ ^ Nat.card C.edgeSet *
          ∑ v : C.verts, spectralWeight G v.val i) +
      2 * α ^ q * ∑ C ∈ shortCycleSubgraphs G L, (Nat.card C.edgeSet : ℝ) * α⁻¹ ^ Nat.card C.edgeSet := by
  have hαp : 0 < α := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hcut)
  have hlen (C : G.Subgraph) (hC : C ∈ shortCycleSubgraphs G L) : Nat.card C.edgeSet < q :=
    ((shortCycleSubgraph_length_bounds G L C ((mem_shortCycleSubgraphs G L C).mp hC)).2).trans_lt hLq
  have hhigh : (∑ C ∈ shortCycleSubgraphs G L, ∑ v : C.verts,
      highSpectralSum G α (q - Nat.card C.edgeSet) v.val) =
      ∑ i ∈ spectralHigh G α, spectralRoot (adjacencyEigenvalues G i) ^ q *
        ∑ C ∈ shortCycleSubgraphs G L, (spectralRoot (adjacencyEigenvalues G i))⁻¹ ^ Nat.card C.edgeSet *
          ∑ v : C.verts, spectralWeight G v.val i := by
    have hC (C : G.Subgraph) (hC : C ∈ shortCycleSubgraphs G L) :
        (∑ v : C.verts, highSpectralSum G α (q - Nat.card C.edgeSet) v.val) =
          ∑ i ∈ spectralHigh G α, spectralRoot (adjacencyEigenvalues G i) ^ q *
            ((spectralRoot (adjacencyEigenvalues G i))⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, spectralWeight G v.val i) := by
      unfold highSpectralSum
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      have hiα := ((mem_filter.mp hi).2).2
      have hip : 0 < spectralRoot (adjacencyEigenvalues G i) := hαp.trans hiα
      rw [pow_sub_eq_mul_inv_pow _ hip.ne' q _ (hlen C hC).le, ← sum_mul]
      ring
    rw [sum_congr rfl hC, sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
  have hlow : (∑ C ∈ shortCycleSubgraphs G L, ∑ _v : C.verts, α ^ (q - Nat.card C.edgeSet)) =
      α ^ q * ∑ C ∈ shortCycleSubgraphs G L, (Nat.card C.edgeSet : ℝ) * α⁻¹ ^ Nat.card C.edgeSet := by
    rw [mul_sum]
    apply sum_congr rfl
    intro C hC
    have hv : (Fintype.card C.verts : ℝ) = (Nat.card C.edgeSet : ℝ) := by
      rw [shortCycleSubgraph_edge_card_eq_verts G L C ((mem_shortCycleSubgraphs G L C).mp hC), Nat.card_eq_fintype_card]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [hv, pow_sub_eq_mul_inv_pow α hαp.ne' q _ (hlen C hC).le]
    ring
  have he := sum_le_sum (s := shortCycleSubgraphs G L) (fun C hC =>
    sum_le_sum (s := (univ : Finset C.verts)) (fun v _ =>
      cubic_sparse_return_spectral_le G h3 R hR α α hcut le_rfl hα2
        (q - Nat.card C.edgeSet) (Nat.sub_pos_of_lt (hlen C hC)) v.val))
  have hadd : (∑ C ∈ shortCycleSubgraphs G L, ∑ v : C.verts,
      (2 * highSpectralSum G α (q - Nat.card C.edgeSet) v.val + 2 * α ^ (q - Nat.card C.edgeSet))) =
      2 * (∑ C ∈ shortCycleSubgraphs G L, ∑ v : C.verts, highSpectralSum G α (q - Nat.card C.edgeSet) v.val) +
        2 * (∑ C ∈ shortCycleSubgraphs G L, ∑ _v : C.verts, α ^ (q - Nat.card C.edgeSet)) := by
    simp only [sum_add_distrib, ← mul_sum]
  rw [hadd, hhigh, hlow] at he
  simpa only [mul_assoc] using he

theorem short_cycle_high_spectral_mass_le_of_sums (h R : ℕ) (hR : 3 ≤ R)
    (hsums : ShortCycleEstimates G h R)
    (q : ℕ) (α : ℝ) (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ α) :
    (∑ i ∈ spectralHigh G α, spectralRoot (adjacencyEigenvalues G i) ^ q *
      ∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (spectralRoot (adjacencyEigenvalues G i))⁻¹ ^ Nat.card C.edgeSet *
        ∑ v : C.verts, spectralWeight G v.val i) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 * (2 / α ^ 2) ^ h * highSpectralTotal G α q := by
  obtain ⟨hmass, _⟩ := hsums
  have hαp : 0 < α := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hcut)
  have hpoint (i : V) (hi : i ∈ spectralHigh G α) :
      (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (spectralRoot (adjacencyEigenvalues G i))⁻¹ ^ Nat.card C.edgeSet *
        ∑ v : C.verts, spectralWeight G v.val i) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 * (2 / α ^ 2) ^ h := by
    obtain ⟨hlam, hiα⟩ := (mem_filter.mp hi).2
    have he := hmass (fun v => adjacencyEigenvectors G v i) (adjacencyEigenvalues G i)
      (adjacency_eigenvector G i) hlam (hcut.trans hiα.le)
    change (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (spectralRoot (adjacencyEigenvalues G i))⁻¹ ^ Nat.card C.edgeSet *
      ∑ v : C.verts, spectralWeight G v.val i) ≤
        (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 *
          (2 / spectralRoot (adjacencyEigenvalues G i) ^ 2) ^ h * ∑ v : V, spectralWeight G v i at he
    rw [sum_vertex_spectralWeight, mul_one] at he
    have hratio : (2 / spectralRoot (adjacencyEigenvalues G i) ^ 2) ^ h ≤ (2 / α ^ 2) ^ h := by
      apply pow_le_pow_left₀ (by positivity) _ h
      exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hαp)
        (pow_le_pow_left₀ hαp.le hiα.le 2)
    exact he.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
  calc
    _ ≤ ∑ i ∈ spectralHigh G α, spectralRoot (adjacencyEigenvalues G i) ^ q *
        ((3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 * (2 / α ^ 2) ^ h) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (pow_nonneg (spectralRoot_nonneg _) _)
    _ = _ := by rw [← sum_mul]; exact mul_comm _ _

theorem short_cycle_high_spectral_mass_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (q : ℕ) (α : ℝ) (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ α) :
    (∑ i ∈ spectralHigh G α, spectralRoot (adjacencyEigenvalues G i) ^ q *
      ∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (spectralRoot (adjacencyEigenvalues G i))⁻¹ ^ Nat.card C.edgeSet *
        ∑ v : C.verts, spectralWeight G v.val i) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 * (2 / α ^ 2) ^ h * highSpectralTotal G α q :=
  short_cycle_high_spectral_mass_le_of_sums G h R hR (short_cycle_sums_of_no_witness G hc h3 h R hh hR horder hno) q α hcut

theorem shortMarkedCollisions_le_of_sums (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R)
    (hsums : ShortCycleEstimates G h R)
    (q : ℕ) (hq : 2 * h + 1 < q) (α : ℝ)
    (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ α) (hα2 : α ≤ 2) :
    shortMarkedCollisions G h q ≤
      3 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 * q * (2 / α ^ 2) ^ h * highSpectralTotal G α q +
      3 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ((2 * R - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * q *
        (2 : ℝ)⁻¹ ^ h * α ^ q := by
  have hαp : 0 < α := (by norm_num : (0 : ℝ) < 1).trans ((core_cutoff_gt_one R hR).trans_le hcut)
  have hmass := short_cycle_high_spectral_mass_le_of_sums G h R hR hsums q α hcut
  have hlength := hsums.2 α hcut hα2
  calc
    _ ≤ 2 * (q : ℝ) * ∑ C ∈ shortCycleSubgraphs G (2 * h + 1), ∑ v : C.verts,
        ((nonbacktrackingWalks G (q - Nat.card C.edgeSet) v.val v.val).card : ℝ) :=
      shortMarkedCollisions_le_cycle_returns G h q
    _ ≤ 2 * (q : ℝ) * (2 * (∑ i ∈ spectralHigh G α, spectralRoot (adjacencyEigenvalues G i) ^ q *
          ∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (spectralRoot (adjacencyEigenvalues G i))⁻¹ ^ Nat.card C.edgeSet *
            ∑ v : C.verts, spectralWeight G v.val i) +
        2 * α ^ q * ∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (Nat.card C.edgeSet : ℝ) * α⁻¹ ^ Nat.card C.edgeSet) :=
      mul_le_mul_of_nonneg_left (short_cycle_complement_spectral_le G h3 R hR _ q hq α hcut hα2) (by positivity)
    _ ≤ 2 * (q : ℝ) * (2 * ((3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 *
          (2 / α ^ 2) ^ h * highSpectralTotal G α q) +
        2 * α ^ q * ((3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ((2 * R - 1 : ℕ) : ℝ) *
          (Fintype.card V : ℝ) * (2 : ℝ)⁻¹ ^ h)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmass (by norm_num))
        (mul_le_mul_of_nonneg_left hlength (by positivity))) (by positivity)
    _ = _ := by ring

theorem shortMarkedCollisions_le (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (q : ℕ) (hq : 2 * h + 1 < q) (α : ℝ)
    (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ α) (hα2 : α ≤ 2) :
    shortMarkedCollisions G h q ≤
      3 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 * q * (2 / α ^ 2) ^ h * highSpectralTotal G α q +
      3 * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ((2 * R - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * q *
        (2 : ℝ)⁻¹ ^ h * α ^ q :=
  shortMarkedCollisions_le_of_sums G h3 h R hR (short_cycle_sums_of_no_witness G hc h3 h R hh hR horder hno) q hq α hcut hα2

end ErdosGyarfas
