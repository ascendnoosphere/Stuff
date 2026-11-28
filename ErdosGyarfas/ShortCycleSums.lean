import ErdosGyarfas.CycleTransport
import ErdosGyarfas.BufferMass

/-! Short-cycle sums obtained from disjoint proper cores and their native buffers. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Only the analytic core and cycle coverage conditions, without construction size bounds. -/
def CoreCycleCover (h R : ℕ) (F : Finset G.Subgraph) : Prop :=
  (∀ K ∈ F, K.coe.Connected ∧ cycleRank K.coe ≤ R ∧
    ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v)) ∧
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ 2 * h + 1 →
    ∃ K ∈ F, p.toSubgraph ≤ K

omit [Fintype V] in
theorem coreCycleCover_of_family {h R : ℕ} {F : Finset G.Subgraph}
    (hF : CoreFamilyInvariant G h R F) : CoreCycleCover G h R F := by
  refine ⟨?_, hF.2.2⟩
  intro K hK
  obtain ⟨hc, _, hr, _, hmin⟩ := hF.2.1 K hK
  exact ⟨hc, hr, hmin⟩

theorem sum_disjoint_subgraph_masses_le {ι : Type*} (I : Finset ι) (K : ι → G.Subgraph)
    (hdisj : (I : Set ι).Pairwise (fun i j => Disjoint (K i).verts (K j).verts)) (φ : V → ℝ) :
    (∑ i ∈ I, ∑ v : (K i).verts, φ v.val ^ 2) ≤ ∑ v : V, φ v ^ 2 := by
  classical
  let A (i : ι) := (univ : Finset V).filter (fun v => v ∈ (K i).verts)
  have hsum (i : ι) : (∑ v : (K i).verts, φ v.val ^ 2) = ∑ v ∈ A i, φ v ^ 2 := by
    simpa only [A, sum_filter] using subgraph_vertex_sum G (K i) (fun v => φ v ^ 2)
  have hA : (I : Set ι).PairwiseDisjoint A := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro v hvi hvj
    exact Set.disjoint_left.mp (hdisj hi hj hij) (mem_filter.mp hvi).2 (mem_filter.mp hvj).2
  simp_rw [hsum]
  rw [← sum_biUnion hA]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => sq_nonneg (φ v))

theorem cycle_mass_le_sum_cover (F : Finset G.Subgraph) (L : ℕ)
    (hcover : ∀ C ∈ shortCycleSubgraphs G L, ∃ K ∈ F, C ≤ K) (β : ℝ) (hβ : 0 ≤ β) (φ : V → ℝ) :
    (∑ C ∈ shortCycleSubgraphs G L, β⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, φ v.val ^ 2) ≤
      ∑ K ∈ F, ∑ C ∈ (shortCycleSubgraphs G L).filter (fun C => C ≤ K),
        β⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, φ v.val ^ 2 := by
  classical
  let w (C : G.Subgraph) := β⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, φ v.val ^ 2
  have hw (C : G.Subgraph) : 0 ≤ w C :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hβ) _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hp (C : G.Subgraph) (hC : C ∈ shortCycleSubgraphs G L) :
      w C ≤ ∑ K ∈ F, if C ≤ K then w C else 0 := by
    obtain ⟨K, hK, hCK⟩ := hcover C hC
    have hh := single_le_sum (s := F) (f := fun K => if C ≤ K then w C else 0)
      (fun J _ => by
        change 0 ≤ if C ≤ J then w C else 0
        split_ifs
        · exact hw C
        · exact le_rfl) hK
    simpa only [if_pos hCK] using hh
  calc
    _ ≤ ∑ C ∈ shortCycleSubgraphs G L, ∑ K ∈ F, if C ≤ K then w C else 0 := sum_le_sum hp
    _ = ∑ K ∈ F, ∑ C ∈ shortCycleSubgraphs G L, if C ≤ K then w C else 0 := sum_comm
    _ = _ := by simp only [sum_filter, w]

theorem short_cycle_mass_le_core_mass_of_cover [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (F : Finset G.Subgraph) (hF : CoreCycleCover G h R F)
    (hz : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (β : ℝ) (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2) (φ : V → ℝ) :
    (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), β⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, φ v.val ^ 2) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ∑ K ∈ F, ∑ v : K.verts, φ v.val ^ 2 := by
  have hβ0 : 0 ≤ β := (lt_trans (by norm_num : (0 : ℝ) < 1) ((core_cutoff_gt_one R hR).trans_le hcut)).le
  have hcover (C : G.Subgraph) (hC : C ∈ shortCycleSubgraphs G (2 * h + 1)) : ∃ K ∈ F, C ≤ K := by
    obtain ⟨v, p, hp, hlen, rfl⟩ := (mem_shortCycleSubgraphs G (2 * h + 1) C).mp hC
    exact hF.2 v p hp hlen
  calc
    _ ≤ ∑ K ∈ F, ∑ C ∈ (shortCycleSubgraphs G (2 * h + 1)).filter (fun C => C ≤ K),
        β⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, φ v.val ^ 2 :=
      cycle_mass_le_sum_cover G F (2 * h + 1) hcover β hβ0 φ
    _ ≤ ∑ K ∈ F, (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ∑ v : K.verts, φ v.val ^ 2 := by
      apply sum_le_sum
      intro K hK
      obtain ⟨hKc, hKR, hmin⟩ := hF.1 K hK
      exact subgraph_core_cycle_mass_le G h3 K hKc hmin (hz K hK) R hR hKR β hcut hβ2 (2 * h + 1) φ
    _ = _ := by rw [mul_sum]

theorem short_cycle_mass_le_core_mass [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (F : Finset G.Subgraph) (hF : CoreFamilyInvariant G h R F)
    (hz : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (β : ℝ) (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2) (φ : V → ℝ) :
    (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), β⁻¹ ^ Nat.card C.edgeSet * ∑ v : C.verts, φ v.val ^ 2) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ∑ K ∈ F, ∑ v : K.verts, φ v.val ^ 2 :=
  short_cycle_mass_le_core_mass_of_cover G h3 h R hR F (coreCycleCover_of_family G hF) hz β hcut hβ2 φ

/-- The original short-cycle eigenvector sum follows from checked core and buffer estimates. -/
theorem short_cycle_eigen_mass_le_of_cover [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (F : Finset G.Subgraph) (hF : CoreCycleCover G h R F)
    (hz : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hN : (F : Set G.Subgraph).Pairwise (fun K J =>
      Disjoint (coreNeighborhood G K h).verts (coreNeighborhood G J h).verts))
    (hrank : ∀ K ∈ F, cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (φ : V → ℝ) (a : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ) (ha : 2 * Real.sqrt 2 < |a|)
    (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ spectralRoot a) :
    (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (spectralRoot a)⁻¹ ^ Nat.card C.edgeSet *
      ∑ v : C.verts, φ v.val ^ 2) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 *
        (2 / spectralRoot a ^ 2) ^ h * ∑ v : V, φ v ^ 2 := by
  classical
  by_cases hφ : φ = 0
  · subst φ
    simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), sum_const_zero, mul_zero, le_refl]
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let β := spectralRoot a
  have hβ2 : β ≤ 2 := (spectralRoot_spec a ha (cubic_eigenfunction_abs_le G h3 a φ heigen hφ)).2.1
  have hmass (K : G.Subgraph) (hK : K ∈ F) : (∑ v : K.verts, φ v.val ^ 2) ≤
      c ^ 2 * (2 / β ^ 2) ^ h * ∑ v : (coreNeighborhood G K h).verts, φ v.val ^ 2 := by
    obtain ⟨hKc, hKR, hmin⟩ := hF.1 K hK
    exact core_buffer_eigen_mass G h3 K hKc h (hrank K hK) hmin (hz K hK) R hR hKR φ a heigen ha hcut
  have hmassSum : (∑ K ∈ F, ∑ v : K.verts, φ v.val ^ 2) ≤
      c ^ 2 * (2 / β ^ 2) ^ h * ∑ v : V, φ v ^ 2 := by
    calc
      _ ≤ ∑ K ∈ F, c ^ 2 * (2 / β ^ 2) ^ h * ∑ v : (coreNeighborhood G K h).verts, φ v.val ^ 2 :=
        sum_le_sum hmass
      _ = c ^ 2 * (2 / β ^ 2) ^ h * ∑ K ∈ F, ∑ v : (coreNeighborhood G K h).verts, φ v.val ^ 2 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_disjoint_subgraph_masses_le G F (fun K => coreNeighborhood G K h) hN φ) (by positivity)
  calc
    _ ≤ (3 / 4 : ℝ) * c * ∑ K ∈ F, ∑ v : K.verts, φ v.val ^ 2 :=
      short_cycle_mass_le_core_mass_of_cover G h3 h R hR F hF hz β hcut hβ2 φ
    _ ≤ (3 / 4 : ℝ) * c * (c ^ 2 * (2 / β ^ 2) ^ h * ∑ v : V, φ v ^ 2) :=
      mul_le_mul_of_nonneg_left hmassSum (by dsimp [c]; positivity)
    _ = _ := by ring

theorem short_cycle_eigen_mass_le [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hR : 3 ≤ R) (F : Finset G.Subgraph) (hF : CoreFamilyInvariant G h R F)
    (hz : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hN : (F : Set G.Subgraph).Pairwise (fun K J =>
      Disjoint (coreNeighborhood G K h).verts (coreNeighborhood G J h).verts))
    (hrank : ∀ K ∈ F, cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (φ : V → ℝ) (a : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ) (ha : 2 * Real.sqrt 2 < |a|)
    (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ spectralRoot a) :
    (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (spectralRoot a)⁻¹ ^ Nat.card C.edgeSet *
      ∑ v : C.verts, φ v.val ^ 2) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 *
        (2 / spectralRoot a ^ 2) ^ h * ∑ v : V, φ v ^ 2 :=
  short_cycle_eigen_mass_le_of_cover G h3 h R hR F (coreCycleCover_of_family G hF) hz hN hrank φ a heigen ha hcut

theorem core_family_order_sum_le_of_cover [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (F : Finset G.Subgraph) (hF : CoreCycleCover G h R F)
    (hz : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hN : (F : Set G.Subgraph).Pairwise (fun K J =>
      Disjoint (coreNeighborhood G K h).verts (coreNeighborhood G J h).verts))
    (hrank : ∀ K ∈ F, cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe) :
    (∑ K ∈ F, (Nat.card K.verts : ℝ)) ≤ ((2 * R - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (2 : ℝ)⁻¹ ^ h := by
  classical
  have hlocal (K : G.Subgraph) (hK : K ∈ F) : (Nat.card K.verts : ℝ) ≤
      (((2 * R - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ h) * (Nat.card (coreNeighborhood G K h).verts : ℝ) := by
    obtain ⟨hKc, hKR, hmin⟩ := hF.1 K hK
    have hKO := subgraph_core_order_le G h3 K hKc hmin (hz K hK) R hKR
    have hNO := coreBufferForest_order_lower G h3 K hKc h hh (hrank K hK)
    have hp : Nat.card K.verts * 2 ^ h ≤ (2 * R - 1) * Nat.card (coreNeighborhood G K h).verts := by
      calc
        _ ≤ ((2 * R - 1) * Nat.card {v : V // v ∈ K.verts ∧ Nat.card (K.neighborSet v) = 2}) * 2 ^ h :=
          Nat.mul_le_mul_right _ hKO
        _ = (2 * R - 1) * (Nat.card {v : V // v ∈ K.verts ∧ Nat.card (K.neighborSet v) = 2} * 2 ^ h) := Nat.mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ hNO
    have hpR : (Nat.card K.verts : ℝ) * (2 : ℝ) ^ h ≤
        ((2 * R - 1 : ℕ) : ℝ) * (Nat.card (coreNeighborhood G K h).verts : ℝ) := by exact_mod_cast hp
    have hcancel : (2 : ℝ) ^ h * (2 : ℝ)⁻¹ ^ h = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = ((Nat.card K.verts : ℝ) * (2 : ℝ) ^ h) * (2 : ℝ)⁻¹ ^ h := by rw [mul_assoc, hcancel, mul_one]
      _ ≤ (((2 * R - 1 : ℕ) : ℝ) * (Nat.card (coreNeighborhood G K h).verts : ℝ)) * (2 : ℝ)⁻¹ ^ h :=
        mul_le_mul_of_nonneg_right hpR (by positivity)
      _ = _ := by ring
  have hNsum : (∑ K ∈ F, (Nat.card (coreNeighborhood G K h).verts : ℝ)) ≤ (Fintype.card V : ℝ) := by
    simpa only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card] using
      sum_disjoint_subgraph_masses_le G F (fun K => coreNeighborhood G K h) hN (fun _ => 1)
  calc
    _ ≤ ∑ K ∈ F, (((2 * R - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ h) * (Nat.card (coreNeighborhood G K h).verts : ℝ) := sum_le_sum hlocal
    _ = (((2 * R - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ h) * ∑ K ∈ F, (Nat.card (coreNeighborhood G K h).verts : ℝ) := by rw [mul_sum]
    _ ≤ (((2 * R - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ h) * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_left hNsum (by positivity)
    _ = _ := by ring

theorem core_family_order_sum_le [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (F : Finset G.Subgraph) (hF : CoreFamilyInvariant G h R F)
    (hz : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hN : (F : Set G.Subgraph).Pairwise (fun K J =>
      Disjoint (coreNeighborhood G K h).verts (coreNeighborhood G J h).verts))
    (hrank : ∀ K ∈ F, cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe) :
    (∑ K ∈ F, (Nat.card K.verts : ℝ)) ≤ ((2 * R - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (2 : ℝ)⁻¹ ^ h :=
  core_family_order_sum_le_of_cover G h3 h R hh F (coreCycleCover_of_family G hF) hz hN hrank

/-- The length-weighted short-cycle sum has the original factor `(2R-1)n2^(-h)`. -/
theorem short_cycle_length_sum_le_of_cover [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (F : Finset G.Subgraph) (hF : CoreCycleCover G h R F)
    (hz : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hN : (F : Set G.Subgraph).Pairwise (fun K J =>
      Disjoint (coreNeighborhood G K h).verts (coreNeighborhood G J h).verts))
    (hrank : ∀ K ∈ F, cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (β : ℝ) (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2) :
    (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (Nat.card C.edgeSet : ℝ) * β⁻¹ ^ Nat.card C.edgeSet) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ((2 * R - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (2 : ℝ)⁻¹ ^ h := by
  classical
  have he := short_cycle_mass_le_core_mass_of_cover G h3 h R hR F hF hz β hcut hβ2 (fun _ => 1)
  have hmass (C : G.Subgraph) (hC : C ∈ shortCycleSubgraphs G (2 * h + 1)) :
      β⁻¹ ^ Nat.card C.edgeSet * (∑ _v : C.verts, (1 : ℝ) ^ 2) = (Nat.card C.edgeSet : ℝ) * β⁻¹ ^ Nat.card C.edgeSet := by
    have hc := shortCycleSubgraph_edge_card_eq_verts G (2 * h + 1) C ((mem_shortCycleSubgraphs G (2 * h + 1) C).mp hC)
    simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [hc, Nat.card_eq_fintype_card, mul_comm]
  rw [sum_congr rfl hmass] at he
  simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at he
  have horders := core_family_order_sum_le_of_cover G h3 h R hh F hF hz hN hrank
  have hnat : (∑ K ∈ F, (Fintype.card K.verts : ℝ)) = ∑ K ∈ F, (Nat.card K.verts : ℝ) := by
    simp only [Nat.card_eq_fintype_card]
  rw [hnat] at he
  exact he.trans (by
    have hh' := mul_le_mul_of_nonneg_left horders
      (by positivity : 0 ≤ (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2))
    convert hh' using 1
    ring)

theorem short_cycle_length_sum_le [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (F : Finset G.Subgraph) (hF : CoreFamilyInvariant G h R F)
    (hz : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hN : (F : Set G.Subgraph).Pairwise (fun K J =>
      Disjoint (coreNeighborhood G K h).verts (coreNeighborhood G J h).verts))
    (hrank : ∀ K ∈ F, cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (β : ℝ) (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2) :
    (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (Nat.card C.edgeSet : ℝ) * β⁻¹ ^ Nat.card C.edgeSet) ≤
      (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ((2 * R - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (2 : ℝ)⁻¹ ^ h :=
  short_cycle_length_sum_le_of_cover G h3 h R hh hR F (coreCycleCover_of_family G hF) hz hN hrank β hcut hβ2

/-- The two short-cycle estimates used by the spectral cycle criterion. -/
def ShortCycleEstimates [DecidableRel G.Adj] (h R : ℕ) : Prop :=
    (∀ (φ : V → ℝ) (a : ℝ), G.adjMatrix ℝ *ᵥ φ = a • φ → 2 * Real.sqrt 2 < |a| →
      2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ spectralRoot a →
      (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (spectralRoot a)⁻¹ ^ Nat.card C.edgeSet *
        ∑ v : C.verts, φ v.val ^ 2) ≤ (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 3 *
          (2 / spectralRoot a ^ 2) ^ h * ∑ v : V, φ v ^ 2) ∧
    (∀ β : ℝ, 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β → β ≤ 2 →
      (∑ C ∈ shortCycleSubgraphs G (2 * h + 1), (Nat.card C.edgeSet : ℝ) * β⁻¹ ^ Nat.card C.edgeSet) ≤
        (3 / 4 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2) * ((2 * R - 1 : ℕ) : ℝ) *
          (Fintype.card V : ℝ) * (2 : ℝ)⁻¹ ^ h)

/-- Proper cores with disjoint rank-preserving buffers give both analytic cycle estimates. -/
theorem short_cycle_sums_of_cover [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (F : Finset G.Subgraph)
    (hF : CoreCycleCover G h R F)
    (hz : ∀ K ∈ F, ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hN : (F : Set G.Subgraph).Pairwise (fun K J =>
      Disjoint (coreNeighborhood G K h).verts (coreNeighborhood G J h).verts))
    (hrank : ∀ K ∈ F, cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe) :
    ShortCycleEstimates G h R :=
  ⟨fun φ a he ha hcut => short_cycle_eigen_mass_le_of_cover G h3 h R hR F hF hz hN hrank φ a he ha hcut,
    fun β hcut hβ2 => short_cycle_length_sum_le_of_cover G h3 h R hh hR F hF hz hN hrank β hcut hβ2⟩

/-- The no-witness assumption constructs the required cores and proves both short-cycle sums. -/
theorem short_cycle_sums_of_no_witness [DecidableRel G.Adj] (hc : G.Connected) (h3 : G.IsRegularOfDegree 3)
    (h R : ℕ) (hh : 0 < h) (hR : 3 ≤ R) (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ (4 * R - 1) * (2 * h + 1)) :
    ShortCycleEstimates G h R := by
  obtain ⟨F, hF, hproper, hN, hrank⟩ := exists_rank_preserving_core_buffers G hc h3 h R (by omega) horder hno
  have hz (K : G.Subgraph) (hK : K ∈ F) : ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2 := (hproper K hK).2
  exact short_cycle_sums_of_cover G h3 h R hh hR F (coreCycleCover_of_family G hF) hz hN hrank

end ErdosGyarfas
