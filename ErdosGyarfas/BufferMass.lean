import ErdosGyarfas.BufferEigenSums
import ErdosGyarfas.ShellEnergy
import ErdosGyarfas.Spectral

/-! Squared mass in disjoint tree layers and the core-to-buffer eigenvector estimate. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem bufferShellSum_sq_le [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v)) (φ : V → ℝ)
    (z : K.verts) (j : ℕ) (hj : j + 1 ≤ h) :
    bufferShellSum G K h φ (j + 1) z ^ 2 ≤
      (2 : ℝ) ^ j * bufferShellSum G K h (fun v => φ v ^ 2) (j + 1) z := by
  have hc := coreBufferForest_shell_card_le G h3 K hKc h hrank hmin z j hj
  have hcr : ((levelShell (coreBufferForest G K h) (fun v => coreDistance G K v.val)
      ⟨z.val, (le_coreNeighborhood G K h).1 z.property⟩ (j + 1)).card : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hc
  have hs : 0 ≤ bufferShellSum G K h (fun v => φ v ^ 2) (j + 1) z :=
    sum_nonneg fun _ _ => sq_nonneg _
  exact (shellSum_sq_le (coreBufferForest G K h) _ _ (j + 1) (fun v => φ v.val)).trans
    (mul_le_mul_of_nonneg_right hcr hs)

/-- Positive layer masses and the core mass are counted at most once inside the buffer. -/
theorem bufferShellMass_sum_le (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe) (φ : V → ℝ) :
    (∑ z : K.verts, φ z.val ^ 2) +
      (∑ j ∈ range h, ∑ z : K.verts, bufferShellSum G K h (fun v => φ v ^ 2) (j + 1) z) ≤
        ∑ v : (coreNeighborhood G K h).verts, φ v.val ^ 2 := by
  classical
  let H := coreBufferForest G K h
  let level (v : (coreNeighborhood G K h).verts) := coreDistance G K v.val
  let root (z : K.verts) : (coreNeighborhood G K h).verts := ⟨z.val, (le_coreNeighborhood G K h).1 z.property⟩
  let F (z : K.verts) := (range (h + 1)).biUnion (levelShell H level (root z))
  have hdj (z : K.verts) : (range (h + 1) : Set ℕ).PairwiseDisjoint (levelShell H level (root z)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro v hvi hvj
    have hi := ((mem_levelShell _ _ _ _ _).mp hvi).2
    have hj := ((mem_levelShell _ _ _ _ _).mp hvj).2
    exact hij (hi.symm.trans hj)
  have hdz : (univ : Finset K.verts).toSet.PairwiseDisjoint F := by
    intro z _ w _ hzw
    apply disjoint_left.mpr
    intro v hzv hwv
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hzv
    obtain ⟨j, _, hvj⟩ := mem_biUnion.mp hwv
    have hz := ((mem_levelShell _ _ _ _ _).mp hvi).1
    have hw := ((mem_levelShell _ _ _ _ _).mp hvj).1
    exact hzw (coreBufferForest_core_roots_eq G K hKc h hrank z w v hz hw)
  have hsum : (∑ z : K.verts, ∑ j ∈ range (h + 1),
      bufferShellSum G K h (fun v => φ v ^ 2) j z) ≤
      ∑ v : (coreNeighborhood G K h).verts, φ v.val ^ 2 := by
    have he : (∑ z : K.verts, ∑ j ∈ range (h + 1), bufferShellSum G K h (fun v => φ v ^ 2) j z) =
        ∑ v ∈ (univ : Finset K.verts).biUnion F, φ v.val ^ 2 := by
      rw [sum_biUnion hdz]
      apply sum_congr rfl
      intro z _
      rw [show F z = (range (h + 1)).biUnion (levelShell H level (root z)) from rfl, sum_biUnion (hdj z)]
      rfl
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => sq_nonneg (φ v.val))
  have he : (∑ z : K.verts, ∑ j ∈ range (h + 1), bufferShellSum G K h (fun v => φ v ^ 2) j z) =
      (∑ z : K.verts, φ z.val ^ 2) +
        (∑ j ∈ range h, ∑ z : K.verts, bufferShellSum G K h (fun v => φ v ^ 2) (j + 1) z) := by
    simp_rw [sum_range_succ', bufferShellSum_zero G K h hKc hrank]
    rw [sum_add_distrib, sum_comm]
    ring
  rw [he] at hsum
  exact hsum

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
theorem bufferShellSum_matrix_formula [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (φ : V → ℝ) (a β ε : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ)
    (ha : a = ε * (β + 2 / β)) (hε : ε = 1 ∨ ε = -1) (hβ : 0 < β)
    (z : K.verts) (n : ℕ) (hn : n + 1 ≤ h) :
    ε ^ (n + 1) * bufferShellSum G K h φ (n + 1) z =
      treeTransfer (β + 2 / β) (n + 1) *
        (treeShellMatrix K.coe (β + 2 / β)
          (treeTransfer (β + 2 / β) n / treeTransfer (β + 2 / β) (n + 1)) ε *ᵥ fun v => φ v.val) z := by
  classical
  have hcard : Nat.card (K.neighborSet z.val) ≤ 3 := by
    have hh := Set.ncard_le_ncard (K.neighborSet_subset z.val)
    have hd := h3 z.val
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hd
    exact hh.trans hd.le
  have hd : (((3 - Nat.card (K.neighborSet z.val) : ℕ)) : ℝ) = 3 - (K.coe.degree z : ℝ) := by
    rw [Nat.cast_sub hcard, subgraph_coe_degree_eq_neighbor_card G K z]
    norm_num
  rw [bufferShellSum_signed_formula G h3 K hKc h hrank φ a (β + 2 / β) ε heigen ha hε z n hn,
    treeShellMatrix_mulVec_apply, hd]
  have hp := ne_of_gt (treeTransfer_pos β hβ n)
  exact treeTransfer_factor _ _ _ _ _ _ _ hp

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
/-- Each layer carries the squared core norm with the original coercivity constant. -/
theorem bufferShellSum_sq_lower [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v))
    (hz : ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (R : ℕ) (hR : 3 ≤ R) (hKR : cycleRank K.coe ≤ R)
    (φ : V → ℝ) (a β ε : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ)
    (ha : a = ε * (β + 2 / β)) (hε : ε = 1 ∨ ε = -1) (hβ : 0 < β)
    (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (n : ℕ) (hn : n + 1 ≤ h) :
    β ^ (2 * n) * (∑ z : K.verts, φ z.val ^ 2) ≤
      (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 * ∑ z : K.verts, bufferShellSum G K h φ (n + 1) z ^ 2 := by
  classical
  let L := β + 2 / β
  let A := treeShellMatrix K.coe L (treeTransfer L n / treeTransfer L (n + 1)) ε
  let x (z : K.verts) := φ z.val
  have hd (z : K.verts) : K.coe.degree z = 2 ∨ K.coe.degree z = 3 := by
    rw [subgraph_coe_degree_eq_neighbor_card G K z]
    exact subgraph_degrees_two_or_three G h3 K hmin z.val z.property
  have hz' : ∃ z : K.verts, K.coe.degree z = 2 := by
    obtain ⟨z, hzK, hdeg⟩ := hz
    exact ⟨⟨z, hzK⟩, (subgraph_coe_degree_eq_neighbor_card G K ⟨z, hzK⟩).trans hdeg⟩
  have he := treeShellMatrix_sq_lower K.coe hKc hd hz' R hR hKR β L
    (treeTransfer L n / treeTransfer L (n + 1)) ε hcut rfl (treeTransfer_ratio_le β hβ n) hε x
  have hsign : (ε ^ (n + 1)) ^ 2 = 1 := by
    rcases hε with rfl | rfl
    · simp
    · rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
  have hs (z : K.verts) : bufferShellSum G K h φ (n + 1) z ^ 2 =
      treeTransfer L (n + 1) ^ 2 * (A *ᵥ x) z ^ 2 := by
    have hh := congrArg (fun t : ℝ => t ^ 2)
      (bufferShellSum_matrix_formula G h3 K hKc h hrank φ a β ε heigen ha hε hβ z n hn)
    simpa only [mul_pow, hsign, one_mul] using hh
  have hp := pow_le_pow_left₀ (pow_nonneg hβ.le n) (treeTransfer_root_lower β hβ n) 2
  have hX : 0 ≤ ∑ z : K.verts, x z ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ = (β ^ n) ^ 2 * ∑ z : K.verts, x z ^ 2 := by rw [Nat.mul_comm 2 n, pow_mul]
    _ ≤ treeTransfer L (n + 1) ^ 2 * ∑ z : K.verts, x z ^ 2 := mul_le_mul_of_nonneg_right hp hX
    _ ≤ treeTransfer L (n + 1) ^ 2 * ((16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 * ∑ z, (A *ᵥ x) z ^ 2) :=
      mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by simp_rw [hs]; rw [← mul_sum]; ring

/-- The complete finite-layer estimate, including the final geometric factor. -/
theorem core_buffer_eigen_mass_of_root [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v))
    (hz : ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (R : ℕ) (hR : 3 ≤ R) (hKR : cycleRank K.coe ≤ R)
    (φ : V → ℝ) (a β ε : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ)
    (ha : a = ε * (β + 2 / β)) (hε : ε = 1 ∨ ε = -1) (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) :
    (∑ z : K.verts, φ z.val ^ 2) ≤ (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 * (2 / β ^ 2) ^ h *
      ∑ v : (coreNeighborhood G K h).verts, φ v.val ^ 2 := by
  classical
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let X := ∑ z : K.verts, φ z.val ^ 2
  let M := ∑ v : (coreNeighborhood G K h).verts, φ v.val ^ 2
  let B (j : ℕ) := ∑ z : K.verts, bufferShellSum G K h (fun v => φ v ^ 2) (j + 1) z
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hc : 1 ≤ c ^ 2 := by nlinarith
  have hcp : 0 < c ^ 2 := by linarith
  have hX : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hlayer (j : ℕ) (hj : j ∈ range h) : (β ^ 2 / 2) ^ j * (X / c ^ 2) ≤ B j := by
    have hjh : j + 1 ≤ h := by have hh := mem_range.mp hj; omega
    have hlo := bufferShellSum_sq_lower G h3 K hKc h hrank hmin hz R hR hKR
      φ a β ε heigen ha hε hβ hcut j hjh
    change β ^ (2 * j) * X ≤ c ^ 2 * ∑ z : K.verts, bufferShellSum G K h φ (j + 1) z ^ 2 at hlo
    have hhi : (∑ z : K.verts, bufferShellSum G K h φ (j + 1) z ^ 2) ≤ (2 : ℝ) ^ j * B j := by
      calc
        _ ≤ ∑ z : K.verts, (2 : ℝ) ^ j * bufferShellSum G K h (fun v => φ v ^ 2) (j + 1) z :=
          sum_le_sum fun z _ => bufferShellSum_sq_le G h3 K hKc h hrank hmin φ z j hjh
        _ = _ := by rw [← mul_sum]
    have hl := hlo.trans (mul_le_mul_of_nonneg_left hhi (sq_nonneg c))
    have hfac : 0 < c ^ 2 * (2 : ℝ) ^ j := by positivity
    have hb : β ^ (2 * j) * X / (c ^ 2 * (2 : ℝ) ^ j) ≤ B j := by
      apply (div_le_iff₀ hfac).mpr
      convert hl using 1
      ring
    have heq : (β ^ 2 / 2) ^ j * (X / c ^ 2) = β ^ (2 * j) * X / (c ^ 2 * (2 : ℝ) ^ j) := by
      rw [div_pow, ← pow_mul]
      have hc0 : c ≠ 0 := by linarith only [hc64]
      field_simp [hc0]
      ring_nf
      simp
    rw [heq]
    exact hb
  have hsum := sum_le_sum hlayer
  rw [← sum_mul] at hsum
  have hbudget := bufferShellMass_sum_le G K hKc h hrank φ
  change X + ∑ j ∈ range h, B j ≤ M at hbudget
  have hlayers : X + (∑ j ∈ range h, (β ^ 2 / 2) ^ j) * (X / c ^ 2) ≤ M := by
    linarith only [hsum, hbudget]
  exact tree_mass_from_layers c β X M hc hβ hβ2 hX h hlayers

/-- The original eigenvector mass bound for a proper core and its induced tree buffer. -/
theorem core_buffer_eigen_mass [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v))
    (hz : ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (R : ℕ) (hR : 3 ≤ R) (hKR : cycleRank K.coe ≤ R)
    (φ : V → ℝ) (a : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ)
    (ha : 2 * Real.sqrt 2 < |a|)
    (hcut : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ spectralRoot a) :
    (∑ z : K.verts, φ z.val ^ 2) ≤
      (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 * (2 / spectralRoot a ^ 2) ^ h *
        ∑ v : (coreNeighborhood G K h).verts, φ v.val ^ 2 := by
  classical
  by_cases hφ : φ = 0
  · subst φ
    simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), sum_const_zero, mul_zero, le_refl]
  have hmax := cubic_eigenfunction_abs_le G h3 a φ heigen hφ
  obtain ⟨hroot, hroot2, hform⟩ := spectralRoot_spec a ha hmax
  have hpos : 0 < spectralRoot a := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).trans hroot
  rcases le_total 0 a with ha0 | ha0
  · apply core_buffer_eigen_mass_of_root G h3 K hKc h hrank hmin hz R hR hKR φ a (spectralRoot a) 1
      heigen _ (Or.inl rfl) hpos hroot2 hcut
    rw [one_mul, ← hform, abs_of_nonneg ha0]
  · apply core_buffer_eigen_mass_of_root G h3 K hKc h hrank hmin hz R hR hKR φ a (spectralRoot a) (-1)
      heigen _ (Or.inr rfl) hpos hroot2 hcut
    rw [← hform, abs_of_nonpos ha0]
    ring

end ErdosGyarfas
