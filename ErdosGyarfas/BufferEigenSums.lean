import ErdosGyarfas.BufferLayers
import ErdosGyarfas.ShellSums
import ErdosGyarfas.TreeTransfer
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! Layer recurrences obtained from the ambient adjacency eigenfunction. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def bufferShellSum (K : G.Subgraph) (h : ℕ) (φ : V → ℝ) (j : ℕ) (z : K.verts) : ℝ :=
  shellSum (coreBufferForest G K h) (fun v => coreDistance G K v.val)
    ⟨z.val, (le_coreNeighborhood G K h).1 z.property⟩ j (fun v => φ v.val)

theorem subgraph_neighbor_sum (K : G.Subgraph) (v : K.verts) (φ : V → ℝ) :
    (K.coe.adjMatrix ℝ *ᵥ fun w => φ w.val) v = ∑ w : V, if K.Adj v.val w then φ w else 0 := by
  classical
  have hs : (∑ w ∈ (univ : Finset K.verts).filter (fun w => K.Adj v.val w.val), φ w.val) =
      ∑ w ∈ univ.filter (K.Adj v.val), φ w := by
    apply sum_bij (fun w _ => w.val)
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro w hw
      have hwK := (mem_filter.mp hw).2
      exact ⟨⟨w, K.edge_vert hwK.symm⟩, mem_filter.mpr ⟨mem_univ _, hwK⟩, rfl⟩
    · intro _ _
      rfl
  simpa only [sum_filter, Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul] using hs

theorem coreBufferForest_neighbor_sum (K : G.Subgraph) (h : ℕ)
    (v : (coreNeighborhood G K h).verts) (φ : V → ℝ) :
    (∑ w ∈ (coreBufferForest G K h).neighborFinset v, φ w.val) =
      ∑ w : V, if (coreNeighborhood G K h).Adj v.val w ∧ ¬ K.Adj v.val w then φ w else 0 := by
  classical
  have hs : (∑ w ∈ (coreBufferForest G K h).neighborFinset v, φ w.val) =
      ∑ w ∈ univ.filter (fun w => (coreNeighborhood G K h).Adj v.val w ∧ ¬ K.Adj v.val w), φ w := by
    apply sum_bij (fun w _ => w.val)
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [mem_neighborFinset] using hw⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro w hw
      have hwK := (mem_filter.mp hw).2
      exact ⟨⟨w, (coreNeighborhood G K h).edge_vert hwK.1.symm⟩,
        by simpa only [mem_neighborFinset] using hwK, rfl⟩
    · intro _ _
      rfl
  simpa only [sum_filter] using hs

theorem coreBufferForest_inner_eigen [DecidableRel G.Adj] (K : G.Subgraph) (h : ℕ)
    (φ : V → ℝ) (a : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ)
    (v : (coreNeighborhood G K h).verts) (hvK : v.val ∉ K.verts)
    (hinner : coreDistance G K v.val < h) :
    (∑ w ∈ (coreBufferForest G K h).neighborFinset v, φ w.val) = a * φ v.val := by
  classical
  have hN := coreNeighborhood_neighborSet_eq G K h v.property hinner
  have hadj (w : V) : (coreNeighborhood G K h).Adj v.val w ∧ ¬ K.Adj v.val w ↔ G.Adj v.val w := by
    refine ⟨fun hw => (coreNeighborhood G K h).adj_sub hw.1, fun hw => ⟨?_, ?_⟩⟩
    · exact (Set.ext_iff.mp hN w).mpr hw
    · exact fun hwK => hvK (K.edge_vert hwK)
  rw [coreBufferForest_neighbor_sum]
  simp_rw [hadj]
  have he := congrFun heigen v.val
  simpa only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
    Pi.smul_apply, smul_eq_mul] using he

theorem bufferShellSum_zero (K : G.Subgraph) (h : ℕ) (hKc : K.coe.Connected)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe) (φ : V → ℝ) (z : K.verts) :
    bufferShellSum G K h φ 0 z = φ z.val := by
  classical
  obtain ⟨par, hparent, hedge⟩ := exists_coreBufferParents G K hKc h hrank
  rw [bufferShellSum, shellSum, levelShell_zero _ _ par hparent hedge _
    (coreDistance_zero_of_mem G K z.property), sum_singleton]

theorem bufferShellSum_one [DecidableRel G.Adj] (K : G.Subgraph) (hKc : K.coe.Connected)
    (h : ℕ) (hh : 0 < h) (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (φ : V → ℝ) (a : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ) (z : K.verts) :
    bufferShellSum G K h φ 1 z = a * φ z.val - (K.coe.adjMatrix ℝ *ᵥ fun v => φ v.val) z := by
  classical
  obtain ⟨par, hparent, hedge⟩ := exists_coreBufferParents G K hKc h hrank
  have hN := coreNeighborhood_neighborSet_eq G K h ((le_coreNeighborhood G K h).1 z.property)
    (by simpa only [coreDistance_zero_of_mem G K z.property] using hh)
  rw [bufferShellSum, shellSum_one _ _ par hparent hedge _ (coreDistance_zero_of_mem G K z.property),
    coreBufferForest_neighbor_sum, subgraph_neighbor_sum]
  have he := congrFun heigen z.val
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
    Pi.smul_apply, smul_eq_mul] at he
  rw [← he, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  have hadj : (coreNeighborhood G K h).Adj z.val w ↔ G.Adj z.val w := Set.ext_iff.mp hN w
  simp only [hadj]
  by_cases hwK : K.Adj z.val w
  · simp [hwK, K.adj_sub hwK]
  · simp [hwK]

theorem coreBufferForest_shell_eigen [DecidableRel G.Adj] (K : G.Subgraph) (h : ℕ)
    (φ : V → ℝ) (a : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ)
    (root : (coreNeighborhood G K h).verts) (j : ℕ) (hj0 : 0 < j) (hjh : j < h) :
    ∀ v ∈ levelShell (coreBufferForest G K h) (fun v => coreDistance G K v.val) root j,
      (∑ w ∈ (coreBufferForest G K h).neighborFinset v, φ w.val) = a * φ v.val := by
  intro v hv
  have hlevel : coreDistance G K v.val = j := ((mem_levelShell _ _ _ _ _).mp hv).2
  apply coreBufferForest_inner_eigen G K h φ a heigen v _ (by omega)
  intro hvK
  have hz := coreDistance_zero_of_mem G K hvK
  omega

theorem bufferShellSum_two [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ) (hh : 2 ≤ h)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (φ : V → ℝ) (a : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ) (z : K.verts) :
    bufferShellSum G K h φ 2 z = a * bufferShellSum G K h φ 1 z -
      ((3 - Nat.card (K.neighborSet z.val) : ℕ) : ℝ) * φ z.val := by
  classical
  obtain ⟨par, hparent, hedge⟩ := exists_coreBufferParents G K hKc h hrank
  let root : (coreNeighborhood G K h).verts := ⟨z.val, (le_coreNeighborhood G K h).1 z.property⟩
  let level (v : (coreNeighborhood G K h).verts) := coreDistance G K v.val
  have hbranch (v : (coreNeighborhood G K h).verts)
      (hv : v ∈ levelShell (coreBufferForest G K h) level root 0) :
      (levelChildren (coreBufferForest G K h) level v).card = 3 - Nat.card (K.neighborSet z.val) := by
    rw [levelShell_zero _ _ par hparent hedge root (coreDistance_zero_of_mem G K z.property)] at hv
    have he : v = root := mem_singleton.mp hv
    subst v
    rw [levelChildren_card_zero _ _ par hedge root (coreDistance_zero_of_mem G K z.property)]
    exact coreBufferForest_root_degree_eq G h3 K h (by omega) z.val z.property
  have he := shellSum_eigen_recurrence (coreBufferForest G K h) level par hparent hedge root 0
    (fun v => φ v.val) a (3 - Nat.card (K.neighborSet z.val))
    (coreBufferForest_shell_eigen G K h φ a heigen root 1 (by omega) (by omega)) hbranch
  change bufferShellSum G K h φ 2 z = a * bufferShellSum G K h φ 1 z -
    ((3 - Nat.card (K.neighborSet z.val) : ℕ) : ℝ) * bufferShellSum G K h φ 0 z at he
  rw [bufferShellSum_zero G K h hKc hrank φ z] at he
  exact he

theorem bufferShellSum_recurrence [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (φ : V → ℝ) (a : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ)
    (z : K.verts) (j : ℕ) (hj0 : 1 ≤ j) (hjh : j + 2 ≤ h) :
    bufferShellSum G K h φ (j + 2) z =
      a * bufferShellSum G K h φ (j + 1) z - 2 * bufferShellSum G K h φ j z := by
  classical
  obtain ⟨par, hparent, hedge⟩ := exists_coreBufferParents G K hKc h hrank
  let root : (coreNeighborhood G K h).verts := ⟨z.val, (le_coreNeighborhood G K h).1 z.property⟩
  let level (v : (coreNeighborhood G K h).verts) := coreDistance G K v.val
  have hbranch (v : (coreNeighborhood G K h).verts)
      (hv : v ∈ levelShell (coreBufferForest G K h) level root j) :
      (levelChildren (coreBufferForest G K h) level v).card = 2 := by
    have hlevel : level v = j := ((mem_levelShell _ _ _ _ _).mp hv).2
    have hvK : v.val ∉ K.verts := by
      intro hK
      have hz := coreDistance_zero_of_mem G K hK
      change coreDistance G K v.val = j at hlevel
      omega
    have hd := coreBufferForest_inner_degree G h3 K h v hvK (by
      change coreDistance G K v.val = j at hlevel
      omega)
    have hc := levelChildren_card_pos (coreBufferForest G K h) level par hparent hedge v (by omega)
    omega
  exact shellSum_eigen_recurrence (coreBufferForest G K h) level par hparent hedge root j
    (fun v => φ v.val) a 2
    (coreBufferForest_shell_eigen G K h φ a heigen root (j + 1) (by omega) (by omega)) hbranch

/-- This closed layer formula includes both signs of the adjacency eigenvalue. -/
theorem bufferShellSum_signed_formula [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (φ : V → ℝ) (a L ε : ℝ) (heigen : G.adjMatrix ℝ *ᵥ φ = a • φ)
    (ha : a = ε * L) (hε : ε = 1 ∨ ε = -1) (z : K.verts) (n : ℕ) (hn : n + 1 ≤ h) :
    ε ^ (n + 1) * bufferShellSum G K h φ (n + 1) z =
      treeTransfer L (n + 1) * (L * φ z.val - ε * (K.coe.adjMatrix ℝ *ᵥ fun v => φ v.val) z) -
      treeTransfer L n * (((3 - Nat.card (K.neighborSet z.val) : ℕ) : ℝ) * φ z.val) := by
  have hs2 (hh : 2 ≤ h) : bufferShellSum G K h φ 2 z =
      (ε * L) * bufferShellSum G K h φ 1 z -
        ((3 - Nat.card (K.neighborSet z.val) : ℕ) : ℝ) * φ z.val := by
    rw [bufferShellSum_two G h3 K hKc h hh hrank φ a heigen z, ha]
  have hrec (j : ℕ) (hj : j + 3 ≤ h) : bufferShellSum G K h φ (j + 3) z =
      (ε * L) * bufferShellSum G K h φ (j + 2) z - 2 * bufferShellSum G K h φ (j + 1) z := by
    rw [show j + 3 = (j + 1) + 2 by omega,
      bufferShellSum_recurrence G h3 K hKc h hrank φ a heigen z (j + 1) (by omega) (by omega), ha]
  have he := treeTransfer_signed_solution L ε
    (((3 - Nat.card (K.neighborSet z.val) : ℕ) : ℝ) * φ z.val) hε
    (fun j => bufferShellSum G K h φ j z) h hs2 hrec n hn
  have hy : ε * bufferShellSum G K h φ 1 z =
      L * φ z.val - ε * (K.coe.adjMatrix ℝ *ᵥ fun v => φ v.val) z := by
    rw [bufferShellSum_one G K hKc h (by omega) hrank φ a heigen z, ha]
    rcases hε with rfl | rfl <;> ring
  rw [hy] at he
  exact he

end ErdosGyarfas
