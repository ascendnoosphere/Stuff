import ErdosGyarfas.CoreBuffers
import ErdosGyarfas.TreeLayers

/-! Native degrees and exact binary layer counts in cubic core buffers. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem coreBufferForest_neighbor_card (K : G.Subgraph) (h : ℕ)
    (v : (coreNeighborhood G K h).verts) :
    Nat.card ((coreBufferForest G K h).neighborSet v) =
      ((coreNeighborhood G K h).neighborSet v.val \ K.neighborSet v.val).ncard := by
  apply Nat.card_congr
  exact {
    toFun := fun w => ⟨w.val.val, w.property⟩
    invFun := fun w => ⟨⟨w.val, (coreNeighborhood G K h).edge_vert w.property.1.symm⟩, w.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem coreBufferForest_inner_degree [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (h : ℕ) (v : (coreNeighborhood G K h).verts)
    (hvK : v.val ∉ K.verts) (hinner : coreDistance G K v.val < h) :
    Nat.card ((coreBufferForest G K h).neighborSet v) = 3 := by
  classical
  have hKempty : K.neighborSet v.val = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro w hw
    exact hvK (K.edge_vert hw)
  rw [coreBufferForest_neighbor_card, hKempty, Set.diff_empty,
    coreNeighborhood_neighborSet_eq G K h v.property hinner]
  have hd := h3 v.val
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hd
  exact hd

theorem coreBufferForest_root_degree_eq [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (h : ℕ) (hh : 0 < h) (v : V) (hv : v ∈ K.verts) :
    Nat.card ((coreBufferForest G K h).neighborSet ⟨v, (le_coreNeighborhood G K h).1 hv⟩) =
      3 - Nat.card (K.neighborSet v) := by
  classical
  rw [coreBufferForest_neighbor_card,
    coreNeighborhood_neighborSet_eq G K h ((le_coreNeighborhood G K h).1 hv)
      (by simpa only [coreDistance_zero_of_mem G K hv] using hh),
    Set.ncard_diff (K.neighborSet_subset v)]
  have hd := h3 v
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hd
  change Nat.card (G.neighborSet v) - Nat.card (K.neighborSet v) = 3 - Nat.card (K.neighborSet v)
  rw [hd]

theorem coreBufferForest_root_degree [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (h : ℕ) (hh : 0 < h) (v : V) (hv : v ∈ K.verts)
    (hdegree : Nat.card (K.neighborSet v) = 2) :
    Nat.card ((coreBufferForest G K h).neighborSet ⟨v, (le_coreNeighborhood G K h).1 hv⟩) = 1 := by
  rw [coreBufferForest_root_degree_eq G h3 K h hh v hv, hdegree]

/-- Every attached tree has exactly `2^(j-1)` vertices at positive depth `j ≤ h`. -/
theorem coreBufferForest_shell_card [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (root : V) (hroot : root ∈ K.verts) (hdegree : Nat.card (K.neighborSet root) = 2)
    (j : ℕ) (hj : j + 1 ≤ h) :
    (levelShell (coreBufferForest G K h) (fun v => coreDistance G K v.val)
      ⟨root, (le_coreNeighborhood G K h).1 hroot⟩ (j + 1)).card = 2 ^ j := by
  classical
  obtain ⟨par, hparent, hedge⟩ := exists_coreBufferParents G K hKc h hrank
  apply levelShell_card_binary (coreBufferForest G K h) (fun v => coreDistance G K v.val)
    par hparent hedge ⟨root, (le_coreNeighborhood G K h).1 hroot⟩
    (coreDistance_zero_of_mem G K hroot) (coreBufferForest_root_degree G h3 K h (by omega) root hroot hdegree) h
  · intro v _ hpos hinner
    apply coreBufferForest_inner_degree G h3 K h v _ hinner
    intro hv
    have hz := coreDistance_zero_of_mem G K hv
    omega
  · exact hj

theorem coreBufferForest_shell_card_le [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v)) (z : K.verts)
    (j : ℕ) (hj : j + 1 ≤ h) :
    (levelShell (coreBufferForest G K h) (fun v => coreDistance G K v.val)
      ⟨z.val, (le_coreNeighborhood G K h).1 z.property⟩ (j + 1)).card ≤ 2 ^ j := by
  classical
  obtain ⟨par, hparent, hedge⟩ := exists_coreBufferParents G K hKc h hrank
  have hdegree : ∀ v, (coreBufferForest G K h).Reachable
      ⟨z.val, (le_coreNeighborhood G K h).1 z.property⟩ v → 0 < coreDistance G K v.val →
      coreDistance G K v.val < h → Nat.card ((coreBufferForest G K h).neighborSet v) = 3 := by
    intro v _ hpos hinner
    apply coreBufferForest_inner_degree G h3 K h v _ hinner
    intro hvK
    have hz := coreDistance_zero_of_mem G K hvK
    omega
  rw [levelShell_card_branching _ _ par hparent hedge _
    (coreDistance_zero_of_mem G K z.property) h hdegree j hj,
    coreBufferForest_root_degree_eq G h3 K h (by omega) z.val z.property]
  have hh := hmin z.val z.property
  have hcoef : 3 - Nat.card (K.neighborSet z.val) ≤ 1 := by omega
  simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ j) hcoef

/-- Each degree-two core vertex roots a tree of exactly `2^h` vertices, including the root. -/
theorem coreBufferForest_tree_card [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ) (hh : 0 < h)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (root : V) (hroot : root ∈ K.verts) (hdegree : Nat.card (K.neighborSet root) = 2) :
    Nat.card {v : (coreNeighborhood G K h).verts //
      (coreBufferForest G K h).Reachable ⟨root, (le_coreNeighborhood G K h).1 hroot⟩ v} = 2 ^ h := by
  classical
  obtain ⟨par, hparent, hedge⟩ := exists_coreBufferParents G K hKc h hrank
  have hdegrees : ∀ v, (coreBufferForest G K h).Reachable
      ⟨root, (le_coreNeighborhood G K h).1 hroot⟩ v → 0 < coreDistance G K v.val →
      coreDistance G K v.val < h → Nat.card ((coreBufferForest G K h).neighborSet v) = 3 := by
    intro v _ hpos hinner
    apply coreBufferForest_inner_degree G h3 K h v _ hinner
    intro hv
    have hz := coreDistance_zero_of_mem G K hv
    omega
  have hbounds : ∀ v : (coreNeighborhood G K h).verts, (coreBufferForest G K h).Reachable
      ⟨root, (le_coreNeighborhood G K h).1 hroot⟩ v → coreDistance G K v.val ≤ h := by
    intro v _
    obtain ⟨u, hu, p, hp⟩ := v.property
    exact (coreDistance_le_walk G K hu p).trans hp
  have hc := levelShell_total_card (coreBufferForest G K h) (fun v => coreDistance G K v.val)
    par hparent hedge ⟨root, (le_coreNeighborhood G K h).1 hroot⟩
    (coreDistance_zero_of_mem G K hroot) (coreBufferForest_root_degree G h3 K h hh root hroot hdegree) h hdegrees hbounds
  exact hc

/-- The disjoint attached trees give the exact power-of-two lower bound for a buffer's order. -/
theorem coreBufferForest_order_lower [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ) (hh : 0 < h)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe) :
    Nat.card {v : V // v ∈ K.verts ∧ Nat.card (K.neighborSet v) = 2} * 2 ^ h ≤
      Nat.card (coreNeighborhood G K h).verts := by
  classical
  let Z := {v : V // v ∈ K.verts ∧ Nat.card (K.neighborSet v) = 2}
  let H := coreBufferForest G K h
  let root (z : Z) : (coreNeighborhood G K h).verts := ⟨z.val, (le_coreNeighborhood G K h).1 z.property.1⟩
  let F (z : Z) := univ.filter (H.Reachable (root z))
  have hFcard (z : Z) : (F z).card = 2 ^ h := by
    have hc := coreBufferForest_tree_card G h3 K hKc h hh hrank z.val z.property.1 z.property.2
    have hs : (F z : Set (coreNeighborhood G K h).verts) = {v | H.Reachable (root z) v} := by
      ext v
      simp only [F, mem_coe, mem_filter, mem_univ, true_and, Set.mem_setOf_eq]
    rw [← Set.ncard_coe_Finset, hs]
    exact hc
  have hdisj : (univ : Finset Z).toSet.PairwiseDisjoint F := by
    intro z _ w _ hzw
    apply disjoint_left.mpr
    intro v hzv hwv
    have hz : H.Reachable (root z) v := (mem_filter.mp hzv).2
    have hw : H.Reachable (root w) v := (mem_filter.mp hwv).2
    let c := H.connectedComponentMk (root z)
    obtain ⟨r, _, huniq⟩ := (coreBufferForest_of_rank_eq G K hKc h hrank).2 c
    have hzc : root z ∈ c.supp := (c.mem_supp_iff (root z)).mpr rfl
    have hwc : root w ∈ c.supp := (c.mem_supp_iff (root w)).mpr
      (ConnectedComponent.sound (hz.trans hw.symm)).symm
    have he : root z = root w :=
      (huniq (root z) ⟨hzc, z.property.1⟩).trans (huniq (root w) ⟨hwc, w.property.1⟩).symm
    have hev : z.val = w.val := congrArg (fun v : (coreNeighborhood G K h).verts => v.val) he
    exact hzw (Subtype.ext hev)
  have hcard := card_le_card (subset_univ ((univ : Finset Z).biUnion F))
  rw [card_biUnion hdisj] at hcard
  simp only [hFcard, sum_const, card_univ, smul_eq_mul] at hcard
  change Nat.card Z * 2 ^ h ≤ Nat.card (coreNeighborhood G K h).verts
  rw [@Nat.card_eq_fintype_card Z _, @Nat.card_eq_fintype_card (coreNeighborhood G K h).verts _]
  exact hcard

end ErdosGyarfas
