import ErdosGyarfas.CoreForestWalks
import ErdosGyarfas.TreeLayers

/-! Attached tree paths have their core depth, and each depth has at most a binary number of vertices. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (K : G.Subgraph)

theorem exists_coreRemainderParents (hc : G.Connected) (hKc : K.coe.Connected)
    (hr : cycleRank K.coe = cycleRank G) :
    ∃ par : V → V,
      (∀ v, coreDistance G K v ≠ 0 → (coreRemainderForest G K).Adj v (par v) ∧
        coreDistance G K (par v) + 1 = coreDistance G K v) ∧
      ∀ u v, (coreRemainderForest G K).Adj u v →
        (coreDistance G K v + 1 = coreDistance G K u ∧ par u = v) ∨
        (coreDistance G K u + 1 = coreDistance G K v ∧ par v = u) := by
  classical
  let n := Fintype.card V
  let N := coreNeighborhood G K n
  have hN : N = ⊤ := coreNeighborhood_eq_top G hc K (by
    obtain ⟨v⟩ := hKc.nonempty
    exact ⟨v, v.property⟩)
  have hv (v : V) : v ∈ N.verts := by rw [hN]; trivial
  have hrN : cycleRank N.coe = cycleRank K.coe := by rw [hN, cycleRank_iso Subgraph.topIso, hr]
  obtain ⟨parent, hstep, hedge⟩ := exists_coreBufferParents G K hKc n hrN
  let par (v : V) := (parent ⟨v, hv v⟩).val
  refine ⟨par, ?_, ?_⟩
  · intro v hvpos
    obtain ⟨hadj, hlev⟩ := hstep ⟨v, hv v⟩ hvpos
    exact ⟨⟨N.adj_sub hadj.1, hadj.2⟩, hlev⟩
  · intro u v hadj
    have hNadj : N.Adj u v := by rw [hN]; exact hadj.1
    rcases hedge ⟨u, hv u⟩ ⟨v, hv v⟩ ⟨hNadj, hadj.2⟩ with ⟨hl, hp⟩ | ⟨hl, hp⟩
    · exact Or.inl ⟨hl, congrArg Subtype.val hp⟩
    · exact Or.inr ⟨hl, congrArg Subtype.val hp⟩

theorem coreRemainderForest_neighbor_card (v : V) :
    Nat.card ((coreRemainderForest G K).neighborSet v) + Nat.card (K.neighborSet v) =
      Nat.card (G.neighborSet v) := by
  have he : (coreRemainderForest G K).neighborSet v = G.neighborSet v \ K.neighborSet v := rfl
  change ((coreRemainderForest G K).neighborSet v).ncard + (K.neighborSet v).ncard = (G.neighborSet v).ncard
  rw [he, Set.ncard_diff (K.neighborSet_subset v), Nat.sub_add_cancel
    (Set.ncard_le_ncard (K.neighborSet_subset v))]

theorem coreRemainderForest_shell_card_le (hc : G.Connected) (hKc : K.coe.Connected)
    (hr : cycleRank K.coe = cycleRank G)
    (hmax : ∀ v, Nat.card (G.neighborSet v) ≤ 3)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v))
    (z : K.verts) (d : ℕ) :
    (levelShell (coreRemainderForest G K) (coreDistance G K) z.val d).card ≤ 2 ^ d := by
  classical
  let F := coreRemainderForest G K
  let level := coreDistance G K
  obtain ⟨par, hstep, hedge⟩ := exists_coreRemainderParents G K hc hKc hr
  have hchild (v : V) : (levelChildren F level v).card ≤ 2 := by
    have hs := coreRemainderForest_neighbor_card G K v
    change Nat.card (F.neighborSet v) + Nat.card (K.neighborSet v) = Nat.card (G.neighborSet v) at hs
    have hm := hmax v
    by_cases hv : level v = 0
    · have hvK : v ∈ K.verts := by
        obtain ⟨root⟩ := hKc.nonempty
        exact (coreDistance_zero_iff G K ⟨root, root.property, hc root v⟩).mp hv
      have hd := hmin v hvK
      rw [levelChildren_card_zero F level par hedge v hv]
      omega
    · have hh := levelChildren_card_pos F level par hstep hedge v hv
      omega
  induction d with
  | zero =>
    rw [levelShell_zero F level par hstep hedge z (coreDistance_zero_of_mem G K z.property), card_singleton, pow_zero]
  | succ d ih =>
    rw [levelShell_succ_card F level par hstep hedge z d]
    calc
      _ ≤ ∑ _v ∈ levelShell F level z d, (2 : ℕ) := sum_le_sum fun v _ => hchild v
      _ = (levelShell F level z d).card * 2 := by simp
      _ ≤ 2 ^ d * 2 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem coreRemainderForest_path_length (hc : G.Connected) (hKc : K.coe.Connected)
    (hr : cycleRank K.coe = cycleRank G) {z : K.verts} {v : V}
    (p : (coreRemainderForest G K).Path z.val v) : p.val.length = coreDistance G K v := by
  classical
  let F := coreRemainderForest G K
  let level := coreDistance G K
  obtain ⟨par, hstep, _⟩ := exists_coreRemainderParents G K hc hKc hr
  obtain ⟨hforest, hroots⟩ := coreRemainderForest_of_rank_eq G hc K hKc hr
  have hpaths (n : ℕ) : ∀ w, level w = n →
      ∃ root ∈ K.verts, ∃ q : F.Walk w root, q.length = level w := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hn
      by_cases hw : level w = 0
      · have hwK : w ∈ K.verts :=
          (coreDistance_zero_iff G K ⟨z, z.property, hc z w⟩).mp hw
        exact ⟨w, hwK, Walk.nil, hw.symm⟩
      · obtain ⟨hadj, hlev⟩ := hstep w hw
        change level (par w) + 1 = level w at hlev
        obtain ⟨root, hroot, q, hq⟩ := ih (level (par w)) (by omega) (par w) rfl
        exact ⟨root, hroot, Walk.cons hadj q, by simpa only [Walk.length_cons, hq] using hlev⟩
  obtain ⟨root, hroot, q, hq⟩ := hpaths (level v) v rfl
  obtain ⟨r, _, huniq⟩ := hroots v
  have he : root = z.val := (huniq root ⟨hroot, ⟨q.reverse⟩⟩).trans
    (huniq z ⟨z.property, ⟨p.val⟩⟩).symm
  subst root
  apply le_antisymm
  · have hh := forest_path_length_le_walk F hforest p q.reverse
    simpa only [Walk.length_reverse, hq] using hh
  · have hh := coreDistance_le_walk G K z.property (p.val.mapLe (coreRemainderForest_le G K))
    simpa only [Walk.length_map] using hh

end ErdosGyarfas
