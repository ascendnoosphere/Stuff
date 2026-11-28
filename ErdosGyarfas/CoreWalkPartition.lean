import ErdosGyarfas.CoreForestWalks
import ErdosGyarfas.WalkCounting

/-! The finite walk partition has no squared cross terms at a fixed length. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : G.Subgraph)

noncomputable def treeOnlyWalks (h : ℕ) (u v : V) : Finset (G.Walk u v) :=
  (nonbacktrackingWalks G h u v).filter fun p =>
    ∃ a : (coreRemainderForest G K).Walk u v, a.mapLe (coreRemainderForest_le G K) = p

noncomputable def coreUsingWalks (h : ℕ) (u v : V) : Finset (G.Walk u v) :=
  (nonbacktrackingWalks G h u v).filter (HasCoreWalkFactorization G K)

@[simp] theorem mem_treeOnlyWalks (h : ℕ) (u v : V) (p : G.Walk u v) :
    p ∈ treeOnlyWalks G K h u v ↔ p.length = h ∧ Nonbacktracking p ∧
      ∃ a : (coreRemainderForest G K).Walk u v, a.mapLe (coreRemainderForest_le G K) = p := by
  simp only [treeOnlyWalks, mem_filter, mem_nonbacktrackingWalks, and_assoc]

@[simp] theorem mem_coreUsingWalks (h : ℕ) (u v : V) (p : G.Walk u v) :
    p ∈ coreUsingWalks G K h u v ↔ p.length = h ∧ Nonbacktracking p ∧ HasCoreWalkFactorization G K p := by
  simp only [coreUsingWalks, mem_filter, mem_nonbacktrackingWalks, and_assoc]

theorem treeOnlyWalks_card_le_one (hforest : (coreRemainderForest G K).IsAcyclic)
    (h : ℕ) (u v : V) : (treeOnlyWalks G K h u v).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hnp, a, ha⟩ := (mem_treeOnlyWalks G K h u v p).mp hp
  obtain ⟨_, hnq, b, hb⟩ := (mem_treeOnlyWalks G K h u v q).mp hq
  have hna : Nonbacktracking a := (nonbacktracking_map_iff _ Function.injective_id a).mp (ha ▸ hnp)
  have hnb : Nonbacktracking b := (nonbacktracking_map_iff _ Function.injective_id b).mp (hb ▸ hnq)
  have he : a = b := congrArg Subtype.val (hforest.path_unique
    ⟨a, nonbacktracking_isPath_of_isAcyclic hforest a hna⟩
    ⟨b, nonbacktracking_isPath_of_isAcyclic hforest b hnb⟩)
  rw [← ha, ← hb, he]

theorem nonbacktrackingWalks_eq_tree_union_core
    (hforest : (coreRemainderForest G K).IsAcyclic)
    (hroots : ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v)
    (h : ℕ) (u v : V) : nonbacktrackingWalks G h u v = treeOnlyWalks G K h u v ∪ coreUsingWalks G K h u v := by
  ext p
  constructor
  · intro hp
    obtain ⟨hlen, hnp⟩ := (mem_nonbacktrackingWalks G h u v p).mp hp
    rcases nonbacktracking_forest_or_core G K hforest hroots p hnp with ht | hc
    · exact mem_union_left _ ((mem_treeOnlyWalks G K h u v p).mpr ⟨hlen, hnp, ht⟩)
    · exact mem_union_right _ ((mem_coreUsingWalks G K h u v p).mpr ⟨hlen, hnp, hc⟩)
  · intro hp
    rcases mem_union.mp hp with ht | hc
    · exact filter_subset _ _ ht
    · exact filter_subset _ _ hc

theorem coreUsingWalks_eq_empty_of_treeOnlyWalks_nonempty
    (hforest : (coreRemainderForest G K).IsAcyclic)
    (hroots : ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v)
    (h : ℕ) (u v : V) (ht : (treeOnlyWalks G K h u v).Nonempty) :
    coreUsingWalks G K h u v = ∅ := by
  obtain ⟨p, hp⟩ := ht
  obtain ⟨hlen, hnp, a, ha⟩ := (mem_treeOnlyWalks G K h u v p).mp hp
  have hna : Nonbacktracking a := (nonbacktracking_map_iff _ Function.injective_id a).mp (ha ▸ hnp)
  have hpa := nonbacktracking_isPath_of_isAcyclic hforest a hna
  apply eq_empty_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlenq, _, hfac⟩ := (mem_coreUsingWalks G K h u v q).mp hq
  have hlt := forest_path_shorter_than_core_walk G K hforest hroots ⟨a, hpa⟩ q hfac
  change a.length < q.length at hlt
  have hla : a.length = h := by simpa only [Walk.length_map] using (congrArg Walk.length ha).trans hlen
  omega

/-- The tree-only contribution is linear because its cardinal is zero or one. -/
theorem nonbacktrackingWalks_card_sq_partition
    (hforest : (coreRemainderForest G K).IsAcyclic)
    (hroots : ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v)
    (h : ℕ) (u v : V) : (nonbacktrackingWalks G h u v).card ^ 2 =
      (treeOnlyWalks G K h u v).card + (coreUsingWalks G K h u v).card ^ 2 := by
  rw [nonbacktrackingWalks_eq_tree_union_core G K hforest hroots h u v]
  by_cases ht : (treeOnlyWalks G K h u v).Nonempty
  · rw [coreUsingWalks_eq_empty_of_treeOnlyWalks_nonempty G K hforest hroots h u v ht]
    simp only [union_empty, card_empty, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero]
    have hle := treeOnlyWalks_card_le_one G K hforest h u v
    have hp := card_pos.mpr ht
    have he : (treeOnlyWalks G K h u v).card = 1 := by omega
    rw [he, one_pow]
  · rw [not_nonempty_iff_eq_empty.mp ht]
    simp

theorem coreUsingWalks_card_le
    (hforest : (coreRemainderForest G K).IsAcyclic)
    (hroots : ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v)
    (h : ℕ) {u v : V} {x y : K.verts} (a : (coreRemainderForest G K).Path u x.val)
    (b : (coreRemainderForest G K).Path y.val v) :
    (coreUsingWalks G K h u v).card ≤
      (nonbacktrackingWalks K.coe (h - a.val.length - b.val.length) x y).card := by
  let f : K.coe.Walk x y → G.Walk u v := fun m =>
    (a.val.mapLe (coreRemainderForest_le G K)).append
      ((m.map K.hom).append (b.val.mapLe (coreRemainderForest_le G K)))
  apply (card_le_card (t := (nonbacktrackingWalks K.coe (h - a.val.length - b.val.length) x y).image f) ?_).trans card_image_le
  intro p hp
  obtain ⟨hlen, hnp, hfac⟩ := (mem_coreUsingWalks G K h u v p).mp hp
  obtain ⟨m, _, hnm, heq⟩ := core_factorization_with_fixed_paths G K hforest hroots a b p hnp hfac
  have hle := congrArg Walk.length heq
  simp only [Walk.length_append, Walk.length_map] at hle
  exact mem_image.mpr ⟨m, (mem_nonbacktrackingWalks K.coe _ x y m).mpr ⟨by omega, hnm⟩, heq⟩

end ErdosGyarfas
