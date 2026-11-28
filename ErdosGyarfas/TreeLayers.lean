import ErdosGyarfas.RootedForest
import Mathlib.Algebra.GeomSum

/-! Exact level counts in a rooted tree with one first child and two later children. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def levelChildren (level : V → ℕ) (v : V) : Finset V := by
  classical
  exact univ.filter fun w => G.Adj v w ∧ level w = level v + 1

noncomputable def levelShell (level : V → ℕ) (root : V) (j : ℕ) : Finset V := by
  classical
  exact univ.filter fun v => G.Reachable root v ∧ level v = j

@[simp] theorem mem_levelShell (level : V → ℕ) (root : V) (j : ℕ) (v : V) :
    v ∈ levelShell G level root j ↔ G.Reachable root v ∧ level v = j := by
  classical
  simp only [levelShell, mem_filter, mem_univ, true_and]

@[simp] theorem mem_levelChildren (level : V → ℕ) (v w : V) :
    w ∈ levelChildren G level v ↔ G.Adj v w ∧ level w = level v + 1 := by
  classical
  simp only [levelChildren, mem_filter, mem_univ, true_and]

theorem levelChildren_parent (level : V → ℕ) (parent : V → V)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    {u v : V} (hv : v ∈ levelChildren G level u) : parent v = u := by
  have hh := (mem_filter.mp hv).2
  rcases hedge v u hh.1.symm with ⟨_, he⟩ | ⟨hl, _⟩
  · exact he
  · omega

theorem levelChildren_pairwiseDisjoint (level : V → ℕ) (parent : V → V)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u)) :
    (Set.univ : Set V).PairwiseDisjoint (levelChildren G level) := by
  intro u _ v _ huv
  apply disjoint_left.mpr
  intro w hwu hwv
  exact huv ((levelChildren_parent G level parent hedge hwu).symm.trans
    (levelChildren_parent G level parent hedge hwv))

theorem levelShell_succ_eq_biUnion (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (root : V) (j : ℕ) :
    levelShell G level root (j + 1) = (levelShell G level root j).biUnion (levelChildren G level) := by
  classical
  ext w
  simp only [levelShell, levelChildren, mem_filter, mem_univ, true_and, mem_biUnion]
  constructor
  · rintro ⟨hw, hlevel⟩
    obtain ⟨hadj, hlev⟩ := hparent w (by omega)
    exact ⟨parent w, ⟨hw.trans hadj.reachable, by omega⟩, hadj.symm, by omega⟩
  · rintro ⟨v, ⟨hv, hlev⟩, hadj, hlevel⟩
    exact ⟨hv.trans hadj.reachable, by omega⟩

theorem levelShell_succ_card (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (j : ℕ) :
    (levelShell G level root (j + 1)).card = ∑ v ∈ levelShell G level root j, (levelChildren G level v).card := by
  classical
  rw [levelShell_succ_eq_biUnion G level parent hparent root j]
  apply card_biUnion
  intro u _ v _ huv
  exact levelChildren_pairwiseDisjoint G level parent hedge (Set.mem_univ u) (Set.mem_univ v) huv

theorem levelChildren_card_zero (level : V → ℕ) (parent : V → V)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (v : V) (hv : level v = 0) : (levelChildren G level v).card = Nat.card (G.neighborSet v) := by
  classical
  have heq : (levelChildren G level v : Set V) = G.neighborSet v := by
    ext w
    simp only [levelChildren, mem_coe, mem_filter, mem_univ, true_and, mem_neighborSet]
    refine ⟨fun h => h.1, fun hadj => ⟨hadj, ?_⟩⟩
    rcases hedge v w hadj with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
  rw [← Set.ncard_coe_Finset, heq]
  rfl

theorem parent_not_mem_levelChildren (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (v : V) (hv : level v ≠ 0) : parent v ∉ levelChildren G level v := by
  have hlev := (hparent v hv).2
  simp only [levelChildren, mem_filter, mem_univ, true_and, not_and]
  intro _ hlevel
  omega

theorem neighborFinset_eq_insert_levelChildren (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (v : V) (hv : level v ≠ 0) :
    G.neighborFinset v = insert (parent v) (levelChildren G level v) := by
  classical
  obtain ⟨hadj, _⟩ := hparent v hv
  ext w
  simp only [mem_insert, levelChildren, mem_filter, mem_univ, true_and, mem_neighborFinset]
  constructor
  · intro hw
    rcases hedge v w hw with ⟨_, he⟩ | ⟨hl, _⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨hw, hl.symm⟩
  · rintro (rfl | ⟨hw, _⟩)
    · exact hadj
    · exact hw

theorem levelChildren_card_pos (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (v : V) (hv : level v ≠ 0) : (levelChildren G level v).card + 1 = Nat.card (G.neighborSet v) := by
  classical
  have heq := neighborFinset_eq_insert_levelChildren G level parent hparent hedge v hv
  have hh := congrArg Finset.card heq
  rw [card_insert_of_not_mem (parent_not_mem_levelChildren G level parent hparent v hv)] at hh
  simpa only [card_neighborFinset_eq_degree, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hh.symm

theorem levelShell_zero (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (hroot : level root = 0) : levelShell G level root 0 = {root} := by
  classical
  let c := G.connectedComponentMk root
  obtain ⟨z, hz, huniq⟩ := parent_levels_unique_root G level parent hparent hedge c
  have hr : root ∈ c.supp ∧ level root = 0 := ⟨(c.mem_supp_iff root).mpr rfl, hroot⟩
  have hzr := huniq root hr
  ext v
  simp only [levelShell, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hreach, hv⟩
    have hvc : v ∈ c.supp := (c.mem_supp_iff v).mpr (ConnectedComponent.sound hreach).symm
    exact (huniq v ⟨hvc, hv⟩).trans hzr.symm
  · rintro rfl
    exact ⟨Reachable.rfl, hroot⟩

/-- The initial number of branches multiplies each later binary layer. -/
theorem levelShell_card_branching (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (hroot : level root = 0)
    (h : ℕ) (hdegree : ∀ v, G.Reachable root v → 0 < level v → level v < h → Nat.card (G.neighborSet v) = 3)
    (j : ℕ) (hj : j + 1 ≤ h) :
    (levelShell G level root (j + 1)).card = Nat.card (G.neighborSet root) * 2 ^ j := by
  classical
  induction j with
  | zero =>
    rw [levelShell_succ_card G level parent hparent hedge root 0,
      levelShell_zero G level parent hparent hedge root hroot, sum_singleton,
      levelChildren_card_zero G level parent hedge root hroot, pow_zero, mul_one]
  | succ j ih =>
    rw [levelShell_succ_card G level parent hparent hedge root (j + 1)]
    have hc (v : V) (hv : v ∈ levelShell G level root (j + 1)) : (levelChildren G level v).card = 2 := by
      obtain ⟨hreach, hlevel⟩ := (mem_levelShell _ _ _ _ _).mp hv
      have hd := hdegree v hreach (by omega) (by omega)
      have hh := levelChildren_card_pos G level parent hparent hedge v (by omega)
      omega
    rw [sum_congr rfl hc]
    simp only [sum_const, smul_eq_mul, ih (by omega), pow_succ, mul_assoc]

/-- The shell at positive depth `j` contains exactly `2^(j-1)` vertices. -/
theorem levelShell_card_binary (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (hroot : level root = 0) (hrootdeg : Nat.card (G.neighborSet root) = 1)
    (h : ℕ) (hdegree : ∀ v, G.Reachable root v → 0 < level v → level v < h → Nat.card (G.neighborSet v) = 3)
    (j : ℕ) (hj : j + 1 ≤ h) : (levelShell G level root (j + 1)).card = 2 ^ j := by
  simpa only [hrootdeg, one_mul] using
    levelShell_card_branching G level parent hparent hedge root hroot h hdegree j hj

/-- Including the root, a binary tree truncated at depth `h` has exactly `2^h` vertices. -/
theorem levelShell_total_card (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (hroot : level root = 0) (hrootdeg : Nat.card (G.neighborSet root) = 1)
    (h : ℕ) (hdegree : ∀ v, G.Reachable root v → 0 < level v → level v < h → Nat.card (G.neighborSet v) = 3)
    (hbound : ∀ v, G.Reachable root v → level v ≤ h) :
    Nat.card {v : V // G.Reachable root v} = 2 ^ h := by
  classical
  have hs : ({v | G.Reachable root v} : Set V) = (univ.filter (G.Reachable root) : Set V) := by
    ext v
    simp
  change ({v | G.Reachable root v} : Set V).ncard = 2 ^ h
  rw [hs, Set.ncard_coe_Finset]
  have heq : (range (h + 1)).biUnion (levelShell G level root) = univ.filter (G.Reachable root) := by
    ext v
    simp only [mem_biUnion, levelShell, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨_, _, hreach, _⟩
      exact hreach
    · intro hreach
      exact ⟨level v, by have hh := hbound v hreach; omega, hreach, rfl⟩
  have hdisj : (range (h + 1) : Set ℕ).PairwiseDisjoint (levelShell G level root) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro v hvi hvj
    have hi := ((mem_filter.mp hvi).2).2
    have hj := ((mem_filter.mp hvj).2).2
    exact hij (hi.symm.trans hj)
  rw [← heq, card_biUnion hdisj, sum_range_succ']
  rw [levelShell_zero G level parent hparent hedge root hroot, card_singleton]
  have hs : (∑ j ∈ range h, (levelShell G level root (j + 1)).card) = ∑ j ∈ range h, 2 ^ j := by
    apply sum_congr rfl
    intro j hj
    exact levelShell_card_binary G level parent hparent hedge root hroot hrootdeg h hdegree j
      (by have hh := mem_range.mp hj; omega)
  rw [hs]
  simpa only [one_mul, mul_one, Nat.reduceAdd] using geom_sum_mul_add (1 : ℕ) h

end ErdosGyarfas
