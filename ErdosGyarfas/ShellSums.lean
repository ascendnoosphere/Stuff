import ErdosGyarfas.TreeLayers

/-! Native layer sums and the eigenfunction recurrence in a rooted forest. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def shellSum (level : V → ℕ) (root : V) (j : ℕ) (x : V → ℝ) : ℝ :=
  ∑ v ∈ levelShell G level root j, x v

theorem shellSum_one (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (hroot : level root = 0) (x : V → ℝ) :
    shellSum G level root 1 x = ∑ v ∈ G.neighborFinset root, x v := by
  classical
  have heq : levelShell G level root 1 = G.neighborFinset root := by
    rw [show 1 = 0 + 1 by omega, levelShell_succ_eq_biUnion G level parent hparent,
      levelShell_zero G level parent hparent hedge root hroot, singleton_biUnion]
    ext v
    simp only [levelChildren, mem_filter, mem_univ, true_and, mem_neighborFinset]
    refine ⟨fun h => h.1, fun hadj => ⟨hadj, ?_⟩⟩
    rcases hedge root v hadj with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
  rw [shellSum, heq]

theorem sum_levelShell_succ (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (j : ℕ) (x : V → ℝ) :
    shellSum G level root (j + 1) x =
      ∑ v ∈ levelShell G level root j, ∑ w ∈ levelChildren G level v, x w := by
  classical
  rw [shellSum, levelShell_succ_eq_biUnion G level parent hparent root j]
  apply sum_biUnion
  intro u _ v _ huv
  exact levelChildren_pairwiseDisjoint G level parent hedge (Set.mem_univ u) (Set.mem_univ v) huv

theorem shellSum_parent (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (j : ℕ) (x : V → ℝ) :
    shellSum G level root (j + 1) (fun v => x (parent v)) =
      ∑ v ∈ levelShell G level root j, (levelChildren G level v).card * x v := by
  classical
  rw [sum_levelShell_succ G level parent hparent hedge]
  apply sum_congr rfl
  intro v _
  calc
    _ = ∑ _w ∈ levelChildren G level v, x v := by
      apply sum_congr rfl
      intro w hw
      rw [levelChildren_parent G level parent hedge hw]
    _ = _ := by simp

theorem sum_neighborFinset_parent_children (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (v : V) (hv : level v ≠ 0) (x : V → ℝ) :
    (∑ w ∈ G.neighborFinset v, x w) = x (parent v) + ∑ w ∈ levelChildren G level v, x w := by
  classical
  rw [neighborFinset_eq_insert_levelChildren G level parent hparent hedge v hv,
    sum_insert (parent_not_mem_levelChildren G level parent hparent v hv)]

/-- Sum the eigenfunction equation over one positive layer. -/
theorem shellSum_eigen_step (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (j : ℕ) (hj : 0 < j) (x : V → ℝ) (a : ℝ)
    (heigen : ∀ v ∈ levelShell G level root j, (∑ w ∈ G.neighborFinset v, x w) = a * x v) :
    shellSum G level root (j + 1) x =
      a * shellSum G level root j x - shellSum G level root j (fun v => x (parent v)) := by
  classical
  rw [sum_levelShell_succ G level parent hparent hedge]
  have hchild (v : V) (hv : v ∈ levelShell G level root j) :
      (∑ w ∈ levelChildren G level v, x w) = a * x v - x (parent v) := by
    have hlevel := ((mem_filter.mp hv).2).2
    have hh := heigen v hv
    rw [sum_neighborFinset_parent_children G level parent hparent hedge v (by omega)] at hh
    linarith
  rw [sum_congr rfl hchild, sum_sub_distrib, ← mul_sum]
  rfl

/-- The factor in the second term is the exact number of children per preceding vertex. -/
theorem shellSum_eigen_recurrence (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (root : V) (j : ℕ) (x : V → ℝ) (a : ℝ) (b : ℕ)
    (heigen : ∀ v ∈ levelShell G level root (j + 1), (∑ w ∈ G.neighborFinset v, x w) = a * x v)
    (hbranch : ∀ v ∈ levelShell G level root j, (levelChildren G level v).card = b) :
    shellSum G level root (j + 2) x =
      a * shellSum G level root (j + 1) x - b * shellSum G level root j x := by
  classical
  rw [show j + 2 = (j + 1) + 1 by omega,
    shellSum_eigen_step G level parent hparent hedge root (j + 1) (by omega) x a heigen,
    shellSum_parent G level parent hparent hedge]
  congr 1
  rw [shellSum, mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [hbranch v hv]

theorem shellSum_sq_le (level : V → ℕ) (root : V) (j : ℕ) (x : V → ℝ) :
    shellSum G level root j x ^ 2 ≤
      (levelShell G level root j).card * shellSum G level root j (fun v => x v ^ 2) := by
  classical
  have hh := sum_mul_sq_le_sq_mul_sq (levelShell G level root j) (fun _ => (1 : ℝ)) x
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, shellSum] using hh

end ErdosGyarfas
