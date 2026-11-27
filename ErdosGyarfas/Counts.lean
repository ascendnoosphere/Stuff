import ErdosGyarfas.Walks
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

/-! Rooted returns retain their starting vertex and orientation. -/

namespace ErdosGyarfas

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev RootedReturn (q : ℕ) := Σ v : V, {p : G.Walk v v // p.length = q}

noncomputable def closedNonbacktracking (q : ℕ) : Finset (RootedReturn G q) := by
  classical
  exact Finset.univ.filter fun w => Nonbacktracking w.2.1 ∧ 3 ≤ q ∧
    w.2.1.penultimate ≠ w.2.1.snd

noncomputable def nonsimpleClosed (q : ℕ) : Finset (RootedReturn G q) := by
  classical
  exact (closedNonbacktracking G q).filter fun w => ¬ w.2.1.IsCycle

/-- The finite-set form of the trace comparison used by all three cycle arguments. -/
theorem hasCycleLength_of_nonsimple_lt (q : ℕ)
    (h : (nonsimpleClosed G q).card < (closedNonbacktracking G q).card) :
    HasCycleLength G q := by
  classical
  by_contra hn
  have he : nonsimpleClosed G q = closedNonbacktracking G q := by
    apply Finset.filter_eq_self.mpr
    intro w _ hw
    exact hn ⟨w.1, w.2.1, hw, w.2.2⟩
  rw [he] at h
  exact (lt_irrefl _ h)

end ErdosGyarfas
