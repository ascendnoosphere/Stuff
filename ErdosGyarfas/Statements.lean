import ErdosGyarfas.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

/-!
These propositions record the main cycle and rank claims. A definition of a proposition is
not a proof. `PrescribedLengths.lean` proves the prescribed-length statement and its girth corollary.
`EvenInterval.lean` proves the smaller-girth interval. `SparseDichotomy.lean` proves both rank statements.
-/

namespace ErdosGyarfas

open SimpleGraph

noncomputable def log₂ (x : ℝ) : ℝ := Real.logb 2 x

def halfGirth (g : ℕ) : ℕ := (g - 1) / 2

noncomputable def roundPowerTwo (x : ℝ) : ℕ := 2 ^ ⌈log₂ x⌉₊

/-- Cycle rank includes all connected components. -/
noncomputable def cycleRank {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet + Nat.card G.ConnectedComponent - Nat.card V

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Prescribed even lengths under a girth-dependent inequality. -/
def PrescribedEvenLengths : Prop :=
  64 ≤ n → G.IsRegularOfDegree 3 →
  ∀ q : ℕ, Even q → 2 * log₂ n + 4 ≤ (q : ℝ) →
    (9 / 2 : ℝ) * n * (q : ℝ) ^ 2 < (2 : ℝ) ^ (2 * halfGirth G.girth) →
    HasCycleLength G q

/-- The stronger girth hypothesis gives an interval and a power-of-two cycle. -/
def OriginalGirthCorollary : Prop :=
  64 ≤ n → G.IsRegularOfDegree 3 →
  log₂ n + 2 * log₂ (log₂ n) + 9 ≤ (G.girth : ℝ) →
    (∀ q : ℕ, Even q → 2 * log₂ n + 4 ≤ (q : ℝ) →
      (q : ℝ) < (16 / 3 : ℝ) * log₂ n → HasCycleLength G q) ∧
    ∃ q, IsDyadic q ∧ HasCycleLength G q

noncomputable def intervalScale (n : ℕ) : ℝ :=
  2 * log₂ (log₂ n) + 2 * log₂ (log₂ (log₂ n)) + 10

/-- Every even length in the closed interval occurs. -/
def EvenCycleInterval : Prop :=
  2 ^ 64 ≤ n → G.IsRegularOfDegree 3 →
  ⌈4 * log₂ (log₂ n) + 4 * log₂ (log₂ (log₂ n)) + 22⌉₊ ≤ G.girth →
    ∀ q : ℕ, Even q → log₂ n * intervalScale n ≤ (q : ℝ) →
      (q : ℝ) ≤ 2 * log₂ n * intervalScale n → HasCycleLength G q

noncomputable def sparseRadius (n R : ℕ) : ℕ :=
  let u := log₂ (log₂ n + 2)
  let c : ℝ := 16 * (R - 1 : ℕ) ^ 2
  ⌈4 * c * (u + log₂ (u + 2) + 2 * log₂ (c + 1) + 10)⌉₊

noncomputable def sparseBudget (n R : ℕ) : ℕ := (4 * R - 1) * (2 * sparseRadius n R + 1)

noncomputable def sparseLength (n R : ℕ) : ℕ :=
  roundPowerTwo (2 * sparseRadius n R * log₂ n)

/-- A prescribed dyadic cycle or a small connected subgraph of rank `R + 1`. -/
def SparseRankDichotomy : Prop :=
  ∀ R : ℕ, 3 ≤ R → 2 * (R - 1) < n → G.Connected → G.IsRegularOfDegree 3 →
    HasCycleLength G (sparseLength n R) ∨
    ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ sparseBudget n R

noncomputable def witnessRank (n : ℕ) : ℕ :=
  ⌊(log₂ n / (4096 * log₂ (log₂ n + 2))) ^ (1 / 3 : ℝ)⌋₊

/-- The subgraph part of the logarithmic-size witness claim; kernel extraction is separate. -/
def LogarithmicRankWitness : Prop :=
  G.Connected → G.IsRegularOfDegree 3 → DyadicFree G →
  20 ≤ log₂ (log₂ n + 2) → 3 ≤ witnessRank n →
    ∃ J : G.Subgraph, J.coe.Connected ∧ (Nat.card J.edgeSet : ℝ) < log₂ n ∧
      cycleRank J.coe = witnessRank n + 1 ∧
      (1 / 16 : ℝ) * (log₂ n / log₂ (log₂ n + 2)) ^ (1 / 3 : ℝ) <
        (cycleRank J.coe : ℝ)

end ErdosGyarfas
