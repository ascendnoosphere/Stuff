import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! Basic definitions use mathlib's finite simple graphs and simple cycles. -/

namespace ErdosGyarfas

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A simple cycle with exactly `q` edges. -/
def HasCycleLength (q : ℕ) : Prop :=
  ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = q

/-- Powers of two that can be lengths of cycles in a simple graph. -/
def IsDyadic (q : ℕ) : Prop := ∃ k : ℕ, 2 ≤ k ∧ q = 2 ^ k

def DyadicFree : Prop := ∀ q, IsDyadic q → ¬ HasCycleLength G q

/-- The original problem includes all nonempty finite simple graphs of minimum degree three. -/
def Conjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    0 < n → (∀ v, 3 ≤ G.degree v) → ∃ q, IsDyadic q ∧ HasCycleLength G q

theorem isDyadic_four : IsDyadic 4 := ⟨2, le_rfl, rfl⟩

theorem IsDyadic.four_le {q : ℕ} (hq : IsDyadic q) : 4 ≤ q := by
  obtain ⟨k, hk, rfl⟩ := hq
  exact_mod_cast (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk)

theorem IsDyadic.even {q : ℕ} (hq : IsDyadic q) : Even q := by
  obtain ⟨k, hk, rfl⟩ := hq
  refine ⟨2 ^ (k - 1), ?_⟩
  conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  omega

theorem HasCycleLength.three_le {q : ℕ} (hq : HasCycleLength G q) : 3 ≤ q := by
  obtain ⟨v, p, hp, rfl⟩ := hq
  exact hp.three_le_length

theorem HasCycleLength.le_card [Fintype V] {q : ℕ}
    (hq : HasCycleLength G q) : q ≤ Fintype.card V := by
  obtain ⟨v, p, hp, rfl⟩ := hq
  have h := hp.support_nodup.length_le_card
  simpa [List.length_tail, p.length_support] using h

theorem HasCycleLength.girth_le {q : ℕ} (hq : HasCycleLength G q) : G.girth ≤ q := by
  obtain ⟨v, p, hp, rfl⟩ := hq
  have he : G.egirth ≤ (p.length : ℕ∞) :=
    (SimpleGraph.le_egirth.mp (le_refl G.egirth)) v p hp
  exact ENat.toNat_le_toNat he (by simp)

theorem dyadicFree_iff : DyadicFree G ↔ ¬ ∃ q, IsDyadic q ∧ HasCycleLength G q := by
  simp only [DyadicFree, not_exists, not_and]

section Finite

variable [Fintype V] [DecidableRel G.Adj]

theorem cubic_degree_sum (hc : G.IsRegularOfDegree 3) :
    3 * Fintype.card V = 2 * G.edgeFinset.card := by
  simpa [hc.degree_eq, mul_comm] using G.sum_degrees_eq_twice_card_edges

theorem cubic_even_order (hc : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  have h := cubic_degree_sum G hc
  apply Nat.even_iff.mpr
  omega

theorem cubic_order_ge_four [Nonempty V] (hc : G.IsRegularOfDegree 3) :
    4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have := G.degree_lt_card_verts v
  rw [hc.degree_eq] at this
  omega

end Finite

end ErdosGyarfas
