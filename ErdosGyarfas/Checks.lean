import ErdosGyarfas.Counts
import ErdosGyarfas.Parameters
import ErdosGyarfas.Polynomials

/-! Boundary checks for the definitions and walk conventions. -/

namespace ErdosGyarfas

example : ¬ IsDyadic 2 := by
  intro h
  have := h.four_le
  omega

example (G : SimpleGraph (Fin 0)) : ¬ ∃ q, HasCycleLength G q := by
  rintro ⟨_, v, _⟩
  exact Fin.elim0 v

example : ¬ HasCycleLength (⊥ : SimpleGraph (Fin 4)) 4 := by
  rintro ⟨v, p, hp, _⟩
  exact hp.ne_bot rfl

example : walkPolynomial (3 : ℝ) 2 = 6 := by norm_num [walkPolynomial]

example : roundPowerTwo 16 = 16 := by
  change 2 ^ ⌈Real.logb (2 : ℕ) (16 : ℕ)⌉₊ = 16
  rw [Real.natCeil_logb_natCast]
  change 2 ^ Nat.clog 2 (2 ^ 4) = 2 ^ 4
  rw [Nat.clog_pow 2 4 (by norm_num)]

/-- A return whose only immediate reversal is at the closing junction. -/
def closingReversal : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
    (.cons (v := 1) (by decide) (.cons (v := 0) (by decide) .nil))))

example : Nonbacktracking closingReversal := by
  norm_num [Nonbacktracking, closingReversal]
  decide

example : closingReversal.penultimate = closingReversal.snd := by
  rfl

example : ¬ closingReversal.IsCycle := by
  intro h
  have hn := h.support_nodup
  norm_num [closingReversal, SimpleGraph.Walk.support] at hn

end ErdosGyarfas
