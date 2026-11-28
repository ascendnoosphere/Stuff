import ErdosGyarfas.CoreEnergy
import ErdosGyarfas.PerronFrobenius

/-! The proper-core cutoff bounds the full complex spectral radius. -/

namespace ErdosGyarfas

open SimpleGraph Matrix
open scoped Matrix.L2OpNorm

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem core_nonbacktracking_spectralRadius_lt (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) :
    (spectralRadius ℂ ((nonbacktrackingMatrix G).map Complex.ofReal)).toReal <
      2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨z, hz⟩ := hz
  have hn : (G.neighborSet z).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    change Nat.card (G.neighborSet z) ≠ 0
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, hz]
    decide
  obtain ⟨w, hw⟩ := hn
  letI : Nonempty G.Dart := ⟨⟨(z, w), hw⟩⟩
  by_contra! hge
  have hdet := core_nonbacktracking_det_pos G hc hd ⟨z, hz⟩ R hR hr _ hge
  have hB : ∀ d e, 0 ≤ nonbacktrackingMatrix G d e := by
    intro d e
    unfold nonbacktrackingMatrix
    split_ifs <;> norm_num
  obtain ⟨x, hx, _, he⟩ := finite_matrix_perron_frobenius (nonbacktrackingMatrix G) hB
  have hx0 : (fun i => x i) ≠ 0 := by
    intro h
    have hzero : x = 0 := by ext i; exact congrFun h i
    simp only [hzero, norm_zero, zero_ne_one] at hx
  have hk : ((spectralRadius ℂ ((nonbacktrackingMatrix G).map Complex.ofReal)).toReal •
      (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G) *ᵥ (fun i => x i) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, he, sub_self]
  have hezero := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hx0, hk⟩
  linarith

end ErdosGyarfas
