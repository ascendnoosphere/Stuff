import ErdosGyarfas.CoreEnergy
import ErdosGyarfas.TreeTransfer

/-! Coercivity and squared-norm bounds for the matrices in the tree-layer recurrence. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix

variable {V : Type*} [Fintype V]

theorem vector_sq_le_of_dot_lower (c : ℝ) (hc : 0 < c) (x y : V → ℝ)
    (hlower : (1 / c) * (∑ v, x v ^ 2) ≤ x ⬝ᵥ y) :
    (∑ v, x v ^ 2) ≤ c ^ 2 * ∑ v, y v ^ 2 := by
  let S := ∑ v, x v ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hdot : 0 ≤ x ⬝ᵥ y := (mul_nonneg (by positivity) hS).trans hlower
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) x y
  change (x ⬝ᵥ y) ^ 2 ≤ S * ∑ v, y v ^ 2 at hcs
  have hce : S ≤ c * (x ⬝ᵥ y) := by
    change (1 / c) * S ≤ x ⬝ᵥ y at hlower
    rw [one_div, ← div_eq_inv_mul] at hlower
    exact (div_le_iff₀ hc).mp hlower |>.trans_eq (mul_comm _ _)
  have hsquare := pow_le_pow_left₀ hS hce 2
  have hmult := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
  change S ≤ c ^ 2 * ∑ v, y v ^ 2
  by_cases hz : S = 0
  · rw [hz]
    positivity
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hz)
    have hb : S * S ≤ S * (c ^ 2 * ∑ v, y v ^ 2) := by
      calc
        _ = S ^ 2 := by ring
        _ ≤ (c * (x ⬝ᵥ y)) ^ 2 := hsquare
        _ = c ^ 2 * (x ⬝ᵥ y) ^ 2 := mul_pow _ _ _
        _ ≤ _ := by convert hmult using 1; ring
    exact (mul_le_mul_left hpos).mp hb

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def treeShellMatrix (a r ε : ℝ) : Matrix V V ℝ :=
  diagonal (fun v => a - r * (3 - (G.degree v : ℝ))) - ε • G.adjMatrix ℝ

theorem treeShellMatrix_mulVec_apply (a r ε : ℝ) (x : V → ℝ) (v : V) :
    (treeShellMatrix G a r ε *ᵥ x) v =
      (a - r * (3 - (G.degree v : ℝ))) * x v - ε * (G.adjMatrix ℝ *ᵥ x) v := by
  simp only [treeShellMatrix, sub_mulVec, mulVec_diagonal, smul_mulVec_assoc,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

theorem treeShellMatrix_diagonal_comparison (β a r : ℝ) (ha : a = β + 2 / β) (hr : r ≤ 1 / β)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (x : V → ℝ) :
    x ⬝ᵥ (diagonal (fun v => β + ((G.degree v : ℝ) - 1) / β) *ᵥ x) ≤
      x ⬝ᵥ (diagonal (fun v => a - r * (3 - (G.degree v : ℝ))) *ᵥ x) := by
  simp only [dotProduct, mulVec_diagonal]
  apply sum_le_sum
  intro v _
  have hdeg : (0 : ℝ) ≤ 3 - G.degree v := by
    rcases hd v with hv | hv <;> rw [hv] <;> norm_num
  have hcoef : a - r * (3 - (G.degree v : ℝ)) - (β + ((G.degree v : ℝ) - 1) / β) =
      (3 - (G.degree v : ℝ)) * (1 / β - r) := by rw [ha]; ring
  have hh := mul_nonneg hdeg (sub_nonneg.mpr hr)
  have hle : β + ((G.degree v : ℝ) - 1) / β ≤ a - r * (3 - (G.degree v : ℝ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (x v))
  nlinarith only [hmul]

/-- Both signs of the core adjacency term have the same quantitative lower bound. -/
theorem treeShellMatrix_coercive (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hrank : cycleRank G ≤ R) (β a r ε : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β)
    (ha : a = β + 2 / β) (hr : r ≤ 1 / β) (hε : ε = 1 ∨ ε = -1) (x : V → ℝ) :
    (1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) * (∑ v, x v ^ 2) ≤
      x ⬝ᵥ (treeShellMatrix G a r ε *ᵥ x) := by
  have hdiag := treeShellMatrix_diagonal_comparison G β a r ha hr hd x
  rcases hε with rfl | rfl
  · have he := coreMatrix_coercive G hc hd hz R hR hrank β hβ x
    rw [coreMatrix, sub_mulVec, dotProduct_sub] at he
    rw [treeShellMatrix, one_smul, sub_mulVec, dotProduct_sub]
    exact he.trans (sub_le_sub_right hdiag _)
  · have he := coreMatrix_plusAdj_coercive G hc hd hz R hR hrank β hβ x
    rw [add_mulVec, dotProduct_add] at he
    rw [treeShellMatrix, neg_one_smul, sub_neg_eq_add, add_mulVec, dotProduct_add]
    exact he.trans (add_le_add_right hdiag _)

theorem treeShellMatrix_sq_lower (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hrank : cycleRank G ≤ R) (β a r ε : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β)
    (ha : a = β + 2 / β) (hr : r ≤ 1 / β) (hε : ε = 1 ∨ ε = -1) (x : V → ℝ) :
    (∑ v, x v ^ 2) ≤ (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 *
      ∑ v, (treeShellMatrix G a r ε *ᵥ x) v ^ 2 := by
  have hRp : (0 : ℝ) < (R - 1 : ℕ) := by exact_mod_cast (show 0 < R - 1 by omega)
  apply vector_sq_le_of_dot_lower (16 * ((R - 1 : ℕ) : ℝ) ^ 2) (by positivity)
  exact treeShellMatrix_coercive G hc hd hz R hR hrank β a r ε hβ ha hr hε x

end ErdosGyarfas
