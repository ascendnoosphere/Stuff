import ErdosGyarfas.Rank
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Finite forest edge counts, including disconnected forests and isolated vertices. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Summing the tree identity over components gives the exact forest edge count. -/
theorem forest_edge_component_count (hG : G.IsAcyclic) :
    Nat.card G.edgeSet + Nat.card G.ConnectedComponent = Nat.card V := by
  classical
  have hdegree (c : G.ConnectedComponent) (v : c.supp) :
      (G.induce c.supp).degree v = G.degree v.val :=
    degree_induce_of_neighborSet_subset (fun w hw => (c.mem_supp_congr_adj hw).mp v.property)
  have hlocal (c : G.ConnectedComponent) : (∑ v : c.supp, G.degree v.val) + 2 =
      2 * Nat.card c.supp := by
    rw [Nat.card_eq_fintype_card]
    have ht : (G.induce c.supp).IsTree := by
      refine ⟨c.connected_induce_supp, ?_⟩
      intro v p hp
      exact hG (p.map (Embedding.induce _).toHom) (hp.map Subtype.val_injective)
    have he := ht.card_edgeFinset
    have hd := (G.induce c.supp).sum_degrees_eq_twice_card_edges
    simp only [hdegree] at hd
    omega
  have hsum_degree : (∑ c : G.ConnectedComponent, ∑ v : c.supp, G.degree v.val) =
      ∑ v : V, G.degree v := by
    have he := Fintype.sum_equiv (Equiv.sigmaFiberEquiv G.connectedComponentMk)
      (fun v => G.degree v.2.val) (fun v => G.degree v) (fun _ => rfl)
    calc
      _ = ∑ c : G.ConnectedComponent, ∑ v : {v : V // G.connectedComponentMk v = c},
          G.degree v.val := by
        apply sum_congr rfl
        intro c _
        exact sum_congr (by ext; simp only [mem_univ]) (fun _ _ => rfl)
      _ = _ := by simpa only [Fintype.sum_sigma] using he
  have hsum_card : (∑ c : G.ConnectedComponent, Nat.card c.supp) = Nat.card V := by
    have he := Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
    rw [Fintype.card_sigma] at he
    simpa only [← Nat.card_eq_fintype_card] using he
  have he : (∑ c : G.ConnectedComponent, ((∑ v : c.supp, G.degree v.val) + 2)) =
      ∑ c : G.ConnectedComponent, 2 * Nat.card c.supp :=
    sum_congr rfl (fun c _ => hlocal c)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
    hsum_degree, hsum_card] at he
  have hd := G.sum_degrees_eq_twice_card_edges
  simp only [Nat.card_eq_fintype_card] at he
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← G.edgeFinset_card]
  omega

end ErdosGyarfas
