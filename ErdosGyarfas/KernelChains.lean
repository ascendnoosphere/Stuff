import ErdosGyarfas.GraphCore

/-! Maximal degree-two chains as path components of a graph on darts. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Reversal crosses an edge. A turn joins its two darts at a degree-two vertex. -/
def kernelChainGraph : SimpleGraph G.Dart where
  Adj d e := e = d.symm ∨ (d.fst = e.fst ∧ d ≠ e ∧ G.degree d.fst = 2)
  symm := by
    intro d e h
    rcases h with rfl | ⟨hf, hne, hd⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨hf.symm, hne.symm, hf ▸ hd⟩
  loopless := by
    intro d h
    rcases h with h | ⟨_, h, _⟩
    · exact d.symm_ne h.symm
    · exact h rfl

noncomputable def outgoingDarts (v : V) : Finset G.Dart := univ.filter fun d => d.fst = v

theorem card_outgoingDarts (v : V) : (outgoingDarts G v).card = G.degree v := by
  classical
  let e : {d : G.Dart // d.fst = v} ≃ G.neighborSet v := {
    toFun := fun d => ⟨d.val.snd, Eq.mp (congrArg (fun u : V => G.Adj u d.val.snd) d.property) d.val.adj⟩
    invFun := fun w => ⟨⟨(v, w.val), w.property⟩, rfl⟩
    left_inv := by rintro ⟨d, hd⟩; apply Subtype.ext; apply Dart.ext; exact Prod.ext hd.symm rfl
    right_inv := fun _ => rfl }
  rw [outgoingDarts, ← Fintype.card_subtype, Fintype.card_congr e, card_neighborSet_eq_degree]

theorem kernelChainGraph_degree_two (d : G.Dart) (hd : G.degree d.fst = 2) :
    (kernelChainGraph G).degree d = 2 := by
  classical
  have he : (kernelChainGraph G).neighborFinset d =
      insert d.symm ((outgoingDarts G d.fst).erase d) := by
    ext e
    simp only [mem_neighborFinset, kernelChainGraph, mem_insert, mem_erase, outgoingDarts,
      mem_filter, mem_univ, true_and]
    aesop
  have hnot : d.symm ∉ (outgoingDarts G d.fst).erase d := by
    simp only [mem_erase, outgoingDarts, mem_filter, mem_univ, true_and]
    exact fun h => d.snd_ne_fst h.2
  have hmem : d ∈ outgoingDarts G d.fst := by simp [outgoingDarts]
  rw [← card_neighborFinset_eq_degree, he, card_insert_of_not_mem hnot,
    card_erase_of_mem hmem, card_outgoingDarts, hd]

theorem kernelChainGraph_degree_branch (d : G.Dart) (hd : G.degree d.fst ≠ 2) :
    (kernelChainGraph G).degree d = 1 := by
  classical
  have he : (kernelChainGraph G).neighborFinset d = {d.symm} := by
    ext e
    simp [kernelChainGraph, hd]
  rw [← card_neighborFinset_eq_degree, he, card_singleton]

/-- Connectedness rules out a separate component made only of degree-two vertices. -/
theorem kernelChainGraph_reachable_branch (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (d : G.Dart) :
    ∃ e : G.Dart, (kernelChainGraph G).Reachable d e ∧ G.degree e.fst = 3 := by
  classical
  by_contra! hn
  have htwo (e : G.Dart) (he : (kernelChainGraph G).Reachable d e) : G.degree e.fst = 2 :=
    (hd e.fst).resolve_right (hn e he)
  have along : ∀ {u v : V} (p : G.Walk u v) (e : G.Dart), e.fst = u →
      (kernelChainGraph G).Reachable d e →
        ∃ f : G.Dart, f.fst = v ∧ (kernelChainGraph G).Reachable d f := by
    intro u v p
    induction p with
    | nil => intro e he hr; exact ⟨e, he, hr⟩
    | @cons u v w huv p ih =>
      intro e he hr
      let f : G.Dart := ⟨(u, v), huv⟩
      have hef : (kernelChainGraph G).Reachable e f := by
        by_cases hef : e = f
        · subst e; exact Reachable.refl _
        · exact (show (kernelChainGraph G).Adj e f from Or.inr ⟨he, hef, htwo e hr⟩).reachable
      have hff : (kernelChainGraph G).Adj f f.symm := Or.inl rfl
      exact ih f.symm rfl (hr.trans (hef.trans hff.reachable))
  obtain ⟨v, hv⟩ := hb
  obtain ⟨p⟩ := hc d.fst v
  obtain ⟨e, he, hr⟩ := along p d rfl (Reachable.refl _)
  exact hn e hr (he ▸ hv)

/-- A cycle in a graph of maximum degree two cannot reach a vertex of degree one. -/
theorem isAcyclic_of_reachable_degree_one {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hmax : ∀ v, H.degree v ≤ 2)
    (hleaf : ∀ v, ∃ w, H.Reachable v w ∧ H.degree w = 1) : H.IsAcyclic := by
  classical
  intro v p hp
  have hfull (a : W) (ha : a ∈ p.toSubgraph.verts) :
      p.toSubgraph.neighborSet a = H.neighborSet a := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset a)
    change Nat.card (H.neighborSet a) ≤ Nat.card (p.toSubgraph.neighborSet a)
    rw [cycle_subgraph_neighbor_card H p hp a ha]
    simpa only [Set.ncard, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hmax a
  have along : ∀ {a b : W} (q : H.Walk a b), a ∈ p.toSubgraph.verts →
      b ∈ p.toSubgraph.verts := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      have hmem : b ∈ p.toSubgraph.neighborSet a := by rw [hfull a ha]; exact hab
      exact ih (p.toSubgraph.edge_vert hmem.symm)
  obtain ⟨w, ⟨q⟩, hw⟩ := hleaf v
  have hwp : w ∈ p.toSubgraph.verts := along q (by simp)
  have he := congrArg Set.ncard (hfull w hwp)
  change Nat.card (p.toSubgraph.neighborSet w) = Nat.card (H.neighborSet w) at he
  rw [cycle_subgraph_neighbor_card H p hp w hwp] at he
  have hwcard : Nat.card (H.neighborSet w) = 1 := by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hw
  omega

theorem kernelChainGraph_isAcyclic (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3) :
    (kernelChainGraph G).IsAcyclic := by
  classical
  apply isAcyclic_of_reachable_degree_one
  · intro d
    by_cases h : G.degree d.fst = 2
    · rw [kernelChainGraph_degree_two G d h]
    · rw [kernelChainGraph_degree_branch G d h]; omega
  · intro d
    obtain ⟨e, he, hb⟩ := kernelChainGraph_reachable_branch G hc hd hb d
    exact ⟨e, he, kernelChainGraph_degree_branch G e (by omega)⟩

/-- A component is a path, with exactly two branch darts as its endpoints. -/
theorem kernelChainGraph_two_ends (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (c : (kernelChainGraph G).ConnectedComponent) :
    Nat.card {d : c.supp // G.degree d.val.fst = 3} = 2 := by
  classical
  let H := (kernelChainGraph G).induce c.supp
  have hdeg (d : c.supp) : H.degree d = (kernelChainGraph G).degree d.val :=
    degree_induce_of_neighborSet_subset (fun e he => (c.mem_supp_congr_adj he).mp d.property)
  have htree : H.IsTree := by
    refine ⟨c.connected_induce_supp, ?_⟩
    intro d p hp
    exact kernelChainGraph_isAcyclic G hc hd hb (p.map (Embedding.induce _).toHom)
      (hp.map Subtype.val_injective)
  have hsum : (∑ d : c.supp, H.degree d) +
      Fintype.card {d : c.supp // G.degree d.val.fst = 3} = 2 * Fintype.card c.supp := by
    calc
      _ = ∑ d : c.supp, (H.degree d + if G.degree d.val.fst = 3 then 1 else 0) := by
        simp [sum_add_distrib, Fintype.card_subtype]
      _ = ∑ _ : c.supp, 2 := by
        apply sum_congr rfl
        intro d _
        rw [hdeg]
        rcases hd d.val.fst with htwo | hthree
        · rw [kernelChainGraph_degree_two G d.val htwo]
          simp [htwo]
        · rw [kernelChainGraph_degree_branch G d.val (by omega)]
          simp [hthree]
      _ = _ := by simp [Nat.mul_comm]
  have hs := H.sum_degrees_eq_twice_card_edges
  have ht := htree.card_edgeFinset
  rw [Nat.card_eq_fintype_card]
  omega

end ErdosGyarfas
