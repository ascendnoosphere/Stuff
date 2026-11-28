import ErdosGyarfas.WeightedKernel
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! Expansion of selected kernel edges and saturation of simple cycles along entire chains. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem kernelEdgeLabel_symm {u v : V} (h : G.Adj u v) :
    kernelEdgeLabel G ⟨s(u, v), h⟩ = kernelEdgeLabel G ⟨s(v, u), h.symm⟩ := by
  congr 1
  exact Subtype.ext (Sym2.eq_swap)

def kernelExpansion (S : Finset (KernelEdge G)) : G.Subgraph where
  verts := {v | ∃ w, ∃ h : G.Adj v w, kernelEdgeLabel G ⟨s(v, w), h⟩ ∈ S}
  Adj u v := ∃ h : G.Adj u v, kernelEdgeLabel G ⟨s(u, v), h⟩ ∈ S
  adj_sub := fun h => h.choose
  edge_vert := fun ⟨h, hm⟩ => ⟨_, h, hm⟩
  symm := by
    rintro u v ⟨h, hm⟩
    exact ⟨h.symm, (kernelEdgeLabel_symm G h) ▸ hm⟩

@[simp] theorem kernelExpansion_dart (S : Finset (KernelEdge G)) (d : G.Dart) :
    (kernelExpansion G S).Adj d.fst d.snd ↔ (kernelChainGraph G).connectedComponentMk d ∈ S := by
  change (∃ h : G.Adj d.fst d.snd, kernelEdgeLabel G ⟨s(d.fst, d.snd), h⟩ ∈ S) ↔ _
  simp only [show s(d.fst, d.snd) = d.edge from rfl, kernelEdgeLabel_dart]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨d.adj, h⟩⟩

@[simp] theorem kernelExpansion_edge (S : Finset (KernelEdge G)) (e : G.edgeSet) :
    e.val ∈ (kernelExpansion G S).edgeSet ↔ kernelEdgeLabel G e ∈ S := by
  obtain ⟨d, hd⟩ := exists_dart_of_edge G e
  have he : e = ⟨d.edge, d.edge_mem⟩ := Subtype.ext hd.symm
  subst e
  change (kernelExpansion G S).Adj d.fst d.snd ↔ _
  rw [kernelExpansion_dart, kernelEdgeLabel_dart]

theorem kernelExpansion_injective : Function.Injective (kernelExpansion G) := by
  intro S T hST
  ext c
  have hlabel : kernelEdgeLabel G ⟨c.out.edge, c.out.edge_mem⟩ = c := by
    rw [kernelEdgeLabel_dart]; exact c.out_eq
  rw [← hlabel, ← kernelExpansion_edge G S ⟨c.out.edge, c.out.edge_mem⟩,
    ← kernelExpansion_edge G T ⟨c.out.edge, c.out.edge_mem⟩, hST]

theorem kernelExpansion_edge_card (S : Finset (KernelEdge G)) :
    Nat.card (kernelExpansion G S).edgeSet = ∑ c ∈ S, kernelLength G c := by
  classical
  let e : (kernelExpansion G S).edgeSet ≃
      {e : G.edgeSet // kernelEdgeLabel G e ∈ S} := {
    toFun := fun e => ⟨⟨e.val, (kernelExpansion G S).edgeSet_subset e.property⟩,
      (kernelExpansion_edge G S _).mp e.property⟩
    invFun := fun e => ⟨e.val.val, (kernelExpansion_edge G S e.val).mpr e.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hf := card_eq_sum_card_fiberwise (s := univ.filter fun e : G.edgeSet => kernelEdgeLabel G e ∈ S)
    (t := S) (f := kernelEdgeLabel G) (by intro e he; exact (mem_filter.mp he).2)
  rw [hf]
  apply sum_congr rfl
  intro c hc
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩

/-- A degree-two chain cannot leave a simple cycle after it enters that cycle. -/
theorem cycle_dart_closed_along_chain {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (a b : G.Dart) (ha : a.edge ∈ p.toSubgraph.edgeSet)
    (hab : (kernelChainGraph G).Reachable a b) : b.edge ∈ p.toSubgraph.edgeSet := by
  classical
  have step (a b : G.Dart) (ha : a.edge ∈ p.toSubgraph.edgeSet)
      (hab : (kernelChainGraph G).Adj a b) : b.edge ∈ p.toSubgraph.edgeSet := by
    rcases hab with rfl | ⟨hf, _, htwo⟩
    · simpa using ha
    · have hva : a.fst ∈ p.toSubgraph.verts := p.toSubgraph.edge_vert ha
      have heq : p.toSubgraph.neighborSet a.fst = G.neighborSet a.fst := by
        apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
        change Nat.card (G.neighborSet a.fst) ≤ Nat.card (p.toSubgraph.neighborSet a.fst)
        rw [cycle_subgraph_neighbor_card G p hp _ hva,
          Nat.card_eq_fintype_card, card_neighborSet_eq_degree, htwo]
      have hb : p.toSubgraph.Adj a.fst b.snd := by
        change b.snd ∈ p.toSubgraph.neighborSet a.fst
        rw [heq]
        exact Eq.mp (congrArg (fun w : V => G.Adj w b.snd) hf.symm) b.adj
      change p.toSubgraph.Adj b.fst b.snd
      exact Eq.mp (congrArg (fun w : V => p.toSubgraph.Adj w b.snd) hf) hb
  obtain ⟨q⟩ := hab
  induction q with
  | nil => exact ha
  | @cons a c b hac q ih => exact ih (step a c ha hac)

noncomputable def cycleKernelEdges {v : V} (p : G.Walk v v) : Finset (KernelEdge G) :=
  (univ.filter fun e : G.edgeSet => e.val ∈ p.toSubgraph.edgeSet).image (kernelEdgeLabel G)

/-- Suppression and expansion preserve the original edge set of every simple cycle. -/
theorem cycle_kernelExpansion_edges {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    (kernelExpansion G (cycleKernelEdges G p)).edgeSet = p.toSubgraph.edgeSet := by
  classical
  apply Set.ext
  intro e
  by_cases he : e ∈ G.edgeSet
  · rw [kernelExpansion_edge G _ ⟨e, he⟩]
    simp only [cycleKernelEdges, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, hlabel⟩
      obtain ⟨a, ha⟩ := exists_dart_of_edge G f
      obtain ⟨b, hb⟩ := exists_dart_of_edge G ⟨e, he⟩
      have hcomp : (kernelChainGraph G).connectedComponentMk a =
          (kernelChainGraph G).connectedComponentMk b := by
        have hfa : f = ⟨a.edge, a.edge_mem⟩ := Subtype.ext ha.symm
        have heb : (⟨e, he⟩ : G.edgeSet) = ⟨b.edge, b.edge_mem⟩ := Subtype.ext hb.symm
        rw [hfa, heb, kernelEdgeLabel_dart, kernelEdgeLabel_dart] at hlabel
        exact hlabel
      change b.edge = e at hb
      rw [← hb]
      exact cycle_dart_closed_along_chain G p hp a b (ha.symm ▸ hf) (ConnectedComponent.exact hcomp)
    · intro hpedge
      exact ⟨⟨e, he⟩, hpedge, rfl⟩
  · exact iff_of_false (fun h => he ((kernelExpansion G _).edgeSet_subset h))
      (fun h => he (p.toSubgraph.edgeSet_subset h))

theorem cycle_kernelExpansion {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    kernelExpansion G (cycleKernelEdges G p) = p.toSubgraph := by
  classical
  have he := cycle_kernelExpansion_edges G p hp
  apply le_antisymm
  · apply subgraph_le_of_edgeSet_subset G _ _ _ he.le
    intro w hw
    obtain ⟨z, hwz, hz⟩ := hw
    change 0 < ((kernelExpansion G (cycleKernelEdges G p)).neighborSet w).ncard
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hwz, hz⟩
  · apply subgraph_le_of_edgeSet_subset G _ _ _ he.symm.le
    intro w hw
    rw [cycle_subgraph_neighbor_card G p hp w hw]
    norm_num

theorem cycle_kernelLength {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    ∑ c ∈ cycleKernelEdges G p, kernelLength G c = p.length := by
  rw [← kernelExpansion_edge_card, cycle_kernelExpansion_edges G p hp,
    trail_subgraph_edge_card G p hp.isTrail]

end ErdosGyarfas
