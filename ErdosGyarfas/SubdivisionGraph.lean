import ErdosGyarfas.KernelCycles
import ErdosGyarfas.CycleCounting

/-! The native sixteen-vertex subdivision of the complete graph on four vertices. -/

namespace ErdosGyarfas.SubdividedK4

open SimpleGraph Finset

abbrev Vertex := Fin 16

def left (i : Fin 6) : Vertex := ![0, 0, 0, 1, 1, 2] i

def right (i : Fin 6) : Vertex := ![1, 2, 3, 2, 3, 3] i

def first (i : Fin 6) : Vertex := ⟨4 + 2 * i.val, by omega⟩

def second (i : Fin 6) : Vertex := ⟨5 + 2 * i.val, by omega⟩

def chainEdges (i : Fin 6) : Finset (Sym2 Vertex) :=
  {s(left i, first i), s(first i, second i), s(second i, right i)}

def chainAdj (i : Fin 6) (u v : Vertex) : Prop := s(u, v) ∈ chainEdges i

instance (i : Fin 6) : DecidableRel (chainAdj i) := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

def graph : SimpleGraph Vertex where
  Adj u v := ∃ i : Fin 6, chainAdj i u v
  symm := by intro u v h; simpa only [chainAdj, Sym2.eq_swap] using h
  loopless := by change ∀ v : Vertex, ¬ ∃ i : Fin 6, chainAdj i v v; decide

instance : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable (∃ i : Fin 6, chainAdj i u v))

def expansion (S : Finset (Fin 6)) : graph.Subgraph where
  verts := {v | ∃ w, ∃ i ∈ S, chainAdj i v w}
  Adj u v := ∃ i ∈ S, chainAdj i u v
  adj_sub := fun ⟨i, _, hi⟩ => ⟨i, hi⟩
  edge_vert := fun ⟨i, hi, huv⟩ => ⟨_, i, hi, huv⟩
  symm := by intro u v h; simpa only [chainAdj, Sym2.eq_swap] using h

instance (S : Finset (Fin 6)) : DecidableRel (expansion S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (∃ i ∈ S, _))

instance (S : Finset (Fin 6)) : DecidablePred (· ∈ (expansion S).verts) :=
  fun v => inferInstanceAs (Decidable (∃ w, ∃ i ∈ S, chainAdj i v w))

def selectedDegree (S : Finset (Fin 6)) (v : Vertex) : ℕ :=
  (univ.filter ((expansion S).Adj v)).card

def branchDegree (S : Finset (Fin 6)) (v : Fin 4) : ℕ :=
  (S.filter (fun i => left i = v.castLE (by decide) ∨ right i = v.castLE (by decide))).card

def admissible (S : Finset (Fin 6)) : Prop :=
  S.Nonempty ∧ ∀ v : Fin 4, branchDegree S v = 0 ∨ branchDegree S v = 2

instance (S : Finset (Fin 6)) : Decidable (admissible S) :=
  inferInstanceAs (Decidable (S.Nonempty ∧ ∀ v : Fin 4, branchDegree S v = 0 ∨ branchDegree S v = 2))

/-- Four triangles and three Hamiltonian cycles of the original complete graph. -/
def pattern (k : Fin 7) : Finset (Fin 6) :=
  ![{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {3, 4, 5},
    {0, 2, 3, 5}, {0, 1, 4, 5}, {1, 2, 3, 4}] k

theorem admissible_iff (S : Finset (Fin 6)) :
    admissible S ↔ ∃ k : Fin 7, S = pattern k := by
  revert S
  decide

theorem endpoint_selected : ∀ S : Finset (Fin 6), ∀ i : Fin 6,
    (expansion S).Adj (left i) (first i) ↔ i ∈ S := by decide

theorem expansion_injective : Function.Injective expansion := by
  intro S T he
  ext i
  rw [← endpoint_selected S i, ← endpoint_selected T i, he]

theorem pattern_injective : Function.Injective pattern := by decide

theorem graph_degrees : ∀ v : Vertex,
    graph.degree v = if v.val < 4 then 3 else 2 := by decide

theorem graph_edge_count : graph.edgeFinset.card = 18 := by decide

theorem graph_vertex_count : Fintype.card Vertex = 16 := rfl

theorem chain_adj : ∀ i : Fin 6,
    graph.Adj (left i) (first i) ∧ graph.Adj (first i) (second i) ∧
      graph.Adj (second i) (right i) := by decide

theorem internal_degrees : ∀ i : Fin 6,
    graph.degree (first i) = 2 ∧ graph.degree (second i) = 2 := by decide

theorem chainAdj_iff : ∀ i : Fin 6, ∀ u v : Vertex,
    chainAdj i u v ↔
      (u = left i ∧ v = first i) ∨ (u = first i ∧ v = left i) ∨
      (u = first i ∧ v = second i) ∨ (u = second i ∧ v = first i) ∨
      (u = second i ∧ v = right i) ∨ (u = right i ∧ v = second i) := by decide

theorem expansion_edge_count (S : Finset (Fin 6)) :
    Nat.card (expansion S).edgeSet = 3 * S.card := by
  classical
  have he : (expansion S).edgeSet = (S.biUnion chainEdges : Set (Sym2 Vertex)) := by
    ext e
    induction e using Sym2.ind with
    | h u v => simp [Subgraph.mem_edgeSet, expansion, chainAdj]
  rw [he, Set.Nat.card_coe_set_eq, Set.ncard_coe_Finset]
  have hd : ∀ i j : Fin 6, i ≠ j → Disjoint (chainEdges i) (chainEdges j) := by decide
  rw [card_biUnion (fun i _ j _ hij => hd i j hij)]
  have hc : ∀ i : Fin 6, (chainEdges i).card = 3 := by decide
  simp [hc, Nat.mul_comm]


def branchNeighbor (v : Fin 4) (i : Fin 6) : Vertex :=
  if left i = v.castLE (by decide) then first i else second i

theorem selectedDegree_branch (S : Finset (Fin 6)) (v : Fin 4) :
    selectedDegree S (v.castLE (by decide)) = branchDegree S v := by
  have hm : ∀ (v : Fin 4) (i : Fin 6),
      (left i = v.castLE (by decide) ∨ right i = v.castLE (by decide)) →
      chainAdj i (v.castLE (by decide)) (branchNeighbor v i) := by decide
  have hi : ∀ (v : Fin 4) (i j : Fin 6), branchNeighbor v i = branchNeighbor v j → i = j := by decide
  have hs : ∀ (v : Fin 4) (w : Vertex) (i : Fin 6), chainAdj i (v.castLE (by decide)) w →
      (left i = v.castLE (by decide) ∨ right i = v.castLE (by decide)) ∧ w = branchNeighbor v i := by decide
  symm
  apply card_bij (fun i _ => branchNeighbor v i)
  · intro i hiS
    obtain ⟨hiS, hiV⟩ := mem_filter.mp hiS
    exact mem_filter.mpr ⟨mem_univ _, i, hiS, hm v i hiV⟩
  · intro i _ j _ he
    exact hi v i j he
  · intro w hw
    obtain ⟨i, hiS, hiw⟩ := (mem_filter.mp hw).2
    exact ⟨i, mem_filter.mpr ⟨hiS, (hs v w i hiw).1⟩, (hs v w i hiw).2.symm⟩

end ErdosGyarfas.SubdividedK4
