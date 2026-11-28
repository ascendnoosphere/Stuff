import ErdosGyarfas.CoreFamilies

/-! Induced neighborhoods of cores, with distance expressed by native graph walks. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def coreNeighborhood (K : G.Subgraph) (h : ℕ) : G.Subgraph :=
  (⊤ : G.Subgraph).induce {v | ∃ u ∈ K.verts, ∃ p : G.Walk u v, p.length ≤ h}

omit [Fintype V] in
theorem le_coreNeighborhood (K : G.Subgraph) (h : ℕ) : K ≤ coreNeighborhood G K h := by
  have hverts : K.verts ⊆ (coreNeighborhood G K h).verts :=
    fun u hu => ⟨u, hu, Walk.nil, Nat.zero_le h⟩
  exact ⟨hverts, fun _ _ huv => ⟨hverts (K.edge_vert huv), hverts (K.edge_vert huv.symm), K.adj_sub huv⟩⟩

omit [Fintype V] in
theorem coreNeighborhood_disjoint_of_separated (A B : G.Subgraph) (h : ℕ)
    (hsep : ∀ u ∈ A.verts, ∀ v ∈ B.verts, ∀ p : G.Walk u v, 2 * h < p.length) :
    Disjoint (coreNeighborhood G A h).verts (coreNeighborhood G B h).verts := by
  apply Set.disjoint_left.mpr
  rintro w ⟨u, hu, p, hp⟩ ⟨v, hv, q, hq⟩
  have hlen := hsep u hu v hv (p.append q.reverse)
  rw [Walk.length_append, Walk.length_reverse] at hlen
  omega

/-- Maximal families have disjoint radius-`h` neighborhoods and proper cores. -/
theorem exists_separated_proper_coreFamily [DecidableRel G.Adj] (hc : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (h R : ℕ) (hR : 1 ≤ R)
    (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ (4 * R - 1) * (2 * h + 1)) :
    ∃ F : Finset G.Subgraph, CoreFamilyInvariant G h R F ∧
      (∀ F' : Finset G.Subgraph, CoreFamilyInvariant G h R F' →
        Nat.card (coreFamilyUnion G F').edgeSet ≤ Nat.card (coreFamilyUnion G F).edgeSet) ∧
      (∀ K ∈ F, (∀ v ∈ K.verts, Nat.card (K.neighborSet v) = 2 ∨ Nat.card (K.neighborSet v) = 3) ∧
        ∃ v ∈ K.verts, Nat.card (K.neighborSet v) = 2) ∧
      (F : Set G.Subgraph).Pairwise (fun A B =>
        Disjoint (coreNeighborhood G A h).verts (coreNeighborhood G B h).verts) := by
  obtain ⟨F, hF, hmax, hsep⟩ := exists_separated_maximal_coreFamily G h R hR hno
  refine ⟨F, hF, hmax, ?_, ?_⟩
  · intro K hK
    obtain ⟨hKc, _, hKR, _, hmin⟩ := hF.2.1 K hK
    exact ⟨subgraph_degrees_two_or_three G h3 K hmin,
      subgraph_has_degree_two G hc h3 K hKc hmin R horder hKR⟩
  · intro A hA B hB hAB
    exact coreNeighborhood_disjoint_of_separated G A B h (hsep A hA B hB hAB)

end ErdosGyarfas
