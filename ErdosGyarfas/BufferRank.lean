import ErdosGyarfas.GraphCore
import ErdosGyarfas.ForestCounts

/-! A forest with exactly one core root in each component preserves the core rank. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The edge partition and one root per tree give equality of the graph and core ranks. -/
theorem rank_eq_of_singly_rooted_forest (hc : G.Connected) (K : G.Subgraph)
    (hKc : K.coe.Connected) (hf : (coreRemainderForest G K).IsAcyclic)
    (hroots : ∀ c : (coreRemainderForest G K).ConnectedComponent,
      ∃! v : V, v ∈ c.supp ∧ v ∈ K.verts) : cycleRank G = cycleRank K.coe := by
  classical
  let F := coreRemainderForest G K
  let root (c : F.ConnectedComponent) := (hroots c).choose
  have hroot (c : F.ConnectedComponent) : root c ∈ c.supp ∧ root c ∈ K.verts :=
    (hroots c).choose_spec.1
  let e : F.ConnectedComponent ≃ K.verts := {
    toFun := fun c => ⟨root c, (hroot c).2⟩
    invFun := fun v => F.connectedComponentMk v.val
    left_inv := fun c => (c.mem_supp_iff _).mp (hroot c).1
    right_inv := fun v => Subtype.ext ((hroots (F.connectedComponentMk v.val)).choose_spec.2
      v.val ⟨by rfl, v.property⟩).symm }
  have hcomponents : Nat.card F.ConnectedComponent = Nat.card K.verts := Nat.card_congr e
  have hforest := forest_edge_component_count F hf
  rw [hcomponents] at hforest
  have hlocal (v : V) : Nat.card (F.neighborSet v) + Nat.card (K.neighborSet v) =
      Nat.card (G.neighborSet v) := by
    change (G.neighborSet v \ K.neighborSet v).ncard + (K.neighborSet v).ncard = (G.neighborSet v).ncard
    rw [Set.ncard_diff (K.neighborSet_subset v), Nat.sub_add_cancel (Set.ncard_le_ncard (K.neighborSet_subset v))]
  have hs : (∑ v : V, Nat.card (F.neighborSet v)) +
      (∑ v : V, Nat.card (K.spanningCoe.neighborSet v)) = ∑ v : V, Nat.card (G.neighborSet v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => hlocal v)
  rw [graph_neighbor_card_sum F, graph_neighbor_card_sum K.spanningCoe, graph_neighbor_card_sum G] at hs
  have hKr := cycleRank_add_card_vertices K.coe hKc
  have hGr := cycleRank_add_card_vertices G hc
  rw [subgraph_edge_card] at hKr
  change 2 * Nat.card F.edgeSet + 2 * Nat.card K.edgeSet = 2 * Nat.card G.edgeSet at hs
  omega

/-- The source's singly rooted forest buffer condition implies equality of core and buffer ranks. -/
theorem coreBuffer_rank_eq_of_forest (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hf : (coreBufferForest G K h).IsAcyclic)
    (hroots : ∀ c : (coreBufferForest G K h).ConnectedComponent,
      ∃! v, v ∈ c.supp ∧ v.val ∈ K.verts) :
    cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe := by
  classical
  let N := coreNeighborhood G K h
  have hKN : K ≤ N := le_coreNeighborhood G K h
  obtain ⟨T, _, hTN, hTv, hTc, _, _⟩ := exists_coreNeighborhood_extension G K hKc h
  have hNc : N.coe.Connected := ((Subgraph.Connected.mk hTc).mono hTN hTv).coe
  let J := K.comap N.hom
  let e : J.coe ≃g K.coe := subgraphComapInclusionIso N K hKN
  have hJc : J.coe.Connected := e.connected_iff.mpr hKc
  have hF : coreRemainderForest N.coe J = coreBufferForest G K h := by
    ext u v
    change (N.Adj u.val v.val ∧ ¬ (N.Adj u.val v.val ∧ K.Adj u.val v.val)) ↔
      (N.Adj u.val v.val ∧ ¬ K.Adj u.val v.val)
    tauto
  calc
    _ = cycleRank J.coe := rank_eq_of_singly_rooted_forest N.coe hNc J hJc
      (by rw [hF]; exact hf) (by rw [hF]; exact hroots)
    _ = _ := cycleRank_iso e

end ErdosGyarfas
