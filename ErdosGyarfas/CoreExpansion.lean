import ErdosGyarfas.CoreNeighborhood
import ErdosGyarfas.RootedForest

/-! Short rank-increasing expansions of a core inside its induced neighborhood. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem exists_coreNeighborhood_extension (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ) :
    ∃ T : G.Subgraph, K ≤ T ∧ T ≤ coreNeighborhood G K h ∧
      T.verts = (coreNeighborhood G K h).verts ∧ T.coe.Connected ∧ cycleRank T.coe = cycleRank K.coe ∧
      ∀ v ∈ T.verts, ∃ u ∈ K.verts, ∃ p : G.Walk v u,
        p.IsPath ∧ p.length ≤ h ∧ p.toSubgraph ≤ T := by
  classical
  let N := coreNeighborhood G K h
  have hstep : ∀ v ∈ N.verts, v ∉ K.verts →
      ∃ w ∈ N.verts, G.Adj v w ∧ coreDistance G K w + 1 = coreDistance G K v :=
    fun v hv hvK => coreDistance_predecessor G K h hv hvK
  obtain ⟨parent, T, hKT, hTv, hTc, hTr, _, _, _, hpaths⟩ := exists_rooted_level_extension G K hKc
    N.verts (le_coreNeighborhood G K h).1 (coreDistance G K) (fun _ hv => coreDistance_zero_of_mem G K hv) hstep
  have hTN : T ≤ N := ⟨hTv.le, fun _ _ hadj =>
    ⟨hTv.le (T.edge_vert hadj), hTv.le (T.edge_vert hadj.symm), T.adj_sub hadj⟩⟩
  refine ⟨T, hKT, hTN, hTv, hTc, hTr, ?_⟩
  intro v hv
  have hvN := hTv.le hv
  obtain ⟨u, hu, p, hlen, hpT⟩ := hpaths v hvN
  have hmin : p.length ≤ p.bypass.length := by
    rw [hlen]
    simpa only [Walk.length_reverse] using coreDistance_le_walk G K hu p.bypass.reverse
  have hbp := p.bypass_eq_self_of_length_le hmin
  have hp : p.IsPath := by simpa only [hbp] using p.bypass_isPath
  obtain ⟨r, hr, q, hq⟩ := hvN
  have hle := (coreDistance_le_walk G K hr q).trans hq
  exact ⟨u, hu, p, hp, hlen.trans_le hle, hpT⟩

/-- A new edge with both endpoints in a connected subgraph increases rank by exactly one. -/
theorem subgraph_add_internal_edge (S : G.Subgraph) (hc : S.coe.Connected)
    {u v : V} (hu : u ∈ S.verts) (hv : v ∈ S.verts) (h : G.Adj u v) (hnew : ¬ S.Adj u v) :
    (S ⊔ G.subgraphOfAdj h).coe.Connected ∧ (S ⊔ G.subgraphOfAdj h).verts = S.verts ∧
      Nat.card (S ⊔ G.subgraphOfAdj h).edgeSet = Nat.card S.edgeSet + 1 ∧
      cycleRank (S ⊔ G.subgraphOfAdj h).coe = cycleRank S.coe + 1 := by
  classical
  have hverts : (S ⊔ G.subgraphOfAdj h).verts = S.verts := by
    change S.verts ∪ {u, v} = S.verts
    exact Set.union_eq_left.mpr (by simp only [Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨hu, hv⟩)
  have hconn : (S ⊔ G.subgraphOfAdj h).coe.Connected :=
    ((Subgraph.Connected.mk hc).mono le_sup_left hverts.symm).coe
  have he : Nat.card (S ⊔ G.subgraphOfAdj h).edgeSet = Nat.card S.edgeSet + 1 := by
    change (S ⊔ G.subgraphOfAdj h).edgeSet.ncard = S.edgeSet.ncard + 1
    rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton]
    exact Set.ncard_insert_of_not_mem (show s(u, v) ∉ S.edgeSet from hnew)
  refine ⟨hconn, hverts, he, ?_⟩
  have hS := cycleRank_add_card_vertices S.coe hc
  have hM := cycleRank_add_card_vertices (S ⊔ G.subgraphOfAdj h).coe hconn
  rw [subgraph_edge_card] at hS
  rw [subgraph_edge_card, he] at hM
  have hvcard : Nat.card (S ⊔ G.subgraphOfAdj h).verts = Nat.card S.verts := congrArg (fun s : Set V => Nat.card s) hverts
  rw [hvcard] at hM
  omega

theorem path_endpoint_two_neighbors (K T M : G.Subgraph)
    {u v z : V} (hz : z ∈ K.verts) (p : G.Walk u z) (hpT : p.toSubgraph ≤ T)
    (hpM : p.toSubgraph ≤ M) (hu : u ∉ K.verts) (huv : M.Adj u v) (hnew : ¬ T.Adj u v) :
    2 ≤ Nat.card (M.neighborSet u) := by
  classical
  have hn : ¬ p.Nil := by
    intro hnil
    have he : u = z := hnil.eq
    exact hu (he.symm ▸ hz)
  have hadj : p.toSubgraph.Adj u p.snd := p.toSubgraph_adj_snd hn
  have hne : p.snd ≠ v := by
    intro he
    exact hnew (he ▸ hpT.2 hadj)
  have hs : {p.snd, v} ⊆ M.neighborSet u := by
    intro w hw
    rcases hw with rfl | hw
    · exact hpM.2 hadj
    · have he : w = v := hw
      subst w
      exact huv
  have hh := Set.ncard_le_ncard hs
  rw [Set.ncard_pair hne] at hh
  exact hh

/-- An extra neighborhood edge and two short root paths give one new unit of rank. -/
theorem exists_short_core_expansion (K : G.Subgraph) (hKc : K.coe.Connected)
    (hmin : ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v)) (h : ℕ)
    (hlarge : cycleRank K.coe < cycleRank (coreNeighborhood G K h).coe) :
    ∃ M : G.Subgraph, K ≤ M ∧ M ≤ coreNeighborhood G K h ∧ M.coe.Connected ∧
      cycleRank M.coe = cycleRank K.coe + 1 ∧ Nat.card M.edgeSet ≤ Nat.card K.edgeSet + (2 * h + 1) ∧
      ∀ v ∈ M.verts, 2 ≤ Nat.card (M.neighborSet v) := by
  classical
  let N := coreNeighborhood G K h
  obtain ⟨T, hKT, hTN, hTv, hTc, hTr, hpaths⟩ := exists_coreNeighborhood_extension G K hKc h
  have hnew : ∃ u v, N.Adj u v ∧ ¬ T.Adj u v := by
    by_contra hn
    push_neg at hn
    have hNT : N ≤ T := ⟨hTv.symm.le, fun u v hadj => hn u v hadj⟩
    have heq : N = T := le_antisymm hNT hTN
    change cycleRank K.coe < cycleRank N.coe at hlarge
    rw [heq, hTr] at hlarge
    omega
  obtain ⟨u, v, huvN, huvT⟩ := hnew
  obtain ⟨a, ha, p, hp, hplen, hpT⟩ := hpaths u (hTv.symm.le (N.edge_vert huvN))
  obtain ⟨b, hb, q, hq, hqlen, hqT⟩ := hpaths v (hTv.symm.le (N.edge_vert huvN.symm))
  let S := K ⊔ p.toSubgraph ⊔ q.toSubgraph
  have hKS : K ≤ S := le_sup_of_le_left le_sup_left
  have hpS : p.toSubgraph ≤ S := le_sup_of_le_left le_sup_right
  have hqS : q.toSubgraph ≤ S := le_sup_right
  have hST : S ≤ T := sup_le (sup_le hKT hpT) hqT
  have hKpc : (K ⊔ p.toSubgraph).Connected := (Subgraph.Connected.mk hKc).sup p.toSubgraph_connected
    ⟨a, ha, p.end_mem_verts_toSubgraph⟩
  have hSc : S.coe.Connected := (hKpc.sup q.toSubgraph_connected
    ⟨b, Or.inl hb, q.end_mem_verts_toSubgraph⟩).coe
  have hSr : cycleRank S.coe = cycleRank K.coe := by
    have hlo := subgraph_cycleRank_mono G K S hKS hKc hSc
    have hhi := subgraph_cycleRank_mono G S T hST hSc hTc
    omega
  let e := G.subgraphOfAdj (N.adj_sub huvN)
  let M := S ⊔ e
  have hKM : K ≤ M := le_sup_of_le_left hKS
  have hpM : p.toSubgraph ≤ M := le_sup_of_le_left hpS
  have hqM : q.toSubgraph ≤ M := le_sup_of_le_left hqS
  have heM : e ≤ M := le_sup_right
  have huvM : M.Adj u v := heM.2 (by simp [e, subgraphOfAdj_adj])
  obtain ⟨hMc, hMv, hMe, hMr⟩ := subgraph_add_internal_edge G S hSc
    (hpS.1 p.start_mem_verts_toSubgraph) (hqS.1 q.start_mem_verts_toSubgraph) (N.adj_sub huvN)
    (fun hadj => huvT (hST.2 hadj))
  refine ⟨M, hKM, sup_le (hST.trans hTN) (subgraphOfAdj_le_of_adj N huvN), hMc, ?_, ?_, ?_⟩
  · exact hMr.trans (congrArg (· + 1) hSr)
  · have hKp := subgraph_edge_card_sup_le G K p.toSubgraph
    have hKpq := subgraph_edge_card_sup_le G (K ⊔ p.toSubgraph) q.toSubgraph
    have hpe := walk_subgraph_edge_card_le G p
    have hqe := walk_subgraph_edge_card_le G q
    change Nat.card M.edgeSet = Nat.card S.edgeSet + 1 at hMe
    change Nat.card S.edgeSet ≤ Nat.card (K ⊔ p.toSubgraph).edgeSet + Nat.card q.toSubgraph.edgeSet at hKpq
    rw [hMe]
    omega
  · intro w hw
    by_cases hwK : w ∈ K.verts
    · exact (hmin w hwK).trans (Set.ncard_le_ncard (Subgraph.neighborSet_subset_of_subgraph hKM w))
    by_cases hwu : w = u
    · subst w
      exact path_endpoint_two_neighbors G K T M ha p hpT hpM hwK huvM huvT
    by_cases hwv : w = v
    · subst w
      exact path_endpoint_two_neighbors G K T M hb q hqT hqM hwK huvM.symm (fun hh => huvT hh.symm)
    have hwS : w ∈ S.verts := hMv.le hw
    rcases hwS with (hwK' | hwp) | hwq
    · exact (hwK hwK').elim
    · have hwa : w ≠ a := fun he => hwK (he.symm ▸ ha)
      have hd := path_subgraph_internal_degree G p hp w hwp hwu hwa
      exact hd.symm.trans_le (Set.ncard_le_ncard (Subgraph.neighborSet_subset_of_subgraph hpM w))
    · have hwb : w ≠ b := fun he => hwK (he.symm ▸ hb)
      have hd := path_subgraph_internal_degree G q hq w hwq hwv hwb
      exact hd.symm.trans_le (Set.ncard_le_ncard (Subgraph.neighborSet_subset_of_subgraph hqM w))

end ErdosGyarfas
