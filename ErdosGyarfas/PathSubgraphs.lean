import ErdosGyarfas.CoreConstruction

/-! Exact path counts and graph unions meeting at a single vertex. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem exists_walk_lift_to_subgraph (K : G.Subgraph) {u v : V} (p : G.Walk u v) :
    ∀ hp : p.toSubgraph ≤ K, ∃ q : K.coe.Walk
      ⟨u, hp.1 p.start_mem_verts_toSubgraph⟩ ⟨v, hp.1 p.end_mem_verts_toSubgraph⟩, q.map K.hom = p := by
  induction p with
  | nil => intro hp; exact ⟨Walk.nil, rfl⟩
  | @cons u w v huw p ih =>
    intro hp
    have hpK : p.toSubgraph ≤ K := le_sup_right.trans hp
    obtain ⟨q, hq⟩ := ih hpK
    have hKuw : K.Adj u w := hp.2 (Or.inl (by simp [subgraphOfAdj_adj]))
    refine ⟨Walk.cons (show K.coe.Adj ⟨u, hp.1 (Walk.cons huw p).start_mem_verts_toSubgraph⟩
      ⟨w, hpK.1 p.start_mem_verts_toSubgraph⟩ from hKuw) q, ?_⟩
    simp only [Walk.map_cons, hq]

omit [Fintype V] in
theorem path_subgraph_vertex_card {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    Nat.card p.toSubgraph.verts = p.length + 1 := by
  classical
  have hs : p.toSubgraph.verts = (p.support.toFinset : Set V) := by
    ext w
    simp [Walk.mem_verts_toSubgraph]
  change p.toSubgraph.verts.ncard = _
  rw [hs, Set.ncard_coe_Finset, List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]

theorem path_subgraph_isTree {u v : V} (p : G.Walk u v) (hp : p.IsPath) : p.toSubgraph.coe.IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨p.toSubgraph_connected.coe, ?_⟩
  rw [subgraph_edge_card, trail_subgraph_edge_card G p hp.isTrail, path_subgraph_vertex_card G p hp]

theorem path_subgraph_rank {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    cycleRank p.toSubgraph.coe = 0 := by
  classical
  exact cycleRank_tree _ (path_subgraph_isTree G p hp)

omit [Fintype V] in
theorem path_subgraph_internal_degree {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (w : V) (hw : w ∈ p.toSubgraph.verts) (hwu : w ≠ u) (hwv : w ≠ v) :
    Nat.card (p.toSubgraph.neighborSet w) = 2 := by
  have hws := (p.mem_verts_toSubgraph).mp hw
  obtain ⟨i, he, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hws
  have hi0 : i ≠ 0 := by
    intro h
    subst i
    exact hwu (by simpa using he.symm)
  have hil : i < p.length := by
    by_contra h
    have hi : i = p.length := by omega
    subst i
    exact hwv (by simpa using he.symm)
  rw [← he]
  exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil

omit [Fintype V] in
theorem subgraph_edges_disjoint_of_one_vertex (A B : G.Subgraph) (w : V)
    (hV : A.verts ∩ B.verts ⊆ {w}) : Disjoint A.edgeSet B.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e heA heB
  induction e using Sym2.ind with
  | h u v =>
    have hu : u = w := hV ⟨A.edge_vert heA, B.edge_vert heB⟩
    have hv : v = w := hV ⟨A.edge_vert (A.adj_symm heA), B.edge_vert (B.adj_symm heB)⟩
    subst u
    subst v
    exact G.irrefl (A.adj_sub heA)

/-- Joining two connected subgraphs at one vertex adds their ranks. -/
theorem subgraph_join_at_vertex (A B : G.Subgraph) (hAc : A.coe.Connected) (hBc : B.coe.Connected)
    (w : V) (hV : A.verts ∩ B.verts = {w}) :
    (A ⊔ B).coe.Connected ∧ cycleRank (A ⊔ B).coe = cycleRank A.coe + cycleRank B.coe ∧
      Nat.card (A ⊔ B).edgeSet = Nat.card A.edgeSet + Nat.card B.edgeSet ∧
      Nat.card (A ⊔ B).verts + 1 = Nat.card A.verts + Nat.card B.verts := by
  classical
  have hw : w ∈ A.verts ∩ B.verts := by rw [hV]; exact Set.mem_singleton w
  have hc : (A ⊔ B).coe.Connected := ((Subgraph.Connected.mk hAc).sup ⟨hBc⟩ ⟨w, hw⟩).coe
  have hd := subgraph_edges_disjoint_of_one_vertex G A B w hV.le
  have he : Nat.card (A ⊔ B).edgeSet = Nat.card A.edgeSet + Nat.card B.edgeSet := by
    change (A ⊔ B).edgeSet.ncard = A.edgeSet.ncard + B.edgeSet.ncard
    rw [Subgraph.edgeSet_sup, Set.ncard_union_eq hd]
  have hv : Nat.card (A ⊔ B).verts + 1 = Nat.card A.verts + Nat.card B.verts := by
    have hh := Set.ncard_union_add_ncard_inter A.verts B.verts
    rw [hV, Set.ncard_singleton] at hh
    exact hh
  refine ⟨hc, ?_, he, hv⟩
  have hRA := cycleRank_add_card_vertices A.coe hAc
  have hRB := cycleRank_add_card_vertices B.coe hBc
  have hRU := cycleRank_add_card_vertices (A ⊔ B).coe hc
  rw [subgraph_edge_card] at hRA hRB hRU
  omega

end ErdosGyarfas
