import ErdosGyarfas.RootedTree

/-! Small connected rank witnesses from short paths in a spanning tree. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem subgraph_edge_card_sup_le (A B : G.Subgraph) :
    Nat.card (A ⊔ B).edgeSet ≤ Nat.card A.edgeSet + Nat.card B.edgeSet := by
  change (A ⊔ B).edgeSet.ncard ≤ A.edgeSet.ncard + B.edgeSet.ncard
  rw [Subgraph.edgeSet_sup]
  exact Set.ncard_union_le _ _

omit [Fintype V] in
theorem walk_subgraph_edge_card [DecidableEq V] {u v : V} (p : G.Walk u v) :
    Nat.card p.toSubgraph.edgeSet = p.edges.toFinset.card := by
  classical
  have hs : p.toSubgraph.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by
    ext e
    simp [Walk.mem_edges_toSubgraph]
  change p.toSubgraph.edgeSet.ncard = _
  rw [hs, Set.ncard_coe_Finset]

omit [Fintype V] in
theorem walk_subgraph_edge_card_le {u v : V} (p : G.Walk u v) :
    Nat.card p.toSubgraph.edgeSet ≤ p.length := by
  classical
  rw [walk_subgraph_edge_card]
  exact (List.toFinset_card_le p.edges).trans_eq p.length_edges

omit [Fintype V] in
theorem trail_subgraph_edge_card {u v : V} (p : G.Walk u v) (hp : p.IsTrail) :
    Nat.card p.toSubgraph.edgeSet = p.length := by
  classical
  rw [walk_subgraph_edge_card, List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

omit [Fintype V] in
/-- The tree paths for `k` edges use at most `2hk` edges. -/
theorem exists_tree_paths_for_edges (T : SimpleGraph V) (hTG : T ≤ G) (root : V) (h : ℕ)
    (hpaths : ∀ v, ∃ p : T.Walk root v, p.length ≤ h) (E : Finset (Sym2 V)) :
    ∃ S : G.Subgraph, root ∈ S.verts ∧ S.coe.Connected ∧ S.spanningCoe ≤ T ∧
      (∀ e ∈ E, ∀ v ∈ e, v ∈ S.verts) ∧ Nat.card S.edgeSet ≤ E.card * (2 * h) := by
  classical
  choose p hp using hpaths
  let q (v : V) := (p v).mapLe hTG
  have hq (v : V) : (q v).length ≤ h := by simpa only [q, Walk.length_map] using hp v
  have hqT (v : V) : (q v).toSubgraph.spanningCoe ≤ T := by
    intro a b hab
    exact (p v).toSubgraph.adj_sub ((Walk.adj_toSubgraph_mapLe hTG).mp hab)
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨G.singletonSubgraph root, by simp, Subgraph.singletonSubgraph_connected.coe, ?_, ?_, ?_⟩
    · intro u v huv
      exact huv.elim
    · simp
    · simp [SimpleGraph.edgeSet_singletonSubgraph]
  | @insert e E he ih =>
    obtain ⟨S, hroot, hSc, hST, hSE, hScard⟩ := ih
    let A := (q e.out.1).toSubgraph
    let B := (q e.out.2).toSubgraph
    have ha : root ∈ A.verts := (q e.out.1).start_mem_verts_toSubgraph
    have hb : root ∈ B.verts := (q e.out.2).start_mem_verts_toSubgraph
    have hAc : A.Connected := (q e.out.1).toSubgraph_connected
    have hBc : B.Connected := (q e.out.2).toSubgraph_connected
    have hSAc : (S ⊔ A).Connected := (Subgraph.Connected.mk hSc).sup hAc ⟨root, hroot, ha⟩
    have hSABc : (S ⊔ A ⊔ B).Connected := hSAc.sup hBc ⟨root, Or.inl hroot, hb⟩
    refine ⟨S ⊔ A ⊔ B, Or.inl (Or.inl hroot), hSABc.coe, ?_, ?_, ?_⟩
    · intro u v huv
      rcases huv with (huv | huv) | huv
      · exact hST huv
      · exact hqT e.out.1 huv
      · exact hqT e.out.2 huv
    · intro f hf v hv
      rcases mem_insert.mp hf with hfe | hf
      · have heq : s(e.out.1, e.out.2) = e := e.out_eq
        rw [hfe, ← heq] at hv
        rcases Sym2.mem_iff.mp hv with hv | hv
        · rw [hv]
          exact Or.inl (Or.inr (q e.out.1).end_mem_verts_toSubgraph)
        · rw [hv]
          exact Or.inr (q e.out.2).end_mem_verts_toSubgraph
      · exact Or.inl (Or.inl (hSE f hf v hv))
    · have hAB := subgraph_edge_card_sup_le G (S ⊔ A) B
      have hSA := subgraph_edge_card_sup_le G S A
      have hAcard : Nat.card A.edgeSet ≤ h := (walk_subgraph_edge_card_le G _).trans (hq _)
      have hBcard : Nat.card B.edgeSet ≤ h := (walk_subgraph_edge_card_le G _).trans (hq _)
      rw [card_insert_of_not_mem he]
      nlinarith

theorem exists_add_edges_to_tree_subgraph (T : SimpleGraph V) (hT : T.IsTree)
    (S : G.Subgraph) (hSc : S.coe.Connected) (hST : S.spanningCoe ≤ T)
    (E : Finset (Sym2 V)) (hEG : (E : Set (Sym2 V)) ⊆ G.edgeSet)
    (hET : Disjoint (E : Set (Sym2 V)) T.edgeSet)
    (hEV : ∀ e ∈ E, ∀ v ∈ e, v ∈ S.verts) :
    ∃ K : G.Subgraph, K.verts = S.verts ∧ S ≤ K ∧ K.coe.Connected ∧
      cycleRank K.coe = E.card ∧ Nat.card K.edgeSet = Nat.card S.edgeSet + E.card := by
  classical
  let K : G.Subgraph := {
    verts := S.verts
    Adj := fun u v => S.Adj u v ∨ s(u, v) ∈ E
    adj_sub := fun h => h.elim S.adj_sub (fun h => hEG h)
    edge_vert := fun h => h.elim S.edge_vert (fun h => hEV _ h _ (Sym2.mem_mk_left _ _))
    symm := fun u v h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by simpa [Sym2.eq_swap] using h)) }
  have hSK : S ≤ K := ⟨Set.Subset.rfl, fun _ _ h => Or.inl h⟩
  have hKc : K.coe.Connected := ((Subgraph.Connected.mk hSc).mono hSK rfl).coe
  have hKedge : K.edgeSet = S.edgeSet ∪ (E : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with | h u v => rfl
  have hdisj : Disjoint S.edgeSet (E : Set (Sym2 V)) := by
    apply Set.disjoint_left.mpr
    intro e heS heE
    have heT : e ∈ T.edgeSet := SimpleGraph.edgeSet_mono hST heS
    exact Set.disjoint_left.mp hET heE heT
  have hcard : Nat.card K.edgeSet = Nat.card S.edgeSet + E.card := by
    change K.edgeSet.ncard = S.edgeSet.ncard + E.card
    rw [hKedge, Set.ncard_union_eq hdisj, Set.ncard_coe_Finset]
  let f : S.coe →g T := ⟨Subtype.val, fun h => hST h⟩
  have hStree : S.coe.IsTree := ⟨hSc, fun _ p hp => hT.IsAcyclic (p.map f)
    (hp.map Subtype.val_injective)⟩
  have hScard : Nat.card S.edgeSet + 1 = Nat.card S.verts := by
    rw [← subgraph_edge_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      Nat.card_eq_fintype_card]
    exact hStree.card_edgeFinset
  refine ⟨K, rfl, hSK, hKc, ?_, hcard⟩
  rw [cycleRank_connected K.coe hKc, subgraph_edge_card, hcard]
  change Nat.card S.edgeSet + E.card + 1 - Nat.card S.verts = E.card
  omega

/-- Selecting off-tree edges and their two short root paths gives the exact rank. -/
theorem exists_small_rank_subgraph_of_tree (T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree)
    (root : V) (h : ℕ) (hpaths : ∀ v, ∃ p : T.Walk root v, p.length ≤ h)
    (k : ℕ) (hk : k ≤ cycleRank G) :
    ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = k ∧
      Nat.card J.edgeSet ≤ k * (2 * h + 1) := by
  classical
  have hGc : G.Connected := hT.isConnected.mono hTG
  have hr := cycleRank_eq_nonTree_edges G hGc T hTG hT
  obtain ⟨E, hE, hcard⟩ := exists_subset_card_eq (show k ≤ (G.edgeFinset \ T.edgeFinset).card by omega)
  have hEG : (E : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he =>
    SimpleGraph.mem_edgeFinset.mp (mem_sdiff.mp (hE he)).1
  have hET : Disjoint (E : Set (Sym2 V)) T.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he ht
    exact (mem_sdiff.mp (hE he)).2 (SimpleGraph.mem_edgeFinset.mpr ht)
  obtain ⟨S, _, hSc, hST, hEV, hScard⟩ := exists_tree_paths_for_edges G T hTG root h hpaths E
  obtain ⟨J, _, _, hJc, hJr, hJe⟩ := exists_add_edges_to_tree_subgraph G T hT S hSc hST E hEG hET hEV
  refine ⟨J, hJc, by simpa only [hcard] using hJr, ?_⟩
  rw [hJe]
  rw [hcard] at hScard ⊢
  nlinarith

theorem exists_small_rank_subgraph_of_radius (hc : G.Connected) (root : V) (h : ℕ)
    (hdist : ∀ v, G.dist root v ≤ h) (k : ℕ) (hk : k ≤ cycleRank G) :
    ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = k ∧
      Nat.card J.edgeSet ≤ k * (2 * h + 1) := by
  obtain ⟨T, hTG, hT, hpaths⟩ := exists_breadth_first_tree G hc root
  apply exists_small_rank_subgraph_of_tree G T hTG hT root h _ k hk
  intro v
  obtain ⟨p, hp⟩ := hpaths v
  exact ⟨p, hp.trans_le (hdist v)⟩

theorem ball_rank_le_of_no_witness (hc : G.Connected) (root : V) (h R W : ℕ)
    (hbudget : (R + 1) * (2 * h + 1) ≤ W)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧ Nat.card K.edgeSet ≤ W) :
    cycleRank (ballGraph G root h) ≤ R := by
  classical
  by_contra hlarge
  let rootB : {v : V // G.dist root v ≤ h} := ⟨root, by simp [SimpleGraph.dist_self]⟩
  obtain ⟨T, hTG, hT, hpaths⟩ := ball_has_short_spanning_tree G hc root h
  obtain ⟨J, hJc, hJr, hJe⟩ := exists_small_rank_subgraph_of_tree (ballGraph G root h)
    T hTG hT rootB h hpaths (R + 1) (by omega)
  let inc : ballGraph G root h →g G := ⟨Subtype.val, fun hadj => hadj⟩
  let f : J.coe →g G := inc.comp J.hom
  have hf : Function.Injective f := fun a b hab => Subtype.ext (Subtype.ext hab)
  let K := (⊤ : J.coe.Subgraph).map f
  let e : J.coe ≃g K.coe := injectiveImageIso f hf
  apply hno
  refine ⟨K, e.connected_iff.mp hJc, ?_, ?_⟩
  · rw [← cycleRank_iso e]
    exact hJr
  · change Nat.card ((⊤ : J.coe.Subgraph).map f).edgeSet ≤ W
    rw [injectiveImage_edge_card f hf, subgraph_edge_card J]
    exact hJe.trans hbudget

/-- The ball-rank bound with the edge budget used by the sparse-rank dichotomy. -/
theorem ball_rank_le_of_no_sparse_witness (hc : G.Connected) (root : V) (h R : ℕ) (hR : 1 ≤ R)
    (hno : ¬ ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      Nat.card K.edgeSet ≤ (4 * R - 1) * (2 * h + 1)) :
    cycleRank (ballGraph G root h) ≤ R := by
  apply ball_rank_le_of_no_witness G hc root h R ((4 * R - 1) * (2 * h + 1)) _ hno
  exact Nat.mul_le_mul_right (2 * h + 1) (by omega)

end ErdosGyarfas
