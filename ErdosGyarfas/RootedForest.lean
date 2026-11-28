import ErdosGyarfas.PathSubgraphs

/-! Extending a connected subgraph by one decreasing-level parent edge at each new vertex. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Parent edges add exactly one edge per new vertex and preserve the core rank. -/
theorem exists_rooted_level_extension (K : G.Subgraph) (hKc : K.coe.Connected)
    (S : Set V) (hKS : K.verts ⊆ S) (level : V → ℕ)
    (hzero : ∀ v ∈ K.verts, level v = 0)
    (hstep : ∀ v ∈ S, v ∉ K.verts → ∃ w ∈ S, G.Adj v w ∧ level w + 1 = level v) :
    ∃ (parent : V → V) (T : G.Subgraph), K ≤ T ∧ T.verts = S ∧ T.coe.Connected ∧
      cycleRank T.coe = cycleRank K.coe ∧
      Nat.card T.edgeSet = Nat.card K.edgeSet + (S \ K.verts).ncard ∧
      (∀ v ∈ S, v ∉ K.verts → parent v ∈ S ∧ G.Adj v (parent v) ∧ level (parent v) + 1 = level v) ∧
      (∀ u v, T.Adj u v ↔ K.Adj u v ∨
        (u ∈ S ∧ u ∉ K.verts ∧ parent u = v) ∨ (v ∈ S ∧ v ∉ K.verts ∧ parent v = u)) ∧
      ∀ v ∈ S, ∃ u ∈ K.verts, ∃ p : G.Walk v u, p.length = level v ∧ p.toSubgraph ≤ T := by
  classical
  let parent : V → V := fun v => if hv : v ∈ S ∧ v ∉ K.verts then
    Classical.choose (hstep v hv.1 hv.2) else v
  have hp (v : V) (hv : v ∈ S) (hvK : v ∉ K.verts) :
      parent v ∈ S ∧ G.Adj v (parent v) ∧ level (parent v) + 1 = level v := by
    dsimp [parent]
    rw [dif_pos ⟨hv, hvK⟩]
    exact Classical.choose_spec (hstep v hv hvK)
  let T : G.Subgraph := {
    verts := S
    Adj := fun u v => K.Adj u v ∨
      (u ∈ S ∧ u ∉ K.verts ∧ parent u = v) ∨ (v ∈ S ∧ v ∉ K.verts ∧ parent v = u)
    adj_sub := fun h => by
      rcases h with h | ⟨hu, huK, he⟩ | ⟨hv, hvK, he⟩
      · exact K.adj_sub h
      · exact he ▸ (hp _ hu huK).2.1
      · exact (he ▸ (hp _ hv hvK).2.1).symm
    edge_vert := fun h => by
      rcases h with h | ⟨hu, _, _⟩ | ⟨hv, hvK, he⟩
      · exact hKS (K.edge_vert h)
      · exact hu
      · exact he ▸ (hp _ hv hvK).1
    symm := fun _ _ h => by
      rcases h with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h) }
  have hKT : K ≤ T := ⟨hKS, fun _ _ h => Or.inl h⟩
  have hpaths (n : ℕ) : ∀ v ∈ S, level v = n →
      ∃ u ∈ K.verts, ∃ p : G.Walk v u, p.length = level v ∧ p.toSubgraph ≤ T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hn
      by_cases hvK : v ∈ K.verts
      · refine ⟨v, hvK, Walk.nil, (hzero v hvK).symm, ?_⟩
        exact (singletonSubgraph_le_iff v T).mpr hv
      obtain ⟨hw, hvw, hlev⟩ := hp v hv hvK
      obtain ⟨u, hu, q, hq, hqT⟩ := ih (level (parent v)) (by omega) (parent v) hw rfl
      refine ⟨u, hu, Walk.cons hvw q, ?_, ?_⟩
      · simpa only [Walk.length_cons, hq] using hlev
      · change G.subgraphOfAdj hvw ⊔ q.toSubgraph ≤ T
        exact sup_le (subgraphOfAdj_le_of_adj T (Or.inr (Or.inl ⟨hv, hvK, rfl⟩))) hqT
  have hTc : T.coe.Connected := by
    apply Subgraph.Connected.coe
    apply (Subgraph.connected_iff_forall_exists_walk_subgraph T).mpr
    refine ⟨?_, ?_⟩
    · obtain ⟨v⟩ := hKc.nonempty
      exact ⟨v, hKS v.property⟩
    · intro a b ha hb
      obtain ⟨u, hu, p, _, hpT⟩ := hpaths (level a) a ha rfl
      obtain ⟨v, hv, q, _, hqT⟩ := hpaths (level b) b hb rfl
      obtain ⟨r, hrK⟩ := (Subgraph.preconnected_iff_forall_exists_walk_subgraph K).mp
        (Subgraph.Connected.mk hKc).preconnected hu hv
      refine ⟨(p.append r).append q.reverse, ?_⟩
      rw [Walk.toSubgraph_append, Walk.toSubgraph_append, Walk.toSubgraph_reverse]
      exact sup_le (sup_le hpT (hrK.trans hKT)) hqT
  let E := (fun v => s(v, parent v)) '' (S \ K.verts)
  have hEinj : Set.InjOn (fun v => s(v, parent v)) (S \ K.verts) := by
    intro a ha b hb he
    rcases Sym2.eq_iff.mp he with ⟨hab, _⟩ | ⟨ha', hb'⟩
    · exact hab
    · have hla := (hp a ha.1 ha.2).2.2
      have hlb := (hp b hb.1 hb.2).2.2
      rw [hb'] at hla
      rw [← ha'] at hlb
      omega
  have hEcard : E.ncard = (S \ K.verts).ncard := Set.ncard_image_of_injOn hEinj
  have hEdisj : Disjoint K.edgeSet E := by
    apply Set.disjoint_left.mpr
    rintro e heK ⟨v, hv, rfl⟩
    exact hv.2 (K.edge_vert heK)
  have hEeq : T.edgeSet = K.edgeSet ∪ E := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      change (K.Adj u v ∨ (u ∈ S ∧ u ∉ K.verts ∧ parent u = v) ∨
        (v ∈ S ∧ v ∉ K.verts ∧ parent v = u)) ↔ K.Adj u v ∨ s(u, v) ∈ E
      constructor
      · rintro (h | ⟨hu, huK, he⟩ | ⟨hv, hvK, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, ⟨hu, huK⟩, by change s(u, parent u) = s(u, v); rw [he]⟩
        · exact Or.inr ⟨v, ⟨hv, hvK⟩, by change s(v, parent v) = s(u, v); rw [he, Sym2.eq_swap]⟩
      · rintro (h | ⟨w, hw, he⟩)
        · exact Or.inl h
        · change s(w, parent w) = s(u, v) at he
          rcases Sym2.eq_iff.mp he with ⟨hwu, hpv⟩ | ⟨hwv, hpu⟩
          · subst u
            exact Or.inr (Or.inl ⟨hw.1, hw.2, hpv⟩)
          · subst v
            exact Or.inr (Or.inr ⟨hw.1, hw.2, hpu⟩)
  have hTe : Nat.card T.edgeSet = Nat.card K.edgeSet + (S \ K.verts).ncard := by
    change T.edgeSet.ncard = K.edgeSet.ncard + _
    rw [hEeq, Set.ncard_union_eq hEdisj, hEcard]
  have hTv : Nat.card T.verts = Nat.card K.verts + (S \ K.verts).ncard := by
    change S.ncard = K.verts.ncard + _
    rw [Set.ncard_diff hKS]
    have hh : K.verts.ncard ≤ S.ncard := Set.ncard_le_ncard hKS
    omega
  have hTr : cycleRank T.coe = cycleRank K.coe := by
    have hrT := cycleRank_add_card_vertices T.coe hTc
    have hrK := cycleRank_add_card_vertices K.coe hKc
    rw [subgraph_edge_card, hTe, hTv] at hrT
    rw [subgraph_edge_card] at hrK
    omega
  exact ⟨parent, T, hKT, rfl, hTc, hTr, hTe, hp, fun _ _ => Iff.rfl,
    fun v hv => hpaths (level v) v hv rfl⟩

/-- A graph with a unique decreasing-level parent cannot contain a cycle. -/
theorem isAcyclic_of_parent_levels (level : V → ℕ) (parent : V → V)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u)) :
    G.IsAcyclic := by
  classical
  intro u p hp
  let F := p.support.toFinset
  have hFn : F.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨w, hw, hmax⟩ := F.exists_max_image level hFn
  have hws : w ∈ p.support := List.mem_toFinset.mp hw
  have hsub : p.toSubgraph.neighborSet w ⊆ {parent w} := by
    intro v hv
    have hvs : v ∈ p.support := p.mem_support_of_adj_toSubgraph (p.toSubgraph.adj_symm hv)
    have hle := hmax v (List.mem_toFinset.mpr hvs)
    rcases hedge w v (p.toSubgraph.adj_sub hv) with ⟨_, he⟩ | ⟨hl, _⟩
    · exact he.symm
    · omega
  have hcard := Set.ncard_le_ncard hsub
  rw [hp.ncard_neighborSet_toSubgraph_eq_two hws, Set.ncard_singleton] at hcard
  omega

omit [Fintype V] in
/-- Each component of a parent forest has exactly one vertex at level zero. -/
theorem parent_levels_unique_root (level : V → ℕ) (parent : V → V)
    (hparent : ∀ v, level v ≠ 0 → G.Adj v (parent v) ∧ level (parent v) + 1 = level v)
    (hedge : ∀ u v, G.Adj u v →
      (level v + 1 = level u ∧ parent u = v) ∨ (level u + 1 = level v ∧ parent v = u))
    (c : G.ConnectedComponent) : ∃! v, v ∈ c.supp ∧ level v = 0 := by
  classical
  have hpaths (n : ℕ) : ∀ v, level v = n → ∃ z, level z = 0 ∧ Nonempty (G.Walk v z) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hn
      by_cases hv : level v = 0
      · exact ⟨v, hv, ⟨Walk.nil⟩⟩
      obtain ⟨hadj, hlevel⟩ := hparent v hv
      obtain ⟨z, hz, ⟨p⟩⟩ := ih (level (parent v)) (by omega) (parent v) rfl
      exact ⟨z, hz, ⟨Walk.cons hadj p⟩⟩
  let root (v : V) := (parent^[level v]) v
  have hroot_edge (u v : V) (huv : G.Adj u v) : root u = root v := by
    rcases hedge u v huv with ⟨hl, hp⟩ | ⟨hl, hp⟩
    · dsimp [root]
      rw [← hl, Function.iterate_succ_apply, hp]
    · symm
      dsimp [root]
      rw [← hl, Function.iterate_succ_apply, hp]
  have hroot_walk : ∀ {u v : V}, G.Walk u v → root u = root v := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons u v w huv p ih => exact (hroot_edge u v huv).trans ih
  obtain ⟨v, hv⟩ := c.nonempty_supp
  obtain ⟨z, hz, ⟨p⟩⟩ := hpaths (level v) v rfl
  have hzc : z ∈ c.supp := by
    exact (c.mem_supp_iff z).mpr
      ((ConnectedComponent.sound p.reachable).symm.trans ((c.mem_supp_iff v).mp hv))
  refine ⟨z, ⟨hzc, hz⟩, ?_⟩
  intro w hw
  have hreach : G.Reachable w z := ConnectedComponent.exact
    (((c.mem_supp_iff w).mp hw.1).trans ((c.mem_supp_iff z).mp hzc).symm)
  obtain ⟨q⟩ := hreach
  have hh := hroot_walk q
  simpa only [root, hw.2, hz, Function.iterate_zero, id_eq] using hh

end ErdosGyarfas
