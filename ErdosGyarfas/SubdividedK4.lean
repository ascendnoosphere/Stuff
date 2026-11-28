import ErdosGyarfas.SubdivisionGraph

namespace ErdosGyarfas.SubdividedK4

open SimpleGraph Finset

theorem cycle_internal_saturation {v : Vertex} (p : graph.Walk v v) (hp : p.IsCycle)
    (x y z : Vertex) (hx : graph.degree x = 2)
    (hxy : p.toSubgraph.Adj x y) (hxz : graph.Adj x z) : p.toSubgraph.Adj x z := by
  classical
  have he : p.toSubgraph.neighborSet x = graph.neighborSet x := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    change Nat.card (graph.neighborSet x) ≤ Nat.card (p.toSubgraph.neighborSet x)
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, hx,
      cycle_subgraph_neighbor_card graph p hp x (p.toSubgraph.edge_vert hxy)]
  change z ∈ p.toSubgraph.neighborSet x
  rw [he]
  exact hxz

theorem cycle_chain_edges {v : Vertex} (p : graph.Walk v v) (hp : p.IsCycle) (i : Fin 6) :
    (p.toSubgraph.Adj (left i) (first i) ↔ p.toSubgraph.Adj (first i) (second i)) ∧
    (p.toSubgraph.Adj (first i) (second i) ↔ p.toSubgraph.Adj (second i) (right i)) := by
  have h := chain_adj i
  have hd := internal_degrees i
  constructor
  · exact ⟨fun he => cycle_internal_saturation p hp _ _ _ hd.1 he.symm h.2.1,
      fun he => (cycle_internal_saturation p hp _ _ _ hd.1 he h.1.symm).symm⟩
  · exact ⟨fun he => cycle_internal_saturation p hp _ _ _ hd.2 he.symm h.2.2,
      fun he => (cycle_internal_saturation p hp _ _ _ hd.2 he h.2.1.symm).symm⟩

noncomputable def cycleSelection {v : Vertex} (p : graph.Walk v v) : Finset (Fin 6) := by
  classical
  exact univ.filter (fun i => p.toSubgraph.Adj (left i) (first i))

theorem cycle_expansion {v : Vertex} (p : graph.Walk v v) (hp : p.IsCycle) :
    p.toSubgraph = expansion (cycleSelection p) := by
  classical
  have hadj (u w : Vertex) : p.toSubgraph.Adj u w ↔ (expansion (cycleSelection p)).Adj u w := by
    constructor
    · intro he
      obtain ⟨i, hi⟩ := p.toSubgraph.adj_sub he
      refine ⟨i, ?_, hi⟩
      simp only [cycleSelection, mem_filter, mem_univ, true_and]
      have hchain := cycle_chain_edges p hp i
      rcases (chainAdj_iff i u w).mp hi with h | h | h | h | h | h
      all_goals rcases h with ⟨rfl, rfl⟩
      · exact he
      · exact he.symm
      · exact hchain.1.mpr he
      · exact hchain.1.mpr he.symm
      · exact hchain.1.mpr (hchain.2.mpr he)
      · exact hchain.1.mpr (hchain.2.mpr he.symm)
    · rintro ⟨i, hi, huv⟩
      have hi' := (mem_filter.mp (show i ∈ univ.filter
        (fun i => p.toSubgraph.Adj (left i) (first i)) from hi)).2
      have hchain := cycle_chain_edges p hp i
      rcases (chainAdj_iff i u w).mp huv with h | h | h | h | h | h
      all_goals rcases h with ⟨rfl, rfl⟩
      · exact hi'
      · exact hi'.symm
      · exact hchain.1.mp hi'
      · exact (hchain.1.mp hi').symm
      · exact hchain.2.mp (hchain.1.mp hi')
      · exact (hchain.2.mp (hchain.1.mp hi')).symm
  apply Subgraph.ext
  · ext x
    constructor
    · intro hx
      have hd := cycle_subgraph_neighbor_card graph p hp x hx
      obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by change Nat.card _ ≠ 0; omega :
        (p.toSubgraph.neighborSet x).ncard ≠ 0)
      obtain ⟨i, hi, hxy⟩ := (hadj x y).mp hy
      exact ⟨y, i, hi, hxy⟩
    · rintro ⟨y, i, hi, hxy⟩
      exact p.toSubgraph.edge_vert ((hadj x y).mpr ⟨i, hi, hxy⟩)
  · exact funext (fun u => funext (fun w => propext (hadj u w)))


def cycleWalk (k : Fin 7) : Σ v : Vertex, graph.Walk v v :=
  ![⟨0, Walk.cons (show graph.Adj 0 4 from by decide) (Walk.cons (show graph.Adj 4 5 from by decide) (Walk.cons (show graph.Adj 5 1 from by decide) (Walk.cons (show graph.Adj 1 10 from by decide) (Walk.cons (show graph.Adj 10 11 from by decide) (Walk.cons (show graph.Adj 11 2 from by decide) (Walk.cons (show graph.Adj 2 7 from by decide) (Walk.cons (show graph.Adj 7 6 from by decide) (Walk.cons (show graph.Adj 6 0 from by decide) (Walk.nil)))))))))⟩,
    ⟨0, Walk.cons (show graph.Adj 0 4 from by decide) (Walk.cons (show graph.Adj 4 5 from by decide) (Walk.cons (show graph.Adj 5 1 from by decide) (Walk.cons (show graph.Adj 1 12 from by decide) (Walk.cons (show graph.Adj 12 13 from by decide) (Walk.cons (show graph.Adj 13 3 from by decide) (Walk.cons (show graph.Adj 3 9 from by decide) (Walk.cons (show graph.Adj 9 8 from by decide) (Walk.cons (show graph.Adj 8 0 from by decide) (Walk.nil)))))))))⟩,
    ⟨0, Walk.cons (show graph.Adj 0 6 from by decide) (Walk.cons (show graph.Adj 6 7 from by decide) (Walk.cons (show graph.Adj 7 2 from by decide) (Walk.cons (show graph.Adj 2 14 from by decide) (Walk.cons (show graph.Adj 14 15 from by decide) (Walk.cons (show graph.Adj 15 3 from by decide) (Walk.cons (show graph.Adj 3 9 from by decide) (Walk.cons (show graph.Adj 9 8 from by decide) (Walk.cons (show graph.Adj 8 0 from by decide) (Walk.nil)))))))))⟩,
    ⟨1, Walk.cons (show graph.Adj 1 10 from by decide) (Walk.cons (show graph.Adj 10 11 from by decide) (Walk.cons (show graph.Adj 11 2 from by decide) (Walk.cons (show graph.Adj 2 14 from by decide) (Walk.cons (show graph.Adj 14 15 from by decide) (Walk.cons (show graph.Adj 15 3 from by decide) (Walk.cons (show graph.Adj 3 13 from by decide) (Walk.cons (show graph.Adj 13 12 from by decide) (Walk.cons (show graph.Adj 12 1 from by decide) (Walk.nil)))))))))⟩,
    ⟨0, Walk.cons (show graph.Adj 0 4 from by decide) (Walk.cons (show graph.Adj 4 5 from by decide) (Walk.cons (show graph.Adj 5 1 from by decide) (Walk.cons (show graph.Adj 1 10 from by decide) (Walk.cons (show graph.Adj 10 11 from by decide) (Walk.cons (show graph.Adj 11 2 from by decide) (Walk.cons (show graph.Adj 2 14 from by decide) (Walk.cons (show graph.Adj 14 15 from by decide) (Walk.cons (show graph.Adj 15 3 from by decide) (Walk.cons (show graph.Adj 3 9 from by decide) (Walk.cons (show graph.Adj 9 8 from by decide) (Walk.cons (show graph.Adj 8 0 from by decide) (Walk.nil))))))))))))⟩,
    ⟨0, Walk.cons (show graph.Adj 0 4 from by decide) (Walk.cons (show graph.Adj 4 5 from by decide) (Walk.cons (show graph.Adj 5 1 from by decide) (Walk.cons (show graph.Adj 1 12 from by decide) (Walk.cons (show graph.Adj 12 13 from by decide) (Walk.cons (show graph.Adj 13 3 from by decide) (Walk.cons (show graph.Adj 3 15 from by decide) (Walk.cons (show graph.Adj 15 14 from by decide) (Walk.cons (show graph.Adj 14 2 from by decide) (Walk.cons (show graph.Adj 2 7 from by decide) (Walk.cons (show graph.Adj 7 6 from by decide) (Walk.cons (show graph.Adj 6 0 from by decide) (Walk.nil))))))))))))⟩,
    ⟨0, Walk.cons (show graph.Adj 0 6 from by decide) (Walk.cons (show graph.Adj 6 7 from by decide) (Walk.cons (show graph.Adj 7 2 from by decide) (Walk.cons (show graph.Adj 2 11 from by decide) (Walk.cons (show graph.Adj 11 10 from by decide) (Walk.cons (show graph.Adj 10 1 from by decide) (Walk.cons (show graph.Adj 1 12 from by decide) (Walk.cons (show graph.Adj 12 13 from by decide) (Walk.cons (show graph.Adj 13 3 from by decide) (Walk.cons (show graph.Adj 3 9 from by decide) (Walk.cons (show graph.Adj 9 8 from by decide) (Walk.cons (show graph.Adj 8 0 from by decide) (Walk.nil))))))))))))⟩] k

theorem cycleWalk_isCycle : ∀ k : Fin 7, (cycleWalk k).2.IsCycle := by
  simp only [Walk.isCycle_def, Walk.isTrail_def, ← Walk.length_eq_zero_iff]
  decide

theorem cycleWalk_subgraph (k : Fin 7) :
    (cycleWalk k).2.toSubgraph = expansion (pattern k) := by
  have hv : ∀ k : Fin 7, ∀ u : Vertex,
      u ∈ (cycleWalk k).2.toSubgraph.verts ↔ u ∈ (expansion (pattern k)).verts := by
    simp only [Walk.mem_verts_toSubgraph]
    decide
  have ha : ∀ k : Fin 7, ∀ u v : Vertex,
      (cycleWalk k).2.toSubgraph.Adj u v ↔ (expansion (pattern k)).Adj u v := by
    have he : ∀ k : Fin 7, (cycleWalk k).2.edges.toFinset = (pattern k).biUnion chainEdges := by decide
    intro k u v
    calc
      _ ↔ s(u, v) ∈ (cycleWalk k).2.edges := (cycleWalk k).2.mem_edges_toSubgraph
      _ ↔ s(u, v) ∈ (pattern k).biUnion chainEdges := by rw [← List.mem_toFinset, he k]
      _ ↔ _ := by simp [expansion, chainAdj]
  exact Subgraph.ext (Set.ext (hv k)) (funext (fun u => funext (fun v => propext (ha k u v))))

theorem cycleWalk_length : ∀ k : Fin 7,
    (cycleWalk k).2.length = if k.val < 4 then 9 else 12 := by decide


theorem selectedDegree_eq_card (S : Finset (Fin 6)) (v : Vertex) :
    selectedDegree S v = Nat.card ((expansion S).neighborSet v) := by
  classical
  simp [selectedDegree, Nat.card_eq_fintype_card, Fintype.card_subtype, Subgraph.neighborSet]

theorem cycle_admissible {v : Vertex} (p : graph.Walk v v) (hp : p.IsCycle) :
    admissible (cycleSelection p) := by
  classical
  have he := cycle_expansion p hp
  constructor
  · have ha := p.toSubgraph_adj_snd hp.not_nil
    rw [he] at ha
    obtain ⟨i, hi, _⟩ := ha
    exact ⟨i, hi⟩
  · intro x
    rw [← selectedDegree_branch]
    by_cases hx : x.castLE (by decide) ∈ p.toSubgraph.verts
    · right
      rw [selectedDegree_eq_card, ← he]
      exact cycle_subgraph_neighbor_card graph p hp _ hx
    · left
      have hz : ∀ y, ¬ (expansion (cycleSelection p)).Adj (x.castLE (by decide)) y := by
        intro y hy
        rw [← he] at hy
        exact hx (p.toSubgraph.edge_vert hy)
      simp only [selectedDegree, card_eq_zero, filter_eq_empty_iff]
      exact fun y _ => hz y

theorem cycle_classification {v : Vertex} (p : graph.Walk v v) (hp : p.IsCycle) :
    ∃ k : Fin 7, p.toSubgraph = expansion (pattern k) := by
  obtain ⟨k, hk⟩ := (admissible_iff _).mp (cycle_admissible p hp)
  exact ⟨k, (cycle_expansion p hp).trans (congrArg expansion hk)⟩

theorem cycle_length_classification {v : Vertex} (p : graph.Walk v v) (hp : p.IsCycle) :
    p.length = 9 ∨ p.length = 12 := by
  obtain ⟨k, hk⟩ := cycle_classification p hp
  have he := trail_subgraph_edge_card graph p hp.isTrail
  have he' := trail_subgraph_edge_card graph (cycleWalk k).2 (cycleWalk_isCycle k).isTrail
  rw [hk, ← cycleWalk_subgraph k] at he
  have hlen : p.length = (cycleWalk k).2.length := he.symm.trans he'
  rw [hlen, cycleWalk_length]
  split_ifs <;> simp

noncomputable def cycleEquiv : Fin 7 ≃ SimpleCycleSubgraph graph := by
  apply Equiv.ofBijective (fun k => ⟨expansion (pattern k),
    ⟨(cycleWalk k).1, (cycleWalk k).2, cycleWalk_isCycle k, cycleWalk_subgraph k⟩⟩)
  constructor
  · intro i j he
    exact pattern_injective (expansion_injective (congrArg Subtype.val he))
  · rintro ⟨C, v, p, hp, rfl⟩
    obtain ⟨k, hk⟩ := cycle_classification p hp
    exact ⟨k, Subtype.ext hk.symm⟩

theorem total_cycle_count : Nat.card (SimpleCycleSubgraph graph) = 7 := by
  rw [← Nat.card_congr cycleEquiv, Nat.card_eq_fintype_card]
  rfl

-- Keep the finite classification from unfolding the universe of all sixteen-vertex subgraphs.
attribute [local irreducible] cycleSubgraphs shortCycleSubgraphs

open scoped Classical in
theorem cycleSubgraphs_eq (q : ℕ) :
    cycleSubgraphs graph q = (univ.filter (fun k : Fin 7 =>
      (if k.val < 4 then 9 else 12) = q)).image (fun k => expansion (pattern k)) := by
  classical
  apply Finset.ext
  intro C
  constructor
  · intro hC
    obtain ⟨v, p, hp, hlen, hpC⟩ := (mem_cycleSubgraphs graph q C).mp hC
    obtain ⟨k, hk⟩ := cycle_classification p hp
    refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, ?_⟩, hk.symm.trans hpC⟩
    have he := trail_subgraph_edge_card graph p hp.isTrail
    have he' := trail_subgraph_edge_card graph (cycleWalk k).2 (cycleWalk_isCycle k).isTrail
    rw [hk, ← cycleWalk_subgraph k] at he
    rw [← cycleWalk_length k]
    exact (he'.symm.trans he).trans hlen
  · intro hC
    obtain ⟨k, hk, heC⟩ := mem_image.mp hC
    exact (mem_cycleSubgraphs graph q _).mpr ⟨(cycleWalk k).1, (cycleWalk k).2,
      cycleWalk_isCycle k, (cycleWalk_length k).trans (mem_filter.mp hk).2,
      (cycleWalk_subgraph k).trans heC⟩

/-- The four 9-cycles and three 12-cycles are all the undirected simple cycles. -/
theorem cycleCount_eq (q : ℕ) : cycleCount graph q = if q = 9 then 4 else if q = 12 then 3 else 0 := by
  classical
  unfold cycleCount
  rw [cycleSubgraphs_eq, card_image_of_injective _ (fun i j h =>
    pattern_injective (expansion_injective h))]
  by_cases h9 : q = 9
  · subst q; decide
  by_cases h12 : q = 12
  · subst q; decide
  simp only [if_neg h9, if_neg h12]
  have hf : univ.filter (fun k : Fin 7 => (if k.val < 4 then 9 else 12) = q) = ∅ := by
    ext k
    simp only [mem_filter, mem_univ, true_and, not_mem_empty, iff_false]
    split_ifs <;> omega
  rw [hf, card_empty]

theorem dyadicFree : DyadicFree graph := by
  rintro q ⟨k, hk, rfl⟩ ⟨v, p, hp, hlen⟩
  have hmod : 2 ^ k % 3 ≠ 0 := by
    intro hz
    have hdiv : 3 ∣ 2 ^ k := Nat.dvd_of_mod_eq_zero hz
    have := (Nat.prime_three.dvd_of_dvd_pow hdiv)
    norm_num at this
  rcases cycle_length_classification p hp with h | h <;> omega


theorem connected : graph.Connected := by
  have hs : ∀ w : Vertex, ∃ k : Fin 3,
      w ∈ (cycleWalk (k.castLE (by decide))).2.support := by decide
  have hstart : ∀ k : Fin 3, (cycleWalk (k.castLE (by decide))).1 = 0 := by decide
  apply (connected_iff_exists_forall_reachable graph).mpr
  refine ⟨0, fun w => ?_⟩
  obtain ⟨k, hk⟩ := hs w
  have hr := ((cycleWalk (k.castLE (by decide))).2.takeUntil w hk).reachable
  rwa [hstart k] at hr

theorem rank_three : cycleRank graph = 3 := by
  rw [cycleRank_connected graph connected, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card, graph_edge_count, Nat.card_eq_fintype_card, graph_vertex_count]

theorem subdivision_vertex_count : (univ.filter (fun v : Vertex => graph.degree v = 2)).card = 12 := by
  simp only [graph_degrees]
  decide

end ErdosGyarfas.SubdividedK4
