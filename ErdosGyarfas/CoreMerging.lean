import ErdosGyarfas.PathSubgraphs

/-! Shortest connectors and the exact rank and size formulas for merging two cores. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
/-- A shortest connector has no internal vertex in any maintained subgraph. -/
theorem exists_shortest_core_connector (F : Finset G.Subgraph)
    (hF : (F : Set G.Subgraph).Pairwise (fun A B => Disjoint A.verts B.verts)) (D : ℕ)
    (hshort : ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ ∃ u ∈ A.verts, ∃ v ∈ B.verts,
      ∃ p : G.Walk u v, p.length ≤ D) :
    ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ ∃ u ∈ A.verts, ∃ v ∈ B.verts,
      ∃ p : G.Walk u v, p.IsPath ∧ 0 < p.length ∧ p.length ≤ D ∧
        ∀ K ∈ F, ∀ w ∈ p.support, w ∈ K.verts → (w = u ∧ K = A) ∨ (w = v ∧ K = B) := by
  classical
  obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀, u₀, hu₀, v₀, hv₀, p₀, hp₀⟩ := hshort
  let Q (n : ℕ) := ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ ∃ u ∈ A.verts, ∃ v ∈ B.verts,
    ∃ p : G.Walk u v, p.length = n
  have hex : ∃ n, Q n := ⟨p₀.length, A₀, hA₀, B₀, hB₀, hAB₀, u₀, hu₀, v₀, hv₀, p₀, rfl⟩
  have hmin₀ := Nat.find_min' hex (show Q p₀.length from
    ⟨A₀, hA₀, B₀, hB₀, hAB₀, u₀, hu₀, v₀, hv₀, p₀, rfl⟩)
  obtain ⟨A, hA, B, hB, hAB, u, hu, v, hv, p, hplen⟩ := Nat.find_spec hex
  have hminimal (A' : G.Subgraph) (hA' : A' ∈ F) (B' : G.Subgraph) (hB' : B' ∈ F)
      (hAB' : A' ≠ B') (u' : V) (hu' : u' ∈ A'.verts) (v' : V) (hv' : v' ∈ B'.verts)
      (q : G.Walk u' v') : p.length ≤ q.length := by
    have hh := Nat.find_min' hex (show Q q.length from ⟨A', hA', B', hB', hAB', u', hu', v', hv', q, rfl⟩)
    omega
  have hbp := p.bypass_eq_self_of_length_le (hminimal A hA B hB hAB u hu v hv p.bypass)
  have hp : p.IsPath := by simpa only [hbp] using p.bypass_isPath
  have huv : u ≠ v := by
    intro he
    subst v
    exact Set.disjoint_left.mp (hF hA hB hAB) hu hv
  have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
  refine ⟨A, hA, B, hB, hAB, u, hu, v, hv, p, hp, hpos, by omega, ?_⟩
  intro K hK w hw hwK
  by_cases hKA : K = A
  · have hwu : w = u := by
      by_contra hwu
      have hprepos : 0 < (p.takeUntil w hw).length := by
        apply Walk.not_nil_iff_lt_length.mp
        intro hn
        exact hwu ((p.nil_takeUntil hw).mp hn).symm
      have hsplit := congrArg Walk.length (p.take_spec hw)
      simp only [Walk.length_append] at hsplit
      have hwA : w ∈ A.verts := hKA ▸ hwK
      have hh := hminimal A hA B hB hAB w hwA v hv (p.dropUntil w hw)
      omega
    exact Or.inl ⟨hwu, hKA⟩
  · have hwv : w = v := by
      by_contra hwv
      have hh := hminimal A hA K hK (Ne.symm hKA) u hu w hwK (p.takeUntil w hw)
      have hlt := p.length_takeUntil_lt hw hwv
      omega
    have hKB : K = B := by
      by_contra hKB
      have hwB : w ∈ B.verts := hwv.symm ▸ hv
      exact Set.disjoint_left.mp (hF hK hB hKB) hwK hwB
    exact Or.inr ⟨hwv, hKB⟩

omit [Fintype V] in
theorem connector_endpoint_intersections (F : Finset G.Subgraph) (A B : G.Subgraph)
    (hA : A ∈ F) (hB : B ∈ F) (hAB : A ≠ B) {u v : V} (hu : u ∈ A.verts) (hv : v ∈ B.verts)
    (p : G.Walk u v)
    (havoid : ∀ K ∈ F, ∀ w ∈ p.support, w ∈ K.verts → (w = u ∧ K = A) ∨ (w = v ∧ K = B)) :
    A.verts ∩ p.toSubgraph.verts = {u} ∧ B.verts ∩ p.toSubgraph.verts = {v} := by
  constructor
  · ext w
    constructor
    · rintro ⟨hwA, hwP⟩
      rcases havoid A hA w ((p.mem_verts_toSubgraph).mp hwP) hwA with ⟨he, _⟩ | ⟨_, he⟩
      · exact he
      · exact (hAB he).elim
    · intro he
      have he' : w = u := he
      subst w
      exact ⟨hu, p.start_mem_verts_toSubgraph⟩
  · ext w
    constructor
    · rintro ⟨hwB, hwP⟩
      rcases havoid B hB w ((p.mem_verts_toSubgraph).mp hwP) hwB with ⟨_, he⟩ | ⟨he, _⟩
      · exact (hAB he.symm).elim
      · exact he
    · intro he
      have he' : w = v := he
      subst w
      exact ⟨hv, p.end_mem_verts_toSubgraph⟩

/-- A path between disjoint connected subgraphs adds their ranks and its own edges. -/
theorem merge_subgraphs_along_path (A B : G.Subgraph) (hAc : A.coe.Connected) (hBc : B.coe.Connected)
    (hAB : Disjoint A.verts B.verts) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hApath : A.verts ∩ p.toSubgraph.verts = {u}) (hBpath : B.verts ∩ p.toSubgraph.verts = {v}) :
    (A ⊔ p.toSubgraph ⊔ B).coe.Connected ∧
      cycleRank (A ⊔ p.toSubgraph ⊔ B).coe = cycleRank A.coe + cycleRank B.coe ∧
      Nat.card (A ⊔ p.toSubgraph ⊔ B).edgeSet = Nat.card A.edgeSet + Nat.card B.edgeSet + p.length ∧
      Nat.card (A ⊔ p.toSubgraph ⊔ B).verts + 1 = Nat.card A.verts + Nat.card B.verts + p.length := by
  classical
  have hPB : p.toSubgraph.verts ∩ B.verts = {v} := by rw [Set.inter_comm, hBpath]
  have hAPB : (A ⊔ p.toSubgraph).verts ∩ B.verts = {v} := by
    change (A.verts ∪ p.toSubgraph.verts) ∩ B.verts = _
    rw [Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp hAB, Set.empty_union, hPB]
  obtain ⟨hAPc, hAPr, hAPe, hAPv⟩ := subgraph_join_at_vertex G A p.toSubgraph hAc p.toSubgraph_connected.coe u hApath
  obtain ⟨hMc, hMr, hMe, hMv⟩ := subgraph_join_at_vertex G (A ⊔ p.toSubgraph) B hAPc hBc v hAPB
  have hpRank := path_subgraph_rank G p hp
  have hpEdge := trail_subgraph_edge_card G p hp.isTrail
  have hpVert := path_subgraph_vertex_card G p hp
  refine ⟨hMc, ?_, ?_, ?_⟩
  · rw [hMr, hAPr, hpRank, add_zero]
  · omega
  · omega

theorem merge_subgraphs_min_degree (A B : G.Subgraph)
    (hAmin : ∀ w ∈ A.verts, 2 ≤ Nat.card (A.neighborSet w))
    (hBmin : ∀ w ∈ B.verts, 2 ≤ Nat.card (B.neighborSet w)) {u v : V}
    (hu : u ∈ A.verts) (hv : v ∈ B.verts) (p : G.Walk u v) (hp : p.IsPath) :
    ∀ w ∈ (A ⊔ p.toSubgraph ⊔ B).verts, 2 ≤ Nat.card ((A ⊔ p.toSubgraph ⊔ B).neighborSet w) := by
  classical
  let M := A ⊔ p.toSubgraph ⊔ B
  have hAM : A ≤ M := le_sup_of_le_left le_sup_left
  have hBM : B ≤ M := le_sup_right
  have hPM : p.toSubgraph ≤ M := le_sup_of_le_left le_sup_right
  intro w hw
  by_cases hwA : w ∈ A.verts
  · exact (hAmin w hwA).trans (Set.ncard_le_ncard (Subgraph.neighborSet_subset_of_subgraph hAM w))
  by_cases hwB : w ∈ B.verts
  · exact (hBmin w hwB).trans (Set.ncard_le_ncard (Subgraph.neighborSet_subset_of_subgraph hBM w))
  have hwP : w ∈ p.toSubgraph.verts := by rcases hw with (hw | hw) | hw <;> tauto
  have hwu : w ≠ u := by intro he; exact hwA (he.symm ▸ hu)
  have hwv : w ≠ v := by intro he; exact hwB (he.symm ▸ hv)
  have hdeg := path_subgraph_internal_degree G p hp w hwP hwu hwv
  exact hdeg.symm.trans_le (Set.ncard_le_ncard (Subgraph.neighborSet_subset_of_subgraph hPM w))

/-- The original sparse-witness budget excludes a merger of rank greater than `R`. -/
theorem merge_core_bounds (A B : G.Subgraph) (hAc : A.coe.Connected) (hBc : B.coe.Connected)
    (hAB : Disjoint A.verts B.verts) (h R : ℕ)
    (hAr : 1 ≤ cycleRank A.coe) (hBr : 1 ≤ cycleRank B.coe)
    (hAR : cycleRank A.coe ≤ R) (hBR : cycleRank B.coe ≤ R)
    (hAe : Nat.card A.edgeSet ≤ (2 * cycleRank A.coe - 1) * (2 * h + 1))
    (hBe : Nat.card B.edgeSet ≤ (2 * cycleRank B.coe - 1) * (2 * h + 1))
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length ≤ 2 * h)
    (hApath : A.verts ∩ p.toSubgraph.verts = {u}) (hBpath : B.verts ∩ p.toSubgraph.verts = {v}) :
    (A ⊔ p.toSubgraph ⊔ B).coe.Connected ∧
      1 ≤ cycleRank (A ⊔ p.toSubgraph ⊔ B).coe ∧
      cycleRank (A ⊔ p.toSubgraph ⊔ B).coe ≤ R ∧
      Nat.card (A ⊔ p.toSubgraph ⊔ B).edgeSet ≤
        (2 * cycleRank (A ⊔ p.toSubgraph ⊔ B).coe - 1) * (2 * h + 1) := by
  obtain ⟨hMc, hMr, hMe, _⟩ := merge_subgraphs_along_path G A B hAc hBc hAB p hp hApath hBpath
  have hcoef : (2 * cycleRank A.coe - 1) + (2 * cycleRank B.coe - 1) + 1 =
      2 * (cycleRank A.coe + cycleRank B.coe) - 1 := by omega
  have hsize : Nat.card (A ⊔ p.toSubgraph ⊔ B).edgeSet ≤
      (2 * cycleRank (A ⊔ p.toSubgraph ⊔ B).coe - 1) * (2 * h + 1) := by
    rw [hMr, hMe, ← hcoef, Nat.add_mul, Nat.add_mul, one_mul]
    omega
  have hbudget : Nat.card (A ⊔ p.toSubgraph ⊔ B).edgeSet ≤ (4 * R - 1) * (2 * h + 1) := by
    apply hsize.trans
    apply Nat.mul_le_mul_right
    omega
  exact ⟨hMc, by omega,
    subgraph_rank_le_of_no_witness G R _ hno _ hMc hbudget, hsize⟩

end ErdosGyarfas
