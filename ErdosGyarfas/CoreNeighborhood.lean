import ErdosGyarfas.CoreFamilies

/-! Induced neighborhoods of cores, with distance expressed by native graph walks. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def coreNeighborhood (K : G.Subgraph) (h : ℕ) : G.Subgraph :=
  (⊤ : G.Subgraph).induce {v | ∃ u ∈ K.verts, ∃ p : G.Walk u v, p.length ≤ h}

noncomputable def coreDistance (K : G.Subgraph) (v : V) : ℕ :=
  sInf {n | ∃ u ∈ K.verts, ∃ p : G.Walk u v, p.length = n}

omit [Fintype V] in
theorem coreDistance_le_walk (K : G.Subgraph) {u v : V} (hu : u ∈ K.verts) (p : G.Walk u v) :
    coreDistance G K v ≤ p.length := Nat.sInf_le ⟨u, hu, p, rfl⟩

omit [Fintype V] in
theorem coreDistance_spec (K : G.Subgraph) {v : V}
    (hv : ∃ u ∈ K.verts, Nonempty (G.Walk u v)) :
    ∃ u ∈ K.verts, ∃ p : G.Walk u v, p.length = coreDistance G K v := by
  obtain ⟨u, hu, ⟨p⟩⟩ := hv
  exact Nat.sInf_mem (s := {n | ∃ u ∈ K.verts, ∃ p : G.Walk u v, p.length = n})
    ⟨p.length, u, hu, p, rfl⟩

omit [Fintype V] in
theorem coreDistance_zero_of_mem (K : G.Subgraph) {v : V} (hv : v ∈ K.verts) :
    coreDistance G K v = 0 := Nat.eq_zero_of_le_zero (coreDistance_le_walk G K hv Walk.nil)

omit [Fintype V] in
theorem coreDistance_zero_iff (K : G.Subgraph) {v : V}
    (hv : ∃ u ∈ K.verts, Nonempty (G.Walk u v)) : coreDistance G K v = 0 ↔ v ∈ K.verts := by
  refine ⟨?_, coreDistance_zero_of_mem G K⟩
  intro hz
  obtain ⟨u, hu, p, hp⟩ := coreDistance_spec G K hv
  have he : u = v := p.eq_of_length_eq_zero (hp.trans hz)
  exact he ▸ hu

omit [Fintype V] in
theorem mem_coreNeighborhood_iff (K : G.Subgraph) (h : ℕ) {v : V}
    (hv : ∃ u ∈ K.verts, Nonempty (G.Walk u v)) :
    v ∈ (coreNeighborhood G K h).verts ↔ coreDistance G K v ≤ h := by
  constructor
  · rintro ⟨u, hu, p, hp⟩
    exact (coreDistance_le_walk G K hu p).trans hp
  · intro hle
    obtain ⟨u, hu, p, hp⟩ := coreDistance_spec G K hv
    exact ⟨u, hu, p, hp.trans_le hle⟩

omit [Fintype V] in
theorem coreDistance_predecessor (K : G.Subgraph) (h : ℕ) {v : V}
    (hv : v ∈ (coreNeighborhood G K h).verts) (hvK : v ∉ K.verts) :
    ∃ w ∈ (coreNeighborhood G K h).verts, G.Adj v w ∧ coreDistance G K w + 1 = coreDistance G K v := by
  obtain ⟨u₀, hu₀, p₀, hp₀⟩ := hv
  have hreach : ∃ u ∈ K.verts, Nonempty (G.Walk u v) := ⟨u₀, hu₀, ⟨p₀⟩⟩
  obtain ⟨u, hu, p, hp⟩ := coreDistance_spec G K hreach
  have hp' : p.reverse.length = coreDistance G K v := by simpa only [Walk.length_reverse] using hp
  generalize hq : p.reverse = q at hp'
  cases q with
  | nil => exact (hvK hu).elim
  | @cons v w u hvw q =>
    have hlen : q.length + 1 = coreDistance G K v := hp'
    have hwle : coreDistance G K w ≤ q.length := by
      simpa only [Walk.length_reverse] using coreDistance_le_walk G K hu q.reverse
    have hlev : coreDistance G K v ≤ coreDistance G K w + 1 := by
      obtain ⟨r, hr, a, ha⟩ := coreDistance_spec G K ⟨u, hu, ⟨q.reverse⟩⟩
      have hh := coreDistance_le_walk G K hr (a.append (Walk.cons hvw.symm Walk.nil))
      simpa only [Walk.length_append, Walk.length_cons, Walk.length_nil, ha] using hh
    have hvle := (coreDistance_le_walk G K hu₀ p₀).trans hp₀
    refine ⟨w, ⟨u, hu, q.reverse, ?_⟩, hvw, by omega⟩
    simp only [Walk.length_reverse]
    omega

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

omit [Fintype V] in
/-- Before the boundary level, every ambient neighbor lies in the induced buffer. -/
theorem coreNeighborhood_neighborSet_eq (K : G.Subgraph) (h : ℕ) {v : V}
    (hv : v ∈ (coreNeighborhood G K h).verts) (hinner : coreDistance G K v < h) :
    (coreNeighborhood G K h).neighborSet v = G.neighborSet v := by
  have hvN := hv
  obtain ⟨u, hu, p, _⟩ := hv
  obtain ⟨r, hr, q, hq⟩ := coreDistance_spec G K ⟨u, hu, ⟨p⟩⟩
  ext w
  refine ⟨fun hw => (coreNeighborhood G K h).adj_sub hw, fun hw => ?_⟩
  refine ⟨hvN, ⟨r, hr, q.append (Walk.cons hw Walk.nil), ?_⟩, hw⟩
  simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, hq]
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
