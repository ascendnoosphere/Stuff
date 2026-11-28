import ErdosGyarfas.CycleSums
import ErdosGyarfas.CoreForestWalks

/-! Each undirected simple cycle has exactly two rooted orientations. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem walk_snd_map {W : Type*} {H : SimpleGraph W} (f : G →g H)
    {u v : V} (p : G.Walk u v) : (p.map f).snd = f p.snd := by
  cases p with
  | nil => rfl
  | cons h p => simp only [Walk.map_cons, Walk.snd_cons]

theorem nonbacktracking_tail_eq_of_degree_le_two
    (hd : ∀ v, Nat.card (G.neighborSet v) ≤ 2)
    {u v z : V} (huv : G.Adj u v) (p q : G.Walk v z)
    (hp : Nonbacktracking (Walk.cons huv p)) (hq : Nonbacktracking (Walk.cons huv q))
    (hlen : p.length = q.length) : p = q := by
  classical
  induction p generalizing u with
  | nil => cases q <;> simp_all
  | @cons v w z hvw p ih =>
    cases q with
    | nil => simp at hlen
    | @cons v w' z hvw' q =>
      have huw : u ≠ w := hp.1
      have he : G.neighborSet v = {u, w} := by
        apply (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
        · intro a ha
          rcases ha with rfl | ha
          · exact huv.symm
          · have hew : a = w := ha
            exact hew ▸ hvw
        · rw [Set.ncard_pair huw]
          exact hd v
      have hw' : w' ∈ ({u, w} : Set V) := he ▸ hvw'
      rcases hw' with hw' | hw'
      · exact (hq.1 hw'.symm).elim
      · have hww : w' = w := hw'
        subst w'
        exact congrArg (Walk.cons hvw) (ih hvw q hp.tail hq.tail (by simpa only [Walk.length_cons, Nat.add_right_cancel_iff] using hlen))

theorem nonbacktracking_eq_of_snd_of_degree_le_two
    (hd : ∀ v, Nat.card (G.neighborSet v) ≤ 2)
    {u v : V} (p q : G.Walk u v) (hp : Nonbacktracking p) (hq : Nonbacktracking q)
    (hlen : p.length = q.length) (hsnd : p.snd = q.snd) : p = q := by
  cases p with
  | nil => cases q <;> simp_all
  | @cons u w v huw p =>
    cases q with
    | nil => simp at hlen
    | @cons u w' v huw' q =>
      have hww : w = w' := by simpa only [Walk.snd_cons] using hsnd
      subst w'
      exact congrArg (Walk.cons huw) (nonbacktracking_tail_eq_of_degree_le_two G hd huw p q hp hq
        (by simpa only [Walk.length_cons, Nat.add_right_cancel_iff] using hlen))

theorem cycle_walk_eq_of_snd {v : V} (p q : G.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (hgraph : p.toSubgraph = q.toSubgraph) (hsnd : p.snd = q.snd) : p = q := by
  classical
  let C := p.toSubgraph
  obtain ⟨a, ha⟩ := exists_walk_lift_to_subgraph G C p le_rfl
  obtain ⟨b, hb⟩ := exists_walk_lift_to_subgraph G C q hgraph.symm.le
  have hd (w : C.verts) : Nat.card (C.coe.neighborSet w) ≤ 2 := by
    rw [Nat.card_congr (Subgraph.coeNeighborSetEquiv w)]
    exact (cycle_subgraph_neighbor_card G p hp w w.property).le
  have hna : Nonbacktracking a := (nonbacktracking_map_iff C.hom Subtype.val_injective a).mp
    (Eq.mpr (congrArg (fun r : G.Walk v v => Nonbacktracking r) ha) (isCycle_nonbacktracking hp))
  have hnb : Nonbacktracking b := (nonbacktracking_map_iff C.hom Subtype.val_injective b).mp
    (Eq.mpr (congrArg (fun r : G.Walk v v => Nonbacktracking r) hb) (isCycle_nonbacktracking hq))
  have hlen : p.length = q.length := by
    rw [← trail_subgraph_edge_card G p hp.isTrail, ← trail_subgraph_edge_card G q hq.isTrail, hgraph]
  have hlenab : a.length = b.length := by
    have hla := congrArg Walk.length ha
    have hlb := congrArg Walk.length hb
    simpa only [Walk.length_map] using hla.trans (hlen.trans hlb.symm)
  have hsndab : a.snd = b.snd := by
    apply Subtype.ext
    have hsa := congrArg Walk.snd ha
    have hsb := congrArg Walk.snd hb
    simpa only [walk_snd_map] using hsa.trans (hsnd.trans hsb.symm)
  have he := nonbacktracking_eq_of_snd_of_degree_le_two C.coe hd a b hna hnb hlenab hsndab
  exact ha.symm.trans ((congrArg (Walk.map C.hom) he).trans hb)

theorem cycle_walk_eq_or_reverse {v : V} (p q : G.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (hgraph : p.toSubgraph = q.toSubgraph) : q = p ∨ q = p.reverse := by
  classical
  have hne : p.snd ≠ p.penultimate := hp.snd_ne_penultimate
  have hs : p.toSubgraph.neighborSet v = {p.snd, p.penultimate} := by
    apply (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
    · intro w hw
      rcases hw with rfl | hw
      · exact p.toSubgraph_adj_snd hp.not_nil
      · have he : w = p.penultimate := hw
        subst w
        have hh := p.reverse.toSubgraph_adj_snd hp.reverse.not_nil
        simpa only [Walk.toSubgraph_reverse, Walk.snd_reverse] using hh
    · rw [Set.ncard_pair hne]
      exact (cycle_subgraph_neighbor_card G p hp v p.start_mem_verts_toSubgraph).le
  have hqs : q.snd ∈ p.toSubgraph.neighborSet v := by
    rw [hgraph]
    exact q.toSubgraph_adj_snd hq.not_nil
  rw [hs] at hqs
  rcases hqs with he | he
  · exact Or.inl (cycle_walk_eq_of_snd G p q hp hq hgraph he.symm).symm
  · have he' : q.snd = p.penultimate := he
    apply Or.inr
    apply cycle_walk_eq_of_snd G q p.reverse hq hp.reverse
    · rw [Walk.toSubgraph_reverse, hgraph]
    · simpa only [Walk.snd_reverse] using he'

variable [DecidableEq V] [DecidableRel G.Adj]

@[simp] theorem mem_simpleRootedCycles (q : ℕ) (v : V) (p : G.Walk v v) :
    p ∈ simpleRootedCycles G q v ↔ p.length = q ∧ p.IsCycle := by
  simp only [simpleRootedCycles, mem_filter, SimpleGraph.mem_finsetWalkLength_iff]

theorem simpleRootedCycles_card_eq_twice_cycle_subgraphs (L q : ℕ) (hq : q ≤ L) (v : V) :
    (simpleRootedCycles G q v).card = 2 * (shortCycleSubgraphsAt G L v q).card := by
  classical
  let S := shortCycleSubgraphsAt G L v q
  have hrep (C : {C : G.Subgraph // C ∈ S}) :
      ∃ p : G.Walk v v, p.IsCycle ∧ p.toSubgraph = C.val ∧ p.length = q := by
    obtain ⟨hC, hvC, hlen⟩ := (mem_shortCycleSubgraphsAt G L v q C.val).mp C.property
    obtain ⟨p, hp, hgraph, hpLen⟩ := cycle_subgraph_rooted_walk G L C.val hC v hvC
    exact ⟨p, hp, hgraph, hpLen.trans hlen⟩
  choose p hp using hrep
  let orient (C : {C : G.Subgraph // C ∈ S}) (b : Bool) : G.Walk v v :=
    if b then (p C).reverse else p C
  have hmem (C : {C : G.Subgraph // C ∈ S}) (b : Bool) : orient C b ∈ simpleRootedCycles G q v := by
    rw [mem_simpleRootedCycles]
    cases b
    · exact ⟨(hp C).2.2, (hp C).1⟩
    · exact ⟨by simpa only [orient, Bool.true_eq, ↓reduceIte, Walk.length_reverse] using (hp C).2.2, (hp C).1.reverse⟩
  have hgraph (C : {C : G.Subgraph // C ∈ S}) (b : Bool) : (orient C b).toSubgraph = C.val := by
    cases b <;> simp only [orient, Bool.false_eq_true, ↓reduceIte, Walk.toSubgraph_reverse, (hp C).2.1]
  let f : {C : G.Subgraph // C ∈ S} × Bool → {p : G.Walk v v // p ∈ simpleRootedCycles G q v} :=
    fun x => ⟨orient x.1 x.2, hmem x.1 x.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨C, b⟩ ⟨D, d⟩ he
    have hwalk : orient C b = orient D d := congrArg Subtype.val he
    have hCD : C = D := Subtype.ext ((hgraph C b).symm.trans
      ((congrArg Walk.toSubgraph hwalk).trans (hgraph D d)))
    subst D
    cases b <;> cases d
    · rfl
    · exact (isCycle_ne_reverse G (p C) (hp C).1 hwalk).elim
    · exact (isCycle_ne_reverse G (p C) (hp C).1 hwalk.symm).elim
    · rfl
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨hlen, hcycle⟩ := (mem_simpleRootedCycles G q v w.val).mp w.property
    have hCS : w.val.toSubgraph ∈ S := (mem_shortCycleSubgraphsAt G L v q _).mpr
      ⟨⟨v, w.val, hcycle, hlen.trans_le hq, rfl⟩, w.val.start_mem_verts_toSubgraph,
        (trail_subgraph_edge_card G w.val hcycle.isTrail).trans hlen⟩
    let C : {C : G.Subgraph // C ∈ S} := ⟨w.val.toSubgraph, hCS⟩
    rcases cycle_walk_eq_or_reverse G (p C) w.val (hp C).1 hcycle (hp C).2.1 with he | he
    · refine ⟨(C, false), Subtype.ext ?_⟩
      exact he.symm
    · refine ⟨(C, true), Subtype.ext ?_⟩
      exact he.symm
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Nat.mul_comm] using he.symm

/-- Convert rooted cycle sums to undirected cycles, with arbitrary vertex and length weights. -/
theorem simpleRootedCycles_weighted_sum (L : ℕ) (f : ℕ → V → ℝ) :
    (∑ r ∈ range (L + 1), ∑ v : V, ((simpleRootedCycles G r v).card : ℝ) * f r v) =
      2 * ∑ C ∈ shortCycleSubgraphs G L, ∑ v : C.verts, f (Nat.card C.edgeSet) v.val := by
  classical
  have hpoint (v : V) : (∑ r ∈ range (L + 1), ((simpleRootedCycles G r v).card : ℝ) * f r v) =
      2 * ∑ C ∈ (shortCycleSubgraphs G L).filter (fun C => v ∈ C.verts), f (Nat.card C.edgeSet) v := by
    let S := (shortCycleSubgraphs G L).filter fun C => v ∈ C.verts
    have hmap (C : G.Subgraph) (hC : C ∈ S) : Nat.card C.edgeSet ∈ range (L + 1) := by
      have hbounds := shortCycleSubgraph_length_bounds G L C
        ((mem_shortCycleSubgraphs G L C).mp (mem_filter.mp hC).1)
      exact mem_range.mpr (by omega)
    have hfib (r : ℕ) : S.filter (fun C => Nat.card C.edgeSet = r) = shortCycleSubgraphsAt G L v r := by
      ext C
      simp only [S, mem_filter, mem_shortCycleSubgraphs, mem_shortCycleSubgraphsAt, and_assoc]
    have hf := sum_fiberwise_of_maps_to' hmap (fun r => f r v)
    simp only [hfib, sum_const, nsmul_eq_mul] at hf
    change _ = 2 * ∑ C ∈ S, f (Nat.card C.edgeSet) v
    rw [← hf, mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [simpleRootedCycles_card_eq_twice_cycle_subgraphs G L r (by simpa only [mem_range, Nat.lt_succ_iff] using hr) v]
    push_cast
    ring
  calc
    _ = ∑ v : V, ∑ r ∈ range (L + 1), ((simpleRootedCycles G r v).card : ℝ) * f r v := sum_comm
    _ = 2 * ∑ v : V, ∑ C ∈ (shortCycleSubgraphs G L).filter (fun C => v ∈ C.verts), f (Nat.card C.edgeSet) v := by
      simp_rw [hpoint]
      rw [mul_sum]
    _ = 2 * ∑ C ∈ shortCycleSubgraphs G L, ∑ v : V,
        if v ∈ C.verts then f (Nat.card C.edgeSet) v else 0 := by
      congr 1
      simp only [sum_filter]
      exact sum_comm
    _ = _ := by simp_rw [← subgraph_vertex_sum]

end ErdosGyarfas
