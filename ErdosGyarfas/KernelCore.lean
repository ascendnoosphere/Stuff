import ErdosGyarfas.CoreForestWalks
import ErdosGyarfas.SimpleCycleMarking
import ErdosGyarfas.WeightedKernel

/-! Pruning a connected subcubic graph preserves every simple cycle and its length. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A cyclically reduced return cannot enter one of the singly rooted attached trees. -/
theorem cycle_le_rank_preserving_core (hc : G.Connected) (K : G.Subgraph)
    (hKc : K.coe.Connected) (hr : cycleRank K.coe = cycleRank G)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) : p.toSubgraph ≤ K := by
  classical
  obtain ⟨hf, hroots⟩ := coreRemainderForest_of_rank_eq G hc K hKc hr
  have hn := isCycle_nonbacktracking hp
  rcases nonbacktracking_forest_or_core G K hf hroots p hn with ⟨a, ha⟩ | ⟨x, y, a, m, b, _, heq⟩
  · exact (hf a (Walk.IsCycle.of_mapLe _ (ha.symm ▸ hp))).elim
  · obtain ⟨ha, _, hb⟩ := coreWalkFactorization_paths G K hn hf a m b heq
    obtain ⟨root, _, huniq⟩ := hroots v
    have hxy : x = y := Subtype.ext
      ((huniq x.val ⟨x.property, ⟨a.reverse⟩⟩).trans (huniq y.val ⟨y.property, ⟨b⟩⟩).symm)
    subst y
    have hba : b = a.reverse := congrArg Subtype.val (hf.path_unique ⟨b, hb⟩ ⟨a.reverse, ha.reverse⟩)
    subst b
    have hnil : a.Nil := by
      by_contra hnon
      have hrev : ¬ (a.reverse.mapLe (coreRemainderForest_le G K)).Nil := by
        simpa only [Walk.nil_iff_length_eq, Walk.mapLe, Walk.length_map, Walk.length_reverse] using hnon
      have hmap : ¬ (a.mapLe (coreRemainderForest_le G K)).Nil := by
        simpa only [Walk.nil_iff_length_eq, Walk.mapLe, Walk.length_map] using hnon
      have hneq := hp.snd_ne_penultimate
      rw [← heq, snd_append_of_not_nil _ _ hmap,
        penultimate_append_of_not_nil _ _ (by
          intro h
          exact hrev (Walk.nil_append_iff.mp h).2),
        penultimate_append_of_not_nil _ _ hrev] at hneq
      apply hneq
      simp only [Walk.mapLe, ← Walk.reverse_map, Walk.penultimate_reverse]
    have hav : v = x.val := hnil.eq
    have halen : a.length = 0 := Walk.nil_iff_length_eq.mp hnil
    subst v
    have hanil : a = Walk.nil := by cases a <;> simp_all
    subst a
    simp only [Walk.mapLe, Walk.map_nil, Walk.reverse_nil, Walk.nil_append, Walk.append_nil] at heq
    rw [← heq, Walk.toSubgraph_map]
    calc
      _ ≤ Subgraph.map K.hom ⊤ := Subgraph.map_mono le_top
      _ = K := Subgraph.map_hom_top K

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
/-- The pruned core has the original rank and exactly twice the excess rank in branch vertices. -/
theorem exists_subcubic_kernel_core (hc : G.Connected) (hmax : ∀ v, G.degree v ≤ 3)
    (R : ℕ) (hR : 1 ≤ R) (hr : cycleRank G = R + 1) :
    ∃ K : G.Subgraph, K.coe.Connected ∧ cycleRank K.coe = R + 1 ∧
      (∀ v : K.verts, K.coe.degree v = 2 ∨ K.coe.degree v = 3) ∧
      (∃ v : K.verts, K.coe.degree v = 3) ∧
      Nat.card K.edgeSet ≤ Nat.card G.edgeSet ∧
      ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.toSubgraph ≤ K := by
  classical
  have hcyc : ¬ G.IsAcyclic := by
    intro hacyc
    have ht := cycleRank_tree G ⟨hc, hacyc⟩
    omega
  obtain ⟨K, hKc, hmin, hKr⟩ := exists_connected_rank_preserving_core G hc hcyc
  have hdeg (v : K.verts) : K.coe.degree v = 2 ∨ K.coe.degree v = 3 := by
    rw [subgraph_coe_degree_eq_neighbor_card G K v]
    have hlo := hmin v.val v.property
    have hhi : Nat.card (K.neighborSet v.val) ≤ 3 := by
      calc
        _ ≤ Nat.card (G.neighborSet v.val) := Set.ncard_le_ncard (K.neighborSet_subset v.val)
        _ = G.degree v.val := by rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
        _ ≤ 3 := hmax _
    omega
  have hbranch : ∃ v : K.verts, K.coe.degree v = 3 := by
    have hcard := degree_three_card K.coe hKc hdeg
    rw [hKr, hr] at hcard
    have hpos : 0 < (univ.filter fun v : K.verts => K.coe.degree v = 3).card := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    exact ⟨v, (mem_filter.mp hv).2⟩
  exact ⟨K, hKc, hKr.trans hr, hdeg, hbranch,
    Set.ncard_le_ncard (Subgraph.edgeSet_subset K),
    fun v p hp => cycle_le_rank_preserving_core G hc K hKc hKr p hp⟩

end ErdosGyarfas
