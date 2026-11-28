import ErdosGyarfas.KernelExpansion

/-! Connected two-regular edge sets in the weighted kernel expand to simple cycles. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev SimpleCycleSubgraph :=
  {C : G.Subgraph // ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.toSubgraph = C}

noncomputable def kernelExpansion_neighborEquiv (S : Finset (KernelEdge G)) (v : KernelVertex G) :
    (kernelExpansion G S).neighborSet v.val ≃
      {d : KernelDart G // kernelSource G d = v ∧ kernelEdge G d ∈ S} where
  toFun w := ⟨⟨⟨(v.val, w.val), (kernelExpansion G S).adj_sub w.property⟩, v.property⟩,
    rfl, (kernelExpansion_dart G S _).mp w.property⟩
  invFun d := ⟨d.val.val.snd, by
    have hh := (kernelExpansion_dart G S d.val.val).mpr d.property.2
    exact Eq.mp (congrArg (fun u : V => (kernelExpansion G S).Adj u d.val.val.snd)
      (congrArg Subtype.val d.property.1)) hh⟩
  left_inv _ := rfl
  right_inv d := by
    apply Subtype.ext
    apply Subtype.ext
    apply Dart.ext
    exact Prod.ext (congrArg Subtype.val d.property.1).symm rfl

theorem kernelExpansion_branch_degree (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (S : Finset (KernelEdge G)) (v : KernelVertex G) :
    Nat.card ((kernelExpansion G S).neighborSet v.val) = (cubicKernel G hc hd hb).selectedDegree S v :=
  Nat.card_congr (kernelExpansion_neighborEquiv G S v)

theorem kernelExpansion_degree_two (S : Finset (KernelEdge G)) (v : V)
    (hv : G.degree v = 2) (hmem : v ∈ (kernelExpansion G S).verts) :
    Nat.card ((kernelExpansion G S).neighborSet v) = 2 := by
  classical
  obtain ⟨w, hvw, hwS⟩ := hmem
  let a : G.Dart := ⟨(v, w), hvw⟩
  have heq : (kernelExpansion G S).neighborSet v = G.neighborSet v := by
    apply Set.Subset.antisymm ((kernelExpansion G S).neighborSet_subset v)
    intro z hz
    let b : G.Dart := ⟨(v, z), hz⟩
    have hcomp : (kernelChainGraph G).connectedComponentMk a =
        (kernelChainGraph G).connectedComponentMk b := by
      by_cases he : a = b
      · rw [he]
      · exact ConnectedComponent.sound (show (kernelChainGraph G).Adj a b from
          Or.inr ⟨rfl, he, hv⟩).reachable
    apply (kernelExpansion_dart G S b).mpr
    rw [← hcomp, ← kernelEdgeLabel_dart G a]
    exact hwS
  rw [heq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, hv]

/-- Every chain walk projects to a walk in its selected expansion. -/
theorem kernelChain_reachable_expansion (S : Finset (KernelEdge G))
    (a b : G.Dart) (ha : (kernelChainGraph G).connectedComponentMk a ∈ S)
    (hab : (kernelChainGraph G).Reachable a b) :
    (kernelExpansion G S).spanningCoe.Reachable a.fst b.fst := by
  classical
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact Reachable.refl _
  | @cons a c b hac p ih =>
    have heq := ConnectedComponent.sound hac.reachable
    have hc : (kernelChainGraph G).connectedComponentMk c ∈ S := heq ▸ ha
    have hstep : (kernelExpansion G S).spanningCoe.Reachable a.fst c.fst := by
      rcases hac with rfl | ⟨hf, _, _⟩
      · exact (show (kernelExpansion G S).spanningCoe.Adj a.fst a.snd from
          (kernelExpansion_dart G S a).mpr ha).reachable
      · rw [hf]
    exact hstep.trans (ih hc)

theorem kernel_selectedReachable_expansion (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (S : Finset (KernelEdge G)) {u v : KernelVertex G}
    (h : (cubicKernel G hc hd hb).selectedReachable S u v) :
    (kernelExpansion G S).spanningCoe.Reachable u.val v.val := by
  induction h with
  | refl => exact Reachable.refl _
  | @tail v w _ hstep ih =>
    obtain ⟨d, e, hd, he, hde, hS⟩ := hstep
    subst v w
    exact ih.trans (kernelChain_reachable_expansion G S d.val e.val hS
      (ConnectedComponent.exact hde))

/-- Connected kernel edges have a connected expansion on their incident vertices. -/
theorem kernel_cycle_expansion_connected (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (S : Finset (KernelEdge G)) (hS : (cubicKernel G hc hd hb).IsCycle S) :
    (kernelExpansion G S).coe.Connected := by
  classical
  have hreach (v w : V) (hv : v ∈ (kernelExpansion G S).verts)
      (hw : w ∈ (kernelExpansion G S).verts) :
      (kernelExpansion G S).spanningCoe.Reachable v w := by
    obtain ⟨v', hvv', hvS⟩ := hv
    obtain ⟨w', hww', hwS⟩ := hw
    let a : G.Dart := ⟨(v, v'), hvv'⟩
    let b : G.Dart := ⟨(w, w'), hww'⟩
    obtain ⟨d, had, hd3⟩ := kernelChainGraph_reachable_branch G hc hd hb a
    obtain ⟨e, hbe, he3⟩ := kernelChainGraph_reachable_branch G hc hd hb b
    let d' : KernelDart G := ⟨d, hd3⟩
    let e' : KernelDart G := ⟨e, he3⟩
    have haS : (kernelChainGraph G).connectedComponentMk a ∈ S := by
      rw [← kernelEdgeLabel_dart G a]; exact hvS
    have hbS : (kernelChainGraph G).connectedComponentMk b ∈ S := by
      rw [← kernelEdgeLabel_dart G b]; exact hwS
    have hdS : kernelEdge G d' ∈ S := by
      change (kernelChainGraph G).connectedComponentMk d ∈ S
      rw [← ConnectedComponent.sound had]; exact haS
    have heS : kernelEdge G e' ∈ S := by
      change (kernelChainGraph G).connectedComponentMk e ∈ S
      rw [← ConnectedComponent.sound hbe]; exact hbS
    exact (kernelChain_reachable_expansion G S a d haS had).trans
      ((kernel_selectedReachable_expansion G hc hd hb S (hS.2.2 d' e' hdS heS)).trans
        (kernelChain_reachable_expansion G S b e hbS hbe).symm)
  have hn : (kernelExpansion G S).verts.Nonempty := by
    obtain ⟨c, hcS⟩ := hS.1
    have ha : (kernelExpansion G S).Adj c.out.fst c.out.snd :=
      (kernelExpansion_dart G S c.out).mpr (by
        have hh : (kernelChainGraph G).connectedComponentMk c.out = c := c.out_eq
        exact Eq.mpr (congrArg (fun t : KernelEdge G => t ∈ S) hh) hcS)
    exact ⟨c.out.fst, (kernelExpansion G S).edge_vert ha⟩
  let C := kernelExpansion G S
  have lift : ∀ {u v : V} (p : C.spanningCoe.Walk u v),
      ∀ hu : u ∈ C.verts, ∀ hv : v ∈ C.verts, C.coe.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v p
    induction p with
    | nil => intro hu hv; exact Reachable.refl _
    | @cons u w v huw p ih =>
      intro hu hv
      have hw : w ∈ C.verts := C.edge_vert huw.symm
      exact (show C.coe.Adj ⟨u, hu⟩ ⟨w, hw⟩ from huw).reachable.trans (ih hw hv)
  letI : Nonempty C.verts := hn.to_subtype
  refine ⟨?_⟩
  exact fun u v => by
    obtain ⟨p⟩ := hreach u.val v.val u.property v.property
    exact lift p u.property v.property

theorem kernel_cycle_expansion_degree (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (S : Finset (KernelEdge G)) (hS : (cubicKernel G hc hd hb).IsCycle S)
    (v : V) (hv : v ∈ (kernelExpansion G S).verts) :
    Nat.card ((kernelExpansion G S).neighborSet v) = 2 := by
  classical
  rcases hd v with htwo | hthree
  · exact kernelExpansion_degree_two G S v htwo hv
  · let v' : KernelVertex G := ⟨v, hthree⟩
    have he := kernelExpansion_branch_degree G hc hd hb S v'
    rcases hS.2.1 v' with hz | ht
    · obtain ⟨w, hvw, hwS⟩ := hv
      let d : KernelDart G := ⟨⟨(v, w), hvw⟩, hthree⟩
      have hm : kernelEdge G d ∈ S := by
        change (kernelChainGraph G).connectedComponentMk d.val ∈ S
        rw [← kernelEdgeLabel_dart G d.val]; exact hwS
      have hn : Nonempty {d : KernelDart G // kernelSource G d = v' ∧ kernelEdge G d ∈ S} :=
        ⟨⟨d, rfl, hm⟩⟩
      letI := hn
      have hpos : 0 < Nat.card {d : KernelDart G // kernelSource G d = v' ∧ kernelEdge G d ∈ S} :=
        Nat.card_pos
      change 0 < (cubicKernel G hc hd hb).selectedDegree S v' at hpos
      omega
    · exact he.trans ht

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
/-- A finite connected two-regular subgraph is the edge and vertex support of a simple cycle. -/
theorem exists_cycle_of_connected_two_regular (C : G.Subgraph) (hc : C.coe.Connected)
    (hdeg : ∀ v ∈ C.verts, Nat.card (C.neighborSet v) = 2) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.toSubgraph = C := by
  classical
  let H := C.coe
  have hdegree (w : C.verts) : H.degree w = 2 :=
    (subgraph_coe_degree_eq_neighbor_card G C w).trans (hdeg w w.property)
  have hcycles : H.IsCycles := by
    intro w _
    change Nat.card (H.neighborSet w) = 2
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, hdegree]
  let u : C.verts := Classical.choice hc.nonempty
  have hn : (H.neighborSet u).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    change Nat.card (H.neighborSet u) ≠ 0
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, hdegree]
    decide
  obtain ⟨p, hp, _⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk u) (by rfl) hn
  have htop : p.toSubgraph = ⊤ := by
    apply subgraph_eq_of_neighbor_card H _ ⊤ le_top
      ((Subgraph.topIso (G := H)).connected_iff.mpr hc) ⟨u, by simp⟩
    intro w hw
    rw [cycle_subgraph_neighbor_card H p hp w hw]
    change 2 = Nat.card (H.neighborSet w)
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, hdegree]
  refine ⟨u.val, p.map C.hom, hp.map Subtype.val_injective, ?_⟩
  rw [Walk.toSubgraph_map, htop, Subgraph.map_hom_top]

/-- Every kernel cycle expands to an original simple cycle of the same weighted length. -/
theorem kernel_cycle_expands (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (S : Finset (KernelEdge G)) (hS : (cubicKernel G hc hd hb).IsCycle S) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.toSubgraph = kernelExpansion G S ∧
      p.length = ∑ c ∈ S, kernelLength G c := by
  obtain ⟨v, p, hp, hgraph⟩ := exists_cycle_of_connected_two_regular G (kernelExpansion G S)
    (kernel_cycle_expansion_connected G hc hd hb S hS)
    (kernel_cycle_expansion_degree G hc hd hb S hS)
  refine ⟨v, p, hp, hgraph, ?_⟩
  rw [← kernelExpansion_edge_card, ← hgraph, trail_subgraph_edge_card G p hp.isTrail]

theorem kernel_selected_same_source (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (S : Finset (KernelEdge G)) (a b : G.Dart) (hab : a.fst = b.fst)
    (d e : KernelDart G)
    (had : (kernelChainGraph G).connectedComponentMk a = kernelEdge G d)
    (hbe : (kernelChainGraph G).connectedComponentMk b = kernelEdge G e)
    (hdS : kernelEdge G d ∈ S) (heS : kernelEdge G e ∈ S) :
    (cubicKernel G hc hd hb).selectedReachable S (kernelSource G d) (kernelSource G e) := by
  rcases hd a.fst with htwo | hthree
  · have hcpt : (kernelChainGraph G).connectedComponentMk a =
        (kernelChainGraph G).connectedComponentMk b := by
      by_cases heq : a = b
      · rw [heq]
      · exact ConnectedComponent.sound (show (kernelChainGraph G).Adj a b from
          Or.inr ⟨hab, heq, htwo⟩).reachable
    exact Relation.ReflTransGen.single ⟨d, e, rfl, rfl, had.symm.trans (hcpt.trans hbe), hdS⟩
  · let a' : KernelDart G := ⟨a, hthree⟩
    let b' : KernelDart G := ⟨b, by rw [← hab]; exact hthree⟩
    have hsource : kernelSource G a' = kernelSource G b' := Subtype.ext hab
    have hda : (cubicKernel G hc hd hb).selectedReachable S (kernelSource G d) (kernelSource G a') :=
      Relation.ReflTransGen.single ⟨d, a', rfl, rfl, had.symm, hdS⟩
    have hbe' : (cubicKernel G hc hd hb).selectedReachable S (kernelSource G b') (kernelSource G e) :=
      Relation.ReflTransGen.single ⟨b', e, rfl, rfl, hbe, by change (kernelChainGraph G).connectedComponentMk b ∈ S; rw [hbe]; exact heS⟩
    rw [hsource] at hda
    exact hda.trans hbe'

theorem kernel_expansion_connected_selected (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (S : Finset (KernelEdge G)) (hC : (kernelExpansion G S).coe.Connected)
    (d e : KernelDart G) (hdS : kernelEdge G d ∈ S) (heS : kernelEdge G e ∈ S) :
    (cubicKernel G hc hd hb).selectedReachable S (kernelSource G d) (kernelSource G e) := by
  classical
  let C := kernelExpansion G S
  have lift : ∀ {u v : C.verts} (p : C.coe.Walk u v) (a b : G.Dart),
      a.fst = u.val → b.fst = v.val → ∀ d e : KernelDart G,
        (kernelChainGraph G).connectedComponentMk a = kernelEdge G d →
        (kernelChainGraph G).connectedComponentMk b = kernelEdge G e →
        kernelEdge G d ∈ S → kernelEdge G e ∈ S →
        (cubicKernel G hc hd hb).selectedReachable S (kernelSource G d) (kernelSource G e) := by
    intro u v p
    induction p with
    | nil =>
      intro a b ha hb' d e had hbe hdS heS
      exact kernel_selected_same_source G hc hd hb S a b (ha.trans hb'.symm) d e had hbe hdS heS
    | @cons u v w huv p ih =>
      intro a b ha hb' d e had hbe hdS heS
      let f : G.Dart := ⟨(u.val, v.val), C.adj_sub huv⟩
      obtain ⟨t, ht, ht3⟩ := kernelChainGraph_reachable_branch G hc hd hb f
      let t' : KernelDart G := ⟨t, ht3⟩
      have hft : (kernelChainGraph G).connectedComponentMk f = kernelEdge G t' :=
        ConnectedComponent.sound ht
      have hflip : (kernelChainGraph G).connectedComponentMk f.symm =
          (kernelChainGraph G).connectedComponentMk f :=
        ConnectedComponent.sound (show (kernelChainGraph G).Adj f.symm f from
          Or.inl (by simp)).reachable
      have htS : kernelEdge G t' ∈ S := by
        rw [← hft]
        exact (kernelExpansion_dart G S f).mp huv
      have hdt := kernel_selected_same_source G hc hd hb S a f ha d t' had hft hdS htS
      exact hdt.trans (ih f.symm b rfl hb' t' e (hflip.trans hft) hbe htS heS)
  have hdC : d.val.fst ∈ C.verts := C.edge_vert ((kernelExpansion_dart G S d.val).mpr hdS)
  have heC : e.val.fst ∈ C.verts := C.edge_vert ((kernelExpansion_dart G S e.val).mpr heS)
  obtain ⟨p⟩ := hC ⟨d.val.fst, hdC⟩ ⟨e.val.fst, heC⟩
  exact lift p d.val e.val rfl rfl d e rfl rfl hdS heS

/-- Every original simple cycle suppresses to a connected two-regular kernel edge set. -/
theorem cycle_suppresses_to_kernel (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    (cubicKernel G hc hd hb).IsCycle (cycleKernelEdges G p) := by
  classical
  let S := cycleKernelEdges G p
  have hgraph : kernelExpansion G S = p.toSubgraph := cycle_kernelExpansion G p hp
  refine ⟨?_, ?_, ?_⟩
  · have hn : (p.toSubgraph.neighborSet v).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      change Nat.card (p.toSubgraph.neighborSet v) ≠ 0
      rw [cycle_subgraph_neighbor_card G p hp v (by simp)]
      decide
    obtain ⟨w, hw⟩ := hn
    have he : s(v, w) ∈ (kernelExpansion G S).edgeSet := by rw [hgraph]; exact hw
    exact ⟨_, (kernelExpansion_edge G S ⟨s(v, w), p.toSubgraph.adj_sub hw⟩).mp he⟩
  · intro w
    rw [← kernelExpansion_branch_degree G hc hd hb S w, hgraph]
    by_cases hw : w.val ∈ p.toSubgraph.verts
    · exact Or.inr (cycle_subgraph_neighbor_card G p hp w.val hw)
    · left
      have he : p.toSubgraph.neighborSet w.val = ∅ := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        intro z hz
        exact hw (p.toSubgraph.edge_vert hz)
      rw [he]; simp
  · intro d e hdS heS
    apply kernel_expansion_connected_selected G hc hd hb S _ d e hdS heS
    rw [hgraph]
    exact p.toSubgraph_connected.coe

/-- Suppression and expansion are inverse on undirected simple cycles. -/
noncomputable def kernelCycleEquiv (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3) :
    {S : Finset (KernelEdge G) // (cubicKernel G hc hd hb).IsCycle S} ≃
      SimpleCycleSubgraph G := by
  classical
  apply Equiv.ofBijective (fun S =>
    ⟨kernelExpansion G S.val, by
      obtain ⟨v, p, hp, hgraph, _⟩ := kernel_cycle_expands G hc hd hb S.val S.property
      exact ⟨v, p, hp, hgraph⟩⟩)
  constructor
  · intro S T he
    exact Subtype.ext (kernelExpansion_injective G (congrArg Subtype.val he))
  · rintro ⟨C, v, p, hp, hgraph⟩
    refine ⟨⟨cycleKernelEdges G p, cycle_suppresses_to_kernel G hc hd hb p hp⟩, ?_⟩
    exact Subtype.ext ((cycle_kernelExpansion G p hp).trans hgraph)

end ErdosGyarfas
