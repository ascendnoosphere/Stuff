import ErdosGyarfas.KernelChains

/-! The incidence multigraph and positive integral lengths of the suppressed core. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

/-- Each edge has two incident darts. A loop has two darts at the same vertex. -/
structure WeightedMultigraph (V D E : Type*) where
  source : D → V
  edge : D → E
  length : E → ℕ
  two_ends : ∀ e, Nat.card {d // edge d = e} = 2
  length_pos : ∀ e, 0 < length e

namespace WeightedMultigraph

variable {V D E : Type*}

/-- Traversing an edge relates its two incident vertices, including a loop. -/
def Adj (M : WeightedMultigraph V D E) (u v : V) : Prop :=
  ∃ d e : D, M.source d = u ∧ M.source e = v ∧ M.edge d = M.edge e

def Reachable (M : WeightedMultigraph V D E) (u v : V) : Prop :=
  Relation.ReflTransGen M.Adj u v

def Connected (M : WeightedMultigraph V D E) : Prop :=
  Nonempty V ∧ ∀ u v : V, M.Reachable u v

noncomputable def degree {V D E : Type*} (M : WeightedMultigraph V D E) (v : V) : ℕ :=
  Nat.card {d // M.source d = v}

noncomputable def selectedDegree (M : WeightedMultigraph V D E) (S : Finset E) (v : V) : ℕ :=
  Nat.card {d // M.source d = v ∧ M.edge d ∈ S}

def selectedAdj (M : WeightedMultigraph V D E) (S : Finset E) (u v : V) : Prop :=
  ∃ d e : D, M.source d = u ∧ M.source e = v ∧ M.edge d = M.edge e ∧ M.edge d ∈ S

def selectedReachable (M : WeightedMultigraph V D E) (S : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (M.selectedAdj S) u v

/-- A multigraph cycle is a nonempty connected edge set with degree two at every incident vertex. -/
def IsCycle (M : WeightedMultigraph V D E) (S : Finset E) : Prop :=
  S.Nonempty ∧ (∀ v, M.selectedDegree S v = 0 ∨ M.selectedDegree S v = 2) ∧
    ∀ d e : D, M.edge d ∈ S → M.edge e ∈ S →
      M.selectedReachable S (M.source d) (M.source e)

end WeightedMultigraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev KernelVertex := {v : V // G.degree v = 3}
abbrev KernelDart := {d : G.Dart // G.degree d.fst = 3}
abbrev KernelEdge := (kernelChainGraph G).ConnectedComponent

def kernelSource (d : KernelDart G) : KernelVertex G := ⟨d.val.fst, d.property⟩
def kernelEdge (d : KernelDart G) : KernelEdge G := (kernelChainGraph G).connectedComponentMk d.val

theorem kernelEdge_fiber_card (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (c : KernelEdge G) : Nat.card {d : KernelDart G // kernelEdge G d = c} = 2 := by
  let e : {d : KernelDart G // kernelEdge G d = c} ≃
      {d : c.supp // G.degree d.val.fst = 3} := {
    toFun := fun d => ⟨⟨d.val.val, d.property⟩, d.val.property⟩
    invFun := fun d => ⟨⟨d.val.val, d.property⟩, d.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (kernelChainGraph_two_ends G hc hd hb c)

theorem kernelSource_fiber_card (v : KernelVertex G) :
    Nat.card {d : KernelDart G // kernelSource G d = v} = 3 := by
  classical
  let e : {d : KernelDart G // kernelSource G d = v} ≃ G.neighborSet v.val := {
    toFun := fun d => ⟨d.val.val.snd, Eq.mp
      (congrArg (fun w : V => G.Adj w d.val.val.snd) (congrArg Subtype.val d.property))
      d.val.val.adj⟩
    invFun := fun w => ⟨⟨⟨(v.val, w.val), w.property⟩, v.property⟩, rfl⟩
    left_inv := by
      intro d
      apply Subtype.ext
      apply Subtype.ext
      apply Dart.ext
      exact Prod.ext (congrArg Subtype.val d.property).symm rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact v.property

omit [Fintype V] in
theorem exists_dart_of_edge (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
  have hall : ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ d : G.Dart, d.edge = e := by
    intro e
    induction e using Sym2.ind with
    | h u v => intro h; exact ⟨⟨(u, v), h⟩, rfl⟩
  exact hall e.val e.property

noncomputable def kernelEdgeLabel (e : G.edgeSet) : KernelEdge G :=
  (kernelChainGraph G).connectedComponentMk (Classical.choose (exists_dart_of_edge G e))

theorem kernelEdgeLabel_dart (d : G.Dart) :
    kernelEdgeLabel G ⟨d.edge, d.edge_mem⟩ = (kernelChainGraph G).connectedComponentMk d := by
  let e := Classical.choose (exists_dart_of_edge G ⟨d.edge, d.edge_mem⟩)
  have he : e.edge = d.edge := Classical.choose_spec (exists_dart_of_edge G ⟨d.edge, d.edge_mem⟩)
  rcases (dart_edge_eq_iff e d).mp he with he | he
  · exact congrArg (kernelChainGraph G).connectedComponentMk he
  · change (kernelChainGraph G).connectedComponentMk e = _
    rw [he]
    exact ConnectedComponent.sound (show (kernelChainGraph G).Adj d.symm d from
      Or.inl (by simp)).reachable

noncomputable def kernelLength (c : KernelEdge G) : ℕ :=
  (univ.filter fun e : G.edgeSet => kernelEdgeLabel G e = c).card

theorem kernelLength_pos (c : KernelEdge G) : 0 < kernelLength G c := by
  classical
  apply card_pos.mpr
  refine ⟨⟨c.out.edge, c.out.edge_mem⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rw [kernelEdgeLabel_dart]
  exact c.out_eq

theorem sum_kernelLength [Fintype (KernelEdge G)] : ∑ c : KernelEdge G, kernelLength G c = Nat.card G.edgeSet := by
  classical
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv (kernelEdgeLabel G))
  rw [Fintype.card_sigma] at he
  simpa only [kernelLength, Fintype.card_subtype, Nat.card_eq_fintype_card] using he

noncomputable def cubicKernel (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3) :
    WeightedMultigraph (KernelVertex G) (KernelDart G) (KernelEdge G) where
  source := kernelSource G
  edge := kernelEdge G
  length := kernelLength G
  two_ends := kernelEdge_fiber_card G hc hd hb
  length_pos := kernelLength_pos G

theorem cubicKernel_degree (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (v : KernelVertex G) : (cubicKernel G hc hd hb).degree v = 3 :=
  kernelSource_fiber_card G v

theorem kernel_card_vertices (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (R : ℕ) (hr : cycleRank G = R + 1) :
    Nat.card (KernelVertex G) = 2 * R := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, degree_three_card G hc hd, hr]
  simp

theorem kernel_card_edges (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (R : ℕ) (hr : cycleRank G = R + 1) : Nat.card (KernelEdge G) = 3 * R := by
  classical
  have hsource := Fintype.card_congr (Equiv.sigmaFiberEquiv (kernelSource G))
  have hedge := Fintype.card_congr (Equiv.sigmaFiberEquiv (kernelEdge G))
  have hs (v : KernelVertex G) : Fintype.card {d : KernelDart G // kernelSource G d = v} = 3 := by
    rw [← Nat.card_eq_fintype_card]; exact kernelSource_fiber_card G v
  have he (c : KernelEdge G) : Fintype.card {d : KernelDart G // kernelEdge G d = c} = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact kernelEdge_fiber_card G hc hd hb c
  rw [Fintype.card_sigma] at hsource hedge
  simp only [hs, he, sum_const, card_univ, smul_eq_mul] at hsource hedge
  have hv := kernel_card_vertices G hc hd R hr
  rw [Nat.card_eq_fintype_card] at hv ⊢
  omega

theorem kernel_component_reachable (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (d e : KernelDart G) (he : kernelEdge G d = kernelEdge G e) :
    (cubicKernel G hc hd hb).Reachable (kernelSource G d) (kernelSource G e) :=
  Relation.ReflTransGen.single ⟨d, e, rfl, rfl, he⟩

theorem kernel_same_source_reachable (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3)
    (a b : G.Dart) (hab : a.fst = b.fst)
    (d e : KernelDart G)
    (had : (kernelChainGraph G).connectedComponentMk a = kernelEdge G d)
    (hbe : (kernelChainGraph G).connectedComponentMk b = kernelEdge G e) :
    (cubicKernel G hc hd hb).Reachable (kernelSource G d) (kernelSource G e) := by
  rcases hd a.fst with htwo | hthree
  · have hcpt : (kernelChainGraph G).connectedComponentMk a =
        (kernelChainGraph G).connectedComponentMk b := by
      by_cases heq : a = b
      · rw [heq]
      · exact ConnectedComponent.sound (show (kernelChainGraph G).Adj a b from
          Or.inr ⟨hab, heq, htwo⟩).reachable
    exact kernel_component_reachable G hc hd hb d e (had.symm.trans (hcpt.trans hbe))
  · let a' : KernelDart G := ⟨a, hthree⟩
    let b' : KernelDart G := ⟨b, by rw [← hab]; exact hthree⟩
    have hsource : kernelSource G a' = kernelSource G b' := Subtype.ext hab
    have hda := kernel_component_reachable G hc hd hb d a' had.symm
    have hbe' := kernel_component_reachable G hc hd hb b' e hbe
    rw [hsource] at hda
    exact hda.trans hbe'

/-- Paths in the original core connect all vertices of the incidence multigraph. -/
theorem cubicKernel_connected (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hb : ∃ v, G.degree v = 3) :
    (cubicKernel G hc hd hb).Connected := by
  classical
  refine ⟨by obtain ⟨v, hv⟩ := hb; exact ⟨⟨v, hv⟩⟩, ?_⟩
  have lift : ∀ {u v : V} (p : G.Walk u v) (a b : G.Dart), a.fst = u → b.fst = v →
      ∀ d e : KernelDart G,
        (kernelChainGraph G).connectedComponentMk a = kernelEdge G d →
        (kernelChainGraph G).connectedComponentMk b = kernelEdge G e →
        (cubicKernel G hc hd hb).Reachable (kernelSource G d) (kernelSource G e) := by
    intro u v p
    induction p with
    | nil =>
      intro a b ha hb' d e had hbe
      exact kernel_same_source_reachable G hc hd hb a b (ha.trans hb'.symm) d e had hbe
    | @cons u v w huv p ih =>
      intro a b ha hb' d e had hbe
      let f : G.Dart := ⟨(u, v), huv⟩
      obtain ⟨t, ht, ht3⟩ := kernelChainGraph_reachable_branch G hc hd hb f
      let t' : KernelDart G := ⟨t, ht3⟩
      have hft : (kernelChainGraph G).connectedComponentMk f = kernelEdge G t' :=
        ConnectedComponent.sound ht
      have hflip : (kernelChainGraph G).connectedComponentMk f.symm =
          (kernelChainGraph G).connectedComponentMk f :=
        ConnectedComponent.sound (show (kernelChainGraph G).Adj f.symm f from
          Or.inl (by simp)).reachable
      have hdt := kernel_same_source_reachable G hc hd hb a f ha d t' had hft
      exact hdt.trans (ih f.symm b rfl hb' t' e (hflip.trans hft) hbe)
  intro u v
  obtain ⟨wu, hwu⟩ : (G.neighborSet u.val).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    change Nat.card (G.neighborSet u.val) ≠ 0
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, u.property]
    decide
  obtain ⟨wv, hwv⟩ : (G.neighborSet v.val).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    change Nat.card (G.neighborSet v.val) ≠ 0
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, v.property]
    decide
  let a : G.Dart := ⟨(u.val, wu), hwu⟩
  let b : G.Dart := ⟨(v.val, wv), hwv⟩
  let d : KernelDart G := ⟨a, u.property⟩
  let e : KernelDart G := ⟨b, v.property⟩
  obtain ⟨p⟩ := hc u.val v.val
  exact lift p a b rfl rfl d e rfl rfl

end ErdosGyarfas
