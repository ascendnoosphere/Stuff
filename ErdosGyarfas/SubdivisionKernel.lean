import ErdosGyarfas.SubdividedK4

/-! Suppression retains three units of length on each edge of the complete four-vertex kernel. -/

namespace ErdosGyarfas.SubdividedK4

open SimpleGraph Finset

def kernelLeft (i : Fin 6) : Fin 4 := ![0, 0, 0, 1, 1, 2] i

def kernelRight (i : Fin 6) : Fin 4 := ![1, 2, 3, 2, 3, 3] i

def kernelSource (d : Fin 6 × Bool) : Fin 4 := if d.2 then kernelRight d.1 else kernelLeft d.1

noncomputable def kernel : WeightedMultigraph (Fin 4) (Fin 6 × Bool) (Fin 6) where
  source := kernelSource
  edge := Prod.fst
  length := fun _ => 3
  two_ends := by
    intro i
    let e : {d : Fin 6 × Bool // d.1 = i} ≃ Bool := {
      toFun := fun d => d.val.2
      invFun := fun b => ⟨(i, b), rfl⟩
      left_inv := by rintro ⟨⟨j, b⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    rfl
  length_pos := fun _ => by decide

theorem kernel_complete : ∀ u v : Fin 4, u ≠ v ↔
    ∃ i : Fin 6, (kernelLeft i = u ∧ kernelRight i = v) ∨
      (kernelLeft i = v ∧ kernelRight i = u) := by decide

theorem kernel_cubic (v : Fin 4) : kernel.degree v = 3 := by
  unfold WeightedMultigraph.degree
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  revert v
  decide

theorem kernel_connected : kernel.Connected := by
  refine ⟨inferInstance, fun u v => ?_⟩
  by_cases h : u = v
  · subst v; exact Relation.ReflTransGen.refl
  obtain ⟨i, h | h⟩ := (kernel_complete u v).mp h
  · exact Relation.ReflTransGen.single ⟨(i, false), (i, true), h.1, h.2, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(i, true), (i, false), h.2, h.1, rfl⟩

def incidentSide (v : Fin 4) (i : Fin 6) : Bool := if kernelLeft i = v then false else true

theorem kernel_selectedDegree (S : Finset (Fin 6)) (v : Fin 4) :
    kernel.selectedDegree S v = branchDegree S v := by
  unfold WeightedMultigraph.selectedDegree
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hm : ∀ (v : Fin 4) (i : Fin 6),
      (left i = v.castLE (by decide) ∨ right i = v.castLE (by decide)) →
      kernelSource (i, incidentSide v i) = v := by decide
  have hs : ∀ (v : Fin 4) (d : Fin 6 × Bool), kernelSource d = v →
      (left d.1 = v.castLE (by decide) ∨ right d.1 = v.castLE (by decide)) ∧
        d.2 = incidentSide v d.1 := by decide
  symm
  apply card_bij (fun i _ => (i, incidentSide v i))
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, hm v i (mem_filter.mp hi).2, (mem_filter.mp hi).1⟩
  · intro i _ j _ h
    exact congrArg Prod.fst h
  · intro d hd
    obtain ⟨_, hv, hS⟩ := mem_filter.mp hd
    exact ⟨d.1, mem_filter.mpr ⟨hS, (hs v d hv).1⟩, Prod.ext rfl (hs v d hv).2.symm⟩

def kernelStep (S : Finset (Fin 6)) (u v : Fin 4) : Prop :=
  ∃ i ∈ S, (kernelLeft i = u ∧ kernelRight i = v) ∨
    (kernelLeft i = v ∧ kernelRight i = u)

instance (S : Finset (Fin 6)) : DecidableRel (kernelStep S) :=
  fun u v => inferInstanceAs (Decidable (∃ i ∈ S,
    (kernelLeft i = u ∧ kernelRight i = v) ∨ (kernelLeft i = v ∧ kernelRight i = u)))

theorem kernelStep_selected {S : Finset (Fin 6)} {u v : Fin 4} (h : kernelStep S u v) :
    kernel.selectedAdj S u v := by
  obtain ⟨i, hi, h | h⟩ := h
  · exact ⟨(i, false), (i, true), h.1, h.2, rfl, hi⟩
  · exact ⟨(i, true), (i, false), h.2, h.1, rfl, hi⟩

theorem kernel_isCycle_iff (S : Finset (Fin 6)) : kernel.IsCycle S ↔ admissible S := by
  constructor
  · intro h
    exact ⟨h.1, fun v => by simpa only [kernel_selectedDegree] using h.2.1 v⟩
  · intro h
    refine ⟨h.1, fun v => by simpa only [kernel_selectedDegree] using h.2 v, ?_⟩
    obtain ⟨k, rfl⟩ := (admissible_iff S).mp h
    have hc : ∀ (k : Fin 7) (a b : Fin 6 × Bool), a.1 ∈ pattern k → b.1 ∈ pattern k →
        kernelSource a = kernelSource b ∨ kernelStep (pattern k) (kernelSource a) (kernelSource b) ∨
        ∃ x : Fin 4, kernelStep (pattern k) (kernelSource a) x ∧
          kernelStep (pattern k) x (kernelSource b) := by decide
    intro a b ha hb
    rcases hc k a b ha hb with he | he | ⟨x, hax, hxb⟩
    · change Relation.ReflTransGen _ (kernelSource a) (kernelSource b)
      rw [he]
    · exact Relation.ReflTransGen.single (kernelStep_selected he)
    · exact (Relation.ReflTransGen.single (kernelStep_selected hax)).trans
        (Relation.ReflTransGen.single (kernelStep_selected hxb))

/-- Every weighted kernel cycle expands to an actual native cycle, and suppression is its inverse. -/
noncomputable def weightedCycleEquiv :
    {S : Finset (Fin 6) // kernel.IsCycle S} ≃ SimpleCycleSubgraph graph := by
  apply Equiv.ofBijective (fun S => ⟨expansion S.val, by
    obtain ⟨k, hk⟩ := (admissible_iff S.val).mp ((kernel_isCycle_iff S.val).mp S.property)
    exact ⟨(cycleWalk k).1, (cycleWalk k).2, cycleWalk_isCycle k,
      (cycleWalk_subgraph k).trans (congrArg expansion hk.symm)⟩⟩)
  constructor
  · intro S T he
    exact Subtype.ext (expansion_injective (congrArg Subtype.val he))
  · rintro ⟨C, v, p, hp, rfl⟩
    exact ⟨⟨cycleSelection p, (kernel_isCycle_iff _).mpr (cycle_admissible p hp)⟩,
      Subtype.ext (cycle_expansion p hp).symm⟩

theorem weightedCycleEquiv_length (S : {S : Finset (Fin 6) // kernel.IsCycle S}) :
    Nat.card (weightedCycleEquiv S).val.edgeSet = ∑ i ∈ S.val, kernel.length i := by
  change Nat.card (expansion S.val).edgeSet = _
  rw [expansion_edge_count]
  simp [kernel, Nat.mul_comm]

/-- The unweighted kernel has a 4-cycle although the subdivided graph is dyadic-free. -/
theorem unweighted_kernel_four_cycle : HasCycleLength (⊤ : SimpleGraph (Fin 4)) 4 := by
  let p : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
    Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 0 1 from by decide)
      (Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 1 2 from by decide)
        (Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 2 3 from by decide)
          (Walk.cons (show (⊤ : SimpleGraph (Fin 4)).Adj 3 0 from by decide) Walk.nil)))
  refine ⟨0, p, ?_, rfl⟩
  simp only [Walk.isCycle_def, Walk.isTrail_def, ← Walk.length_eq_zero_iff]
  decide

end ErdosGyarfas.SubdividedK4
