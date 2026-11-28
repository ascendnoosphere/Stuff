import ErdosGyarfas.RepeatedVertices

/-! A nonsimple cyclic return has a marked simple cycle of at most half its length. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

omit [DecidableEq V] in
theorem cyclic_rotate_parts {u v : V} (a : G.Walk u v) (b : G.Walk v u)
    (hn : Nonbacktracking (a.append b))
    (hc : (a.append b).penultimate ≠ (a.append b).snd) :
    Nonbacktracking (b.append a) ∧ (b.append a).penultimate ≠ (b.append a).snd := by
  cases a with
  | nil => simpa only [Walk.nil_append, Walk.append_nil] using And.intro hn hc
  | cons ha a =>
    cases b with
    | nil => simpa only [Walk.nil_append, Walk.append_nil] using And.intro hn hc
    | cons hb b =>
      have he := (nonbacktracking_append_iff (Walk.cons ha a) (Walk.cons hb b)).mp hn
      have hjoin : (Walk.cons ha a).penultimate ≠ (Walk.cons hb b).snd := by
        simpa only [Walk.not_nil_cons, false_or] using he.2.2
      have hclose : (Walk.cons hb b).penultimate ≠ (Walk.cons ha a).snd := by
        simpa only [penultimate_append_of_not_nil _ _ Walk.not_nil_cons,
          snd_append_of_not_nil _ _ Walk.not_nil_cons] using hc
      refine ⟨(nonbacktracking_append_iff _ _).mpr ⟨he.2.1, he.1, Or.inr (Or.inr hclose)⟩, ?_⟩
      simpa only [penultimate_append_of_not_nil _ _ Walk.not_nil_cons,
        snd_append_of_not_nil _ _ Walk.not_nil_cons] using hjoin

omit [DecidableEq V] in
theorem cyclic_extract_complement {u v : V} (a : G.Walk u v) (b : G.Walk v v) (c : G.Walk v u)
    (hn : Nonbacktracking (a.append (b.append c)))
    (hc : (a.append (b.append c)).penultimate ≠ (a.append (b.append c)).snd) :
    Nonbacktracking (b.append (c.append a)) ∧
      (b.append (c.append a)).penultimate ≠ (b.append (c.append a)).snd ∧
      (a.append (b.append c)).darts ~r (b.append (c.append a)).darts := by
  have he := cyclic_rotate_parts a (b.append c) hn hc
  rw [← Walk.append_assoc] at he
  refine ⟨he.1, he.2, ?_⟩
  simp only [Walk.darts_append]
  simpa only [List.append_assoc] using
    (List.isRotated_append (l := a.darts) (l' := b.darts ++ c.darts))

theorem nonbacktracking_return_cycle_decomposition {u : V} (p : G.Walk u u)
    (hn : Nonbacktracking p) (hpos : 0 < p.length) :
    ∃ (v : V) (a : G.Walk u v) (b : G.Walk v v) (c : G.Walk v u),
      b.IsCycle ∧ Nonbacktracking b ∧ p = a.append (b.append c) := by
  by_cases hp : p.IsCycle
  · exact ⟨u, .nil, p, .nil, hp, hn, by simp⟩
  cases p with
  | nil => simp at hpos
  | cons h p =>
    have ht : ¬ p.IsPath := fun ht => hp (cycle_of_tail_path h p hn ht)
    obtain ⟨v, a, b, c, hb, he⟩ := nonbacktracking_nonpath_decomposition p hn.tail ht
    have hw : Walk.cons h p = (Walk.cons h a).append (b.append c) := by rw [he]; rfl
    have hnbc := Nonbacktracking.of_append_right _ _ (hw ▸ hn)
    exact ⟨v, Walk.cons h a, b, c, hb, Nonbacktracking.of_append_left b c hnbc, hw⟩

/-- Retain the marked cycle and the numerical rotation, without quotienting periodic returns. -/
theorem nonsimple_return_simple_split {u : V} (p : G.Walk u u)
    (hn : Nonbacktracking p) (hc : p.penultimate ≠ p.snd) (hp : ¬ p.IsCycle) :
    ∃ (v : V) (a b : G.Walk v v), a.IsCycle ∧ Nonbacktracking a ∧ Nonbacktracking b ∧
      a.length ≤ p.length / 2 ∧ a.length + b.length = p.length ∧
      p.darts ~r (a.append b).darts := by
  cases p with
  | nil => exact (hc rfl).elim
  | @cons u w u h p =>
    have ht : ¬ p.IsPath := fun ht => hp (cycle_of_tail_path h p hn ht)
    obtain ⟨v, a, b, c, hb, he⟩ := nonbacktracking_nonpath_decomposition p hn.tail ht
    let a' := Walk.cons h a
    have hw : Walk.cons h p = a'.append (b.append c) := by rw [he]; rfl
    have hcy := cyclic_extract_complement a' b c (hw ▸ hn) (hw ▸ hc)
    let d := c.append a'
    have hnb := Nonbacktracking.of_append_left b d hcy.1
    have hnd := Nonbacktracking.of_append_right b d hcy.1
    have hlen : b.length + d.length = (Walk.cons h p).length := by
      rw [hw]
      simp only [Walk.length_append, d]
      omega
    by_cases hsmall : b.length ≤ d.length
    · exact ⟨v, b, d, hb, hnb, hnd, by omega, hlen, hw ▸ hcy.2.2⟩
    have hdpos : 0 < d.length := by simp only [d, a', Walk.length_append, Walk.length_cons]; omega
    obtain ⟨z, e, f, k, hf, hnf, hdf⟩ := nonbacktracking_return_cycle_decomposition d hnd hdpos
    have hdcy := cyclic_rotate_parts b d hcy.1 hcy.2.1
    have hdwhole : d.append b = e.append (f.append (k.append b)) := by
      rw [hdf]
      simp only [← Walk.append_assoc]
    have hfcy := cyclic_extract_complement e f (k.append b) (hdwhole ▸ hdcy.1) (hdwhole ▸ hdcy.2)
    have hfl := congrArg Walk.length hdf
    simp only [Walk.length_append] at hfl
    refine ⟨z, f, (k.append b).append e, hf, hnf,
      Nonbacktracking.of_append_right _ _ hfcy.1, by omega, ?_, ?_⟩
    · simp only [Walk.length_append]
      omega
    · have hrot : (b.append d).darts ~r (d.append b).darts := by
        simpa only [Walk.darts_append] using
          (List.isRotated_append (l := b.darts) (l' := d.darts))
      exact (hw ▸ hcy.2.2).trans (hrot.trans (hdwhole ▸ hfcy.2.2))

omit [DecidableEq V] in
theorem isCycle_nonbacktracking {u : V} {p : G.Walk u u} (hp : p.IsCycle) : Nonbacktracking p := by
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | @cons u v u h p =>
    obtain ⟨ht, he⟩ := (Walk.cons_isCycle_iff p h).mp hp
    cases p with
    | nil => exact (h.ne rfl).elim
    | @cons v w u h' p =>
      refine ⟨?_, isPath_nonbacktracking ht⟩
      intro huw
      subst w
      apply he
      simp only [Walk.edges_cons, List.mem_cons]
      exact Or.inl Sym2.eq_swap

variable [Fintype V] (G) [DecidableRel G.Adj]

/-- Native simple cycles retain their first vertex and direction. -/
noncomputable def simpleRootedCycles (r : ℕ) (v : V) : Finset (G.Walk v v) := by
  classical
  exact (G.finsetWalkLength r v v).filter Walk.IsCycle

theorem card_simpleRootedCycles_le_return (r : ℕ) (v : V) :
    (simpleRootedCycles G r v).card ≤ (nonbacktrackingWalks G r v v).card := by
  classical
  apply card_le_card
  intro p hp
  simp only [simpleRootedCycles, mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hp
  simp only [nonbacktrackingWalks, mem_filter, SimpleGraph.mem_finsetWalkLength_iff]
  exact ⟨hp.1, isCycle_nonbacktracking hp.2⟩

theorem nonsimple_darts_subset_simple_marked (q : ℕ) :
    (nonsimpleClosed G q).image (fun w => w.2.1.darts) ⊆
      markedReturnWords G q (Icc 3 (q / 2)) (simpleRootedCycles G) := by
  classical
  intro l hl
  obtain ⟨⟨v, p, hlen⟩, hm, rfl⟩ := mem_image.mp hl
  simp only [nonsimpleClosed, closedNonbacktracking, mem_filter, mem_univ, true_and] at hm
  obtain ⟨w, a, b, hcycle, _, hnb, hsmall, he, hrot⟩ :=
    nonsimple_return_simple_split p hm.1.1 hm.1.2.2 hm.2
  have hthree := hcycle.three_le_length
  unfold markedReturnWords
  apply mem_biUnion.mpr
  refine ⟨a.length, mem_Icc.mpr ⟨hthree, by omega⟩, mem_biUnion.mpr ?_⟩
  refine ⟨w, mem_univ _, mem_biUnion.mpr ?_⟩
  refine ⟨(a, b), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · simp [simpleRootedCycles, SimpleGraph.mem_finsetWalkLength_iff, hcycle]
  · simp only [nonbacktrackingWalks, mem_filter, SimpleGraph.mem_finsetWalkLength_iff]
    exact ⟨by omega, hnb⟩
  · exact List.mem_toFinset.mpr (List.mem_cyclicPermutations_iff.mpr hrot)

/-- Marking a simple subcycle gives the refined collision estimate for the rank argument. -/
theorem card_nonsimpleClosed_le_simpleCycles (q : ℕ) :
    (nonsimpleClosed G q).card ≤ q *
      ∑ r ∈ Icc 3 (q / 2), ∑ v : V,
        (simpleRootedCycles G r v).card * (nonbacktrackingWalks G (q - r) v v).card := by
  classical
  by_cases hq : 0 < q
  · calc
      _ = ((nonsimpleClosed G q).image (fun w => w.2.1.darts)).card :=
        (card_image_of_injective _ (rootedReturn_darts_injective q hq)).symm
      _ ≤ (markedReturnWords G q (Icc 3 (q / 2)) (simpleRootedCycles G)).card :=
        card_le_card (nonsimple_darts_subset_simple_marked G q)
      _ ≤ _ := by
        apply card_markedReturnWords_le G q _ _ hq
        · intro r hr
          have := (mem_Icc.mp hr).2
          omega
        · intro r _ v p hp
          exact (mem_filter.mp hp).1 |> SimpleGraph.mem_finsetWalkLength_iff.mp
  · have he : q = 0 := by omega
    subst q
    simp [nonsimpleClosed, closedNonbacktracking]

end ErdosGyarfas
