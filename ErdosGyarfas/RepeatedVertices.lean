import ErdosGyarfas.Counts
import ErdosGyarfas.WalkBounds
import Mathlib.Data.List.Rotate

/-! Repeated-vertex bounds retain numerical roots and allow periodic walks. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- Keep the cycle and both surrounding pieces in the repeated-vertex argument. -/
theorem nonbacktracking_nonpath_decomposition [DecidableEq V] {u v : V}
    (p : G.Walk u v) (hn : Nonbacktracking p) (hp : ¬ p.IsPath) :
    ∃ (w : V) (a : G.Walk u w) (b : G.Walk w w) (c : G.Walk w v),
      b.IsCycle ∧ p = a.append (b.append c) := by
  induction p with
  | nil => exact (hp .nil).elim
  | @cons u v z h p ih =>
    by_cases ht : p.IsPath
    · have hu : u ∈ p.support := by
        by_contra hu
        exact hp (ht.cons hu)
      refine ⟨u, .nil, Walk.cons h (p.takeUntil u hu), p.dropUntil u hu,
        cycle_of_tail_path h _ (hn.cons_takeUntil hu) (ht.takeUntil hu), ?_⟩
      simp only [Walk.nil_append, Walk.cons_append, p.take_spec hu]
    · obtain ⟨w, a, b, c, hb, he⟩ := ih hn.tail ht
      exact ⟨w, Walk.cons h a, b, c, hb, by rw [he]; rfl⟩

variable [DecidableEq V]

/-- A nonsimple cyclic return splits into two positive returns after a rotation. -/
theorem nonsimple_return_split {v : V} (p : G.Walk v v)
    (hn : Nonbacktracking p) (hc : p.penultimate ≠ p.snd) (hp : ¬ p.IsCycle) :
    ∃ (w : V) (a b : G.Walk w w),
      Nonbacktracking a ∧ Nonbacktracking b ∧
      0 < a.length ∧ 0 < b.length ∧ a.length ≤ b.length ∧
      a.length + b.length = p.length ∧ p.darts ~r (a.append b).darts := by
  cases p with
  | nil => exact (hc rfl).elim
  | @cons v u v h p =>
    have ht : ¬ p.IsPath := fun ht => hp (cycle_of_tail_path h p hn ht)
    obtain ⟨w, a, b, c, hb, he⟩ := nonbacktracking_nonpath_decomposition p hn.tail ht
    let a' := Walk.cons h a
    have hw : Walk.cons h p = a'.append (b.append c) := by rw [he]; rfl
    have hna : Nonbacktracking a' := Nonbacktracking.of_append_left _ _ (hw ▸ hn)
    have hnbc := Nonbacktracking.of_append_right _ _ (hw ▸ hn)
    have hnb := Nonbacktracking.of_append_left b c hnbc
    have hnc := Nonbacktracking.of_append_right b c hnbc
    have hnca : Nonbacktracking (c.append a') := by
      apply (nonbacktracking_append_iff c a').mpr
      refine ⟨hnc, hna, ?_⟩
      by_cases hcn : c.Nil
      · exact Or.inl hcn
      · right; right
        have hpen : (Walk.cons h p).penultimate = c.penultimate := by
          rw [hw, Walk.append_assoc]
          exact penultimate_append_of_not_nil _ c hcn
        simpa only [hpen, a', Walk.snd_cons] using hc
    have hbl : 0 < b.length := lt_of_lt_of_le (by decide : 0 < 3) hb.three_le_length
    have hcal : 0 < (c.append a').length := by
      simp only [Walk.length_append, a', Walk.length_cons]
      omega
    have hlen : b.length + (c.append a').length = (Walk.cons h p).length := by
      rw [hw]
      simp only [Walk.length_append]
      omega
    have hrot : (Walk.cons h p).darts ~r (b.append (c.append a')).darts := by
      rw [hw]
      simp only [Walk.darts_append]
      simpa only [List.append_assoc] using
        (List.isRotated_append (l := a'.darts) (l' := b.darts ++ c.darts))
    by_cases hle : b.length ≤ (c.append a').length
    · exact ⟨w, b, c.append a', hnb, hnca, hbl, hcal, hle, hlen, hrot⟩
    · refine ⟨w, c.append a', b, hnca, hnb, hcal, hbl, by omega, by omega, ?_⟩
      exact hrot.trans (by simpa only [Walk.darts_append] using
        (List.isRotated_append (l := b.darts) (l' := (c.append a').darts)))

/-- A positive-length rooted return is determined by its ordered directed edges. -/
theorem rootedReturn_darts_injective (q : ℕ) (hq : 0 < q) :
    Function.Injective (fun w : RootedReturn G q => w.2.1.darts) := by
  rintro ⟨v, p, hp⟩ ⟨w, r, hr⟩ he
  have hv : v = w := by
    cases p with
    | nil => simp only [Walk.length_nil] at hp; omega
    | cons h p =>
      cases r with
      | nil => simp only [Walk.length_nil] at hr; omega
      | cons h' r =>
        have hd := (List.cons.inj he).1
        exact congrArg (fun d : G.Dart => d.fst) hd
  subst w
  have hw : p = r := Walk.darts_injective he
  subst r
  rfl

variable [Fintype V] (G) [DecidableRel G.Adj]

noncomputable def markedReturnWords (q : ℕ) (I : Finset ℕ)
    (first : ℕ → ∀ v : V, Finset (G.Walk v v)) : Finset (List G.Dart) := by
  classical
  exact I.biUnion fun r => univ.biUnion fun v : V =>
    ((first r v) ×ˢ (nonbacktrackingWalks G (q - r) v v)).biUnion
      fun ab => (ab.1.append ab.2).darts.cyclicPermutations.toFinset

theorem card_markedReturnWords_le (q : ℕ) (I : Finset ℕ)
    (first : ℕ → ∀ v : V, Finset (G.Walk v v)) (hq : 0 < q)
    (hI : ∀ r ∈ I, r ≤ q) (hfirst : ∀ r ∈ I, ∀ v, ∀ p ∈ first r v, p.length = r) :
    (markedReturnWords G q I first).card ≤ q *
      ∑ r ∈ I, ∑ v : V, (first r v).card * (nonbacktrackingWalks G (q - r) v v).card := by
  classical
  unfold markedReturnWords
  calc
    _ ≤ ∑ r ∈ I, (univ.biUnion fun v : V =>
        ((first r v) ×ˢ (nonbacktrackingWalks G (q - r) v v)).biUnion
          fun ab => (ab.1.append ab.2).darts.cyclicPermutations.toFinset).card := card_biUnion_le
    _ ≤ ∑ r ∈ I, ∑ v : V, q * ((first r v).card * (nonbacktrackingWalks G (q - r) v v).card) := by
      apply sum_le_sum
      intro r hr
      refine card_biUnion_le.trans ?_
      apply sum_le_sum
      intro v _
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ab ∈ (first r v) ×ˢ (nonbacktrackingWalks G (q - r) v v), q := by
          apply sum_le_sum
          rintro ⟨a, b⟩ hab
          obtain ⟨ha, hb⟩ := mem_product.mp hab
          have hla := hfirst r hr v a ha
          simp only [nonbacktrackingWalks, mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hb
          have hlen : (a.append b).darts.length = q := by
            rw [Walk.length_darts, Walk.length_append, hla, hb.1, Nat.add_sub_of_le (hI r hr)]
          have hne : (a.append b).darts ≠ [] := List.ne_nil_of_length_pos (hlen ▸ hq)
          exact (List.toFinset_card_le _).trans_eq
            ((List.length_cyclicPermutations_of_ne_nil _ hne).trans hlen)
        _ = _ := by simp [card_product, Nat.mul_comm]
    _ = _ := by simp only [← mul_sum]

noncomputable def splitReturnWords (q : ℕ) : Finset (List G.Dart) :=
  markedReturnWords G q (Icc G.girth (q / 2)) (fun r v => nonbacktrackingWalks G r v v)

theorem nonsimple_darts_subset_splitReturnWords (q : ℕ) :
    (nonsimpleClosed G q).image (fun w => w.2.1.darts) ⊆ splitReturnWords G q := by
  classical
  intro l hl
  obtain ⟨⟨v, p, hlen⟩, hm, rfl⟩ := mem_image.mp hl
  simp only [nonsimpleClosed, closedNonbacktracking, mem_filter, mem_univ, true_and] at hm
  obtain ⟨w, a, b, hna, hnb, hla, hlb, hle, he, hrot⟩ :=
    nonsimple_return_split p hm.1.1 hm.1.2.2 hm.2
  have hga := nonbacktracking_return_girth_le a hna hla
  unfold splitReturnWords markedReturnWords
  apply mem_biUnion.mpr
  refine ⟨a.length, mem_Icc.mpr ⟨hga, by omega⟩, mem_biUnion.mpr ?_⟩
  refine ⟨w, mem_univ _, mem_biUnion.mpr ?_⟩
  refine ⟨(a, b), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · simp [nonbacktrackingWalks, SimpleGraph.mem_finsetWalkLength_iff, hna]
  · simp only [nonbacktrackingWalks, mem_filter, SimpleGraph.mem_finsetWalkLength_iff]
    exact ⟨by omega, hnb⟩
  · exact List.mem_toFinset.mpr (List.mem_cyclicPermutations_iff.mpr hrot)

theorem card_splitReturnWords_le (q : ℕ) (hq : 0 < q) :
    (splitReturnWords G q).card ≤ q *
      ∑ r ∈ Icc G.girth (q / 2), ∑ v : V,
        (nonbacktrackingWalks G r v v).card * (nonbacktrackingWalks G (q - r) v v).card := by
  classical
  apply card_markedReturnWords_le G q _ _ hq
  · intro r hr
    have := (mem_Icc.mp hr).2
    omega
  · intro r _ v p hp
    simp only [nonbacktrackingWalks, mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hp
    exact hp.1

/-- Each pair has at most `q` numerical roots, even when the walk is periodic. -/
theorem card_nonsimpleClosed_le (q : ℕ) :
    (nonsimpleClosed G q).card ≤ q *
      ∑ r ∈ Icc G.girth (q / 2), ∑ v : V,
        (nonbacktrackingWalks G r v v).card * (nonbacktrackingWalks G (q - r) v v).card := by
  classical
  by_cases hq : 0 < q
  · calc
      _ = ((nonsimpleClosed G q).image (fun w => w.2.1.darts)).card :=
        (card_image_of_injective _ (rootedReturn_darts_injective q hq)).symm
      _ ≤ (splitReturnWords G q).card := card_le_card (nonsimple_darts_subset_splitReturnWords G q)
      _ ≤ _ := card_splitReturnWords_le G q hq
  · have he : q = 0 := by omega
    subst q
    simp [nonsimpleClosed, closedNonbacktracking]

theorem nonsimpleClosed_eq_empty_of_lt_two_girth (q : ℕ) (hq : q < 2 * G.girth) :
    nonsimpleClosed G q = ∅ := by
  classical
  apply eq_empty_iff_forall_not_mem.mpr
  rintro ⟨v, p, hlen⟩ hm
  simp only [nonsimpleClosed, closedNonbacktracking, mem_filter, mem_univ, true_and] at hm
  obtain ⟨w, a, b, hna, hnb, hla, hlb, _, he, _⟩ :=
    nonsimple_return_split p hm.1.1 hm.1.2.2 hm.2
  have hga := nonbacktracking_return_girth_le a hna hla
  have hgb := nonbacktracking_return_girth_le b hnb hlb
  omega

/-- The uniform repeated-vertex estimate in the prescribed-length proof. -/
theorem cubic_card_nonsimpleClosed_real_le [Nonempty V] (hc : G.IsRegularOfDegree 3) (q : ℕ) :
    ((nonsimpleClosed G q).card : ℝ) ≤
      (9 / 4 : ℝ) * Fintype.card V * (q : ℝ) ^ 2 *
        2 ^ (q - 2 * halfGirth G.girth) := by
  classical
  by_cases hq : q < 2 * G.girth
  · rw [nonsimpleClosed_eq_empty_of_lt_two_girth G q hq, card_empty, Nat.cast_zero]
    positivity
  have hg := cubic_girth_ge_three G hc
  have hh := halfGirth_bounds hg
  have hprod (r : ℕ) (hr : r ∈ Icc G.girth (q / 2)) (v : V) :
      ((nonbacktrackingWalks G r v v).card : ℝ) *
          (nonbacktrackingWalks G (q - r) v v).card ≤
        (9 / 4 : ℝ) * 2 ^ (q - 2 * halfGirth G.girth) := by
    obtain ⟨hrg, hrq⟩ := mem_Icc.mp hr
    have hrg' : G.girth ≤ q - r := by omega
    have ha := cubic_halfGirth_return_bound G hc r v hrg
    have hb := cubic_halfGirth_return_bound G hc (q - r) v hrg'
    calc
      _ ≤ ((3 / 2 : ℝ) * 2 ^ (r - halfGirth G.girth)) *
          ((3 / 2 : ℝ) * 2 ^ (q - r - halfGirth G.girth)) :=
        mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
      _ = (9 / 4 : ℝ) * (2 ^ (r - halfGirth G.girth) *
          2 ^ (q - r - halfGirth G.girth)) := by ring
      _ = _ := by
        rw [← pow_add, show (r - halfGirth G.girth) +
          (q - r - halfGirth G.girth) = q - 2 * halfGirth G.girth by omega]
  have hbase : ((nonsimpleClosed G q).card : ℝ) ≤ (q : ℝ) *
      ∑ r ∈ Icc G.girth (q / 2), ∑ v : V,
        ((nonbacktrackingWalks G r v v).card : ℝ) *
          (nonbacktrackingWalks G (q - r) v v).card := by
    exact_mod_cast card_nonsimpleClosed_le G q
  have hsum : (∑ r ∈ Icc G.girth (q / 2), ∑ v : V,
      ((nonbacktrackingWalks G r v v).card : ℝ) *
        (nonbacktrackingWalks G (q - r) v v).card) ≤
      ((Icc G.girth (q / 2)).card : ℝ) * Fintype.card V *
        ((9 / 4 : ℝ) * 2 ^ (q - 2 * halfGirth G.girth)) := by
    calc
      _ ≤ ∑ _r ∈ Icc G.girth (q / 2), ∑ _v : V,
          (9 / 4 : ℝ) * 2 ^ (q - 2 * halfGirth G.girth) := by
        apply sum_le_sum
        intro r hr
        exact sum_le_sum fun v _ => hprod r hr v
      _ = _ := by simp [mul_assoc]
  have hcard : ((Icc G.girth (q / 2)).card : ℝ) ≤ (q : ℝ) := by
    have hn : (Icc G.girth (q / 2)).card ≤ q := by rw [Nat.card_Icc]; omega
    exact_mod_cast hn
  calc
    _ ≤ (q : ℝ) * (((Icc G.girth (q / 2)).card : ℝ) * Fintype.card V *
        ((9 / 4 : ℝ) * 2 ^ (q - 2 * halfGirth G.girth))) :=
      hbase.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
    _ ≤ (q : ℝ) * ((q : ℝ) * Fintype.card V *
        ((9 / 4 : ℝ) * 2 ^ (q - 2 * halfGirth G.girth))) := by
      gcongr
    _ = _ := by ring

end ErdosGyarfas
