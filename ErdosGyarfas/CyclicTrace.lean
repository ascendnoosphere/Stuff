import ErdosGyarfas.Counts
import ErdosGyarfas.WalkCounting

/-! The matrix trace counts the rooted, oriented, cyclically nonbacktracking returns. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev DartReturn (q : ℕ) := Σ d : G.Dart, {p // p ∈ dartWalks G q d d}

theorem trace_pow_eq_card_dartReturn (q : ℕ) :
    Matrix.trace (nonbacktrackingMatrix G ^ q) = (Fintype.card (DartReturn G q) : ℝ) := by
  classical
  simp only [Matrix.trace, Matrix.diag, DartReturn, Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum,
    matrix_pow_eq_card_dartWalks]

noncomputable def closedToDart (q : ℕ)
    (x : {w : RootedReturn G q // w ∈ closedNonbacktracking G q}) : DartReturn G q := by
  classical
  rcases x with ⟨⟨v, p, hlen⟩, hm⟩
  simp only [closedNonbacktracking, mem_filter, mem_univ, true_and] at hm
  cases p with
  | nil => exact (hm.2.2 rfl).elim
  | @cons v w v h p =>
    refine ⟨⟨(v, w), h⟩, p.concat h, ?_⟩
    simp only [dartWalks, dartExtensions, mem_filter, SimpleGraph.mem_finsetWalkLength_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [Walk.length_concat, Walk.length_cons] using hlen
    · have hb := (nonbacktracking_concat_iff (Walk.cons h p) h).mpr
        ⟨hm.1, Or.inr (by simpa using hm.2.2)⟩
      exact hb
    · apply Dart.ext
      change ((Walk.cons h (p.concat h)).penultimate, w) = (v, w)
      rw [← Walk.concat_cons, Walk.penultimate_concat]

theorem closedToDart_injective (q : ℕ) : Function.Injective (closedToDart G q) := by
  classical
  rintro ⟨⟨v, p, hlen⟩, hm⟩ ⟨⟨v', p', hlen'⟩, hm'⟩ he
  have hnp : ¬ p.Nil := by
    intro hp
    have hp0 := hp.eq_nil
    subst p
    simp [closedNonbacktracking] at hm
  have hnp' : ¬ p'.Nil := by
    intro hp
    have hp0 := hp.eq_nil
    subst p'
    simp [closedNonbacktracking] at hm'
  cases p with
  | nil => exact (hnp .nil).elim
  | @cons v w v h p =>
    cases p' with
    | nil => exact (hnp' .nil).elim
    | @cons v' w' v' h' p' =>
      have hd := congrArg Sigma.fst he
      have hv : v = v' := congrArg (fun d : G.Dart => d.fst) hd
      have hw : w = w' := congrArg (fun d : G.Dart => d.snd) hd
      subst v'
      subst w'
      have ht : p.concat h = p'.concat h := by
        have hs := (Sigma.mk.inj he).2
        exact congrArg Subtype.val (eq_of_heq hs)
      obtain ⟨heq, heq'⟩ := Walk.concat_inj ht
      have hpq : p = p' := by simpa using heq'
      subst p'
      rfl

theorem closedToDart_surjective (q : ℕ) (hq : 3 ≤ q) : Function.Surjective (closedToDart G q) := by
  classical
  rintro ⟨d, p, hp⟩
  rcases d with ⟨⟨a, b⟩, hadj⟩
  change G.Walk b b at p
  change G.Adj a b at hadj
  simp only [dartWalks, dartExtensions, mem_filter, SimpleGraph.mem_finsetWalkLength_iff] at hp
  obtain ⟨r, hr⟩ := (lastDart_eq_iff_exists_prefix ⟨(a, b), hadj⟩
    (Walk.cons hadj p) Walk.not_nil_cons).mp hp.2
  have hlen : r.length = q := by
    have he := congrArg Walk.length hr
    simp only [Walk.length_concat, Walk.length_cons] at he
    omega
  have hnr : ¬ r.Nil := by
    intro hn
    have := hn.eq_nil
    subst r
    simp at hlen
    omega
  have hnbr : Nonbacktracking r ∧ r.penultimate ≠ b := by
    have hb : Nonbacktracking (r.concat hadj) := by rw [hr]; exact hp.1.2
    have hh := (nonbacktracking_concat_iff r hadj).mp hb
    exact ⟨hh.1, hh.2.resolve_left hnr⟩
  have hsnd : r.snd = b := by
    have he := congrArg Walk.snd hr
    simpa only [snd_concat_of_not_nil r hnr, Walk.snd_cons] using he
  have hm : (⟨a, r, hlen⟩ : RootedReturn G q) ∈ closedNonbacktracking G q := by
    simp only [closedNonbacktracking, mem_filter, mem_univ, true_and]
    exact ⟨hnbr.1, hq, hsnd ▸ hnbr.2⟩
  refine ⟨⟨⟨a, r, hlen⟩, hm⟩, ?_⟩
  cases r with
  | nil => exact (hnr .nil).elim
  | @cons a w a h r =>
    have hw : w = b := by simpa only [Walk.snd_cons] using hsnd
    subst w
    have he : r.concat hadj = p := by
      simpa only [Walk.concat_cons, Walk.cons.injEq, heq_eq_eq, true_and] using hr
    dsimp only [closedToDart]
    subst p
    rfl

/-- No rotation quotient or aperiodicity assumption is used in this trace count. -/
theorem trace_pow_eq_card_closedNonbacktracking (q : ℕ) (hq : 3 ≤ q) :
    Matrix.trace (nonbacktrackingMatrix G ^ q) = ((closedNonbacktracking G q).card : ℝ) := by
  classical
  rw [trace_pow_eq_card_dartReturn]
  have he := Fintype.card_congr (Equiv.ofBijective (closedToDart G q)
    ⟨closedToDart_injective G q, closedToDart_surjective G q hq⟩)
  simpa only [Fintype.card_coe] using congrArg (fun n : ℕ => (n : ℝ)) he.symm

theorem hasCycleLength_of_nonsimple_lt_trace (q : ℕ) (hq : 3 ≤ q)
    (h : ((nonsimpleClosed G q).card : ℝ) < Matrix.trace (nonbacktrackingMatrix G ^ q)) :
    HasCycleLength G q := by
  apply hasCycleLength_of_nonsimple_lt G q
  rw [trace_pow_eq_card_closedNonbacktracking G q hq] at h
  exact_mod_cast h

end ErdosGyarfas
