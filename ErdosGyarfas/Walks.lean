import ErdosGyarfas.Basic

/-! Internal nonbacktracking permits a reversal at the closing junction. -/

namespace ErdosGyarfas

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def Nonbacktracking : {u v : V} → G.Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | u, _, .cons _ (.cons (v := w) h p) => u ≠ w ∧ Nonbacktracking (.cons h p)

theorem Nonbacktracking.tail {u v w : V} {h : G.Adj u v} {p : G.Walk v w}
    (hp : Nonbacktracking (.cons h p)) : Nonbacktracking p := by
  cases p with
  | nil => trivial
  | cons _ _ => exact hp.2

theorem isPath_nonbacktracking {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    Nonbacktracking p := by
  induction p with
  | nil => trivial
  | cons h p ih =>
    have ht := ih hp.of_cons
    cases p with
    | nil => trivial
    | cons h' q =>
      refine ⟨?_, ht⟩
      have hn := (SimpleGraph.Walk.cons_isPath_iff _ _ |>.mp hp).2
      intro he
      apply hn
      simp [SimpleGraph.Walk.support_cons, he]

theorem Nonbacktracking.of_append_left {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hp : Nonbacktracking (p.append q)) : Nonbacktracking p := by
  induction p with
  | nil => trivial
  | cons h p ih =>
    have ht := ih q hp.tail
    cases p with
    | nil => trivial
    | cons h' p => exact ⟨hp.1, ht⟩

theorem Nonbacktracking.of_append_right {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hp : Nonbacktracking (p.append q)) : Nonbacktracking q := by
  induction p with
  | nil => exact hp
  | cons _ p ih => exact ih q hp.tail

theorem snd_append_of_not_nil {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hp : ¬ p.Nil) : (p.append q).snd = p.snd := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons h p => simp only [Walk.cons_append, Walk.snd_cons]

theorem penultimate_append_of_not_nil {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hq : ¬ q.Nil) : (p.append q).penultimate = q.penultimate := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.cons_append, Walk.penultimate_cons_of_not_nil h _
      (fun hn => hq (Walk.nil_append_iff.mp hn).2)]
    exact ih q hq

theorem nonbacktracking_append_iff {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    Nonbacktracking (p.append q) ↔
      Nonbacktracking p ∧ Nonbacktracking q ∧
        (p.Nil ∨ q.Nil ∨ p.penultimate ≠ q.snd) := by
  induction p with
  | nil => simp [Nonbacktracking]
  | @cons u v z h p ih =>
    cases p with
    | nil => cases q <;> simp [Nonbacktracking, Walk.snd_cons, and_comm]
    | cons h' p =>
      change (_ ∧ Nonbacktracking ((Walk.cons h' p).append q)) ↔ _
      rw [ih q]
      simp only [Nonbacktracking, Walk.not_nil_cons, false_or, Walk.penultimate_cons_cons]
      tauto

theorem walk_take_append_drop {u v : V} (p : G.Walk u v) (n : ℕ) :
    (p.take n).append (p.drop n) = p := by
  induction p generalizing n with
  | nil => cases n <;> rfl
  | cons h p ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg (Walk.cons h) (ih n)

theorem walk_length_take {u v : V} (p : G.Walk u v) (n : ℕ) (hn : n ≤ p.length) :
    (p.take n).length = n := by
  induction p generalizing n with
  | nil =>
    have hn0 : n = 0 := by simpa using hn
    subst n
    rfl
  | cons h p ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (p.take n).length + 1 = n + 1
      rw [ih n (by simpa using hn)]

theorem walk_length_drop {u v : V} (p : G.Walk u v) (n : ℕ) (hn : n ≤ p.length) :
    (p.drop n).length = p.length - n := by
  have he := congrArg Walk.length (walk_take_append_drop p n)
  rw [Walk.length_append, walk_length_take p n hn] at he
  omega

theorem Nonbacktracking.take {u v : V} {p : G.Walk u v} (hp : Nonbacktracking p) (n : ℕ) :
    Nonbacktracking (p.take n) := by
  apply Nonbacktracking.of_append_left (p.take n) (p.drop n)
  rwa [walk_take_append_drop]

theorem Nonbacktracking.drop {u v : V} {p : G.Walk u v} (hp : Nonbacktracking p) (n : ℕ) :
    Nonbacktracking (p.drop n) := by
  apply Nonbacktracking.of_append_right (p.take n) (p.drop n)
  rwa [walk_take_append_drop]

theorem nonbacktracking_concat_iff {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    Nonbacktracking (p.concat h) ↔ Nonbacktracking p ∧ (p.Nil ∨ p.penultimate ≠ w) := by
  induction p with
  | nil => simp [Walk.concat, Nonbacktracking]
  | cons h' p ih =>
    cases p with
    | nil => simp [Walk.concat, Nonbacktracking]
    | cons h'' q =>
      simp only [Walk.concat_cons, Nonbacktracking, Walk.not_nil_cons, false_or,
        Walk.penultimate_cons_cons] at ih ⊢
      rw [ih]
      tauto

theorem lastDart_eq_iff_exists_prefix {u : V} (d : G.Dart) (p : G.Walk u d.snd)
    (hp : ¬ p.Nil) : p.lastDart hp = d ↔ ∃ r : G.Walk u d.fst, r.concat d.adj = p := by
  rcases d with ⟨⟨a, b⟩, hadj⟩
  change G.Walk u b at p
  change G.Adj a b at hadj
  constructor
  · intro he
    have ha : p.penultimate = a := congrArg (fun d : G.Dart => d.fst) he
    subst a
    exact ⟨p.dropLast, p.concat_dropLast hadj⟩
  · rintro ⟨r, rfl⟩
    apply Dart.ext
    simp [Walk.lastDart]

theorem snd_concat_of_not_nil {u v w : V} (p : G.Walk u v) (hp : ¬ p.Nil)
    (h : G.Adj v w) : (p.concat h).snd = p.snd := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons h' p => simp [Walk.concat_cons, Walk.snd_cons]

theorem Nonbacktracking.takeUntil [DecidableEq V] {u v w : V} {p : G.Walk u v}
    (hp : Nonbacktracking p) (hw : w ∈ p.support) :
    Nonbacktracking (p.takeUntil w hw) := by
  apply Nonbacktracking.of_append_left (p.takeUntil w hw) (p.dropUntil w hw)
  rwa [p.take_spec hw]

theorem Nonbacktracking.cons_takeUntil [DecidableEq V] {u v w z : V}
    {h : G.Adj u v} {p : G.Walk v w} (hp : Nonbacktracking (.cons h p))
    (hz : z ∈ p.support) : Nonbacktracking (.cons h (p.takeUntil z hz)) := by
  apply Nonbacktracking.of_append_left (.cons h (p.takeUntil z hz)) (p.dropUntil z hz)
  simpa only [SimpleGraph.Walk.cons_append, p.take_spec hz] using hp

/-- A nonbacktracking closed walk whose tail is a path is a simple cycle. -/
theorem cycle_of_tail_path {u v : V} (h : G.Adj u v) (p : G.Walk v u)
    (hn : Nonbacktracking (.cons h p)) (hp : p.IsPath) : (SimpleGraph.Walk.cons h p).IsCycle := by
  apply (SimpleGraph.Walk.cons_isCycle_iff p h).mpr
  refine ⟨hp, ?_⟩
  cases p with
  | nil => exact (h.ne rfl).elim
  | @cons v w u h' q =>
    intro he
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · have he' : u = w := by simpa [Sym2.eq_iff, h.ne] using he
      exact hn.1 he'
    · exact (SimpleGraph.Walk.cons_isPath_iff _ _ |>.mp hp).2
        (q.snd_mem_support_of_mem_edges he)

/-- A repeated vertex in an internally nonbacktracking walk supplies a simple cycle. -/
theorem nonbacktracking_path_or_cycle [DecidableEq V] {u v : V} (p : G.Walk u v)
    (hn : Nonbacktracking p) :
    p.IsPath ∨ ∃ q, HasCycleLength G q ∧ q ≤ p.length := by
  induction p with
  | nil => exact Or.inl .nil
  | @cons u v z h p ih =>
    rcases ih hn.tail with hp | ⟨q, hq, hle⟩
    · by_cases hu : u ∈ p.support
      · have hc := cycle_of_tail_path h (p.takeUntil u hu)
          (Nonbacktracking.cons_takeUntil hn hu)
          (hp.takeUntil hu)
        exact Or.inr ⟨_, ⟨u, _, hc, rfl⟩,
          Nat.add_le_add_right (p.length_takeUntil_le hu) 1⟩
      · exact Or.inl (hp.cons hu)
    · exact Or.inr ⟨q, hq, by simpa using Nat.le_trans hle (Nat.le_succ _)⟩

theorem nonbacktracking_return_contains_cycle [DecidableEq V] {v : V} (p : G.Walk v v)
    (hn : Nonbacktracking p) (hpos : 0 < p.length) :
    ∃ q, HasCycleLength G q ∧ q ≤ p.length := by
  rcases nonbacktracking_path_or_cycle p hn with hp | hc
  · have := (SimpleGraph.Walk.isPath_iff_eq_nil _).mp hp
    simp [this] at hpos
  · exact hc

theorem nonbacktracking_isPath_of_length_lt_girth [DecidableEq V] {u v : V}
    (p : G.Walk u v) (hn : Nonbacktracking p) (hl : p.length < G.girth) : p.IsPath := by
  rcases nonbacktracking_path_or_cycle p hn with hp | ⟨q, hq, hle⟩
  · exact hp
  · have hg := HasCycleLength.girth_le G hq
    omega

theorem nonbacktracking_return_girth_le [DecidableEq V] {v : V} (p : G.Walk v v)
    (hn : Nonbacktracking p) (hl : 0 < p.length) : G.girth ≤ p.length := by
  obtain ⟨q, hq, hle⟩ := nonbacktracking_return_contains_cycle p hn hl
  exact (HasCycleLength.girth_le G hq).trans hle

end ErdosGyarfas
