import ErdosGyarfas.Walks
import ErdosGyarfas.NonbacktrackingMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

/-! Finite nonbacktracking walk sets and their directed-edge matrix counts. -/

namespace ErdosGyarfas

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem tail_mul_apply {ι : Type*} (X : Matrix G.Dart ι ℝ) (u : V) (v : ι) :
    (tailMatrix G * X) u v = ∑ w : G.neighborSet u, X (G.dartOfNeighborSet u w) v := by
  classical
  simp only [Matrix.mul_apply, tailMatrix, ite_mul, one_mul, zero_mul, eq_comm (a := u)]
  rw [← Finset.sum_filter, G.dart_fst_fiber, Finset.sum_image]
  intro a _ b _ h
  exact G.dartOfNeighborSet_injective u h

theorem nonbacktracking_mul_apply {ι : Type*} (X : Matrix G.Dart ι ℝ) (d : G.Dart) (v : ι) :
    (nonbacktrackingMatrix G * X) d v = ∑ w : G.neighborSet d.snd,
      if d.fst ≠ w.val then X (G.dartOfNeighborSet d.snd w) v else 0 := by
  classical
  simp only [Matrix.mul_apply, nonbacktrackingMatrix, ite_and, ite_mul, one_mul, zero_mul,
    eq_comm (a := d.snd)]
  rw [← Finset.sum_filter, G.dart_fst_fiber, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro w _
    have he : G.dartOfNeighborSet d.snd w = d.symm ↔ w.val = d.fst := by
      simp [Dart.ext_iff, SimpleGraph.dartOfNeighborSet, Dart.symm, Prod.ext_iff, Prod.swap]
    simp [he, ne_comm]
  · intro a _ b _ h
    exact G.dartOfNeighborSet_injective d.snd h

noncomputable def nonbacktrackingWalks (n : ℕ) (u v : V) : Finset (G.Walk u v) := by
  classical
  exact (G.finsetWalkLength n u v).filter Nonbacktracking

@[simp] theorem mem_nonbacktrackingWalks (n : ℕ) (u v : V) (p : G.Walk u v) :
    p ∈ nonbacktrackingWalks G n u v ↔ p.length = n ∧ Nonbacktracking p := by
  classical
  simp only [nonbacktrackingWalks, mem_filter, SimpleGraph.mem_finsetWalkLength_iff]

noncomputable def dartExtensions (n : ℕ) (d : G.Dart) (v : V) :
    Finset (G.Walk d.snd v) := by
  classical
  exact (G.finsetWalkLength n d.snd v).filter fun p => Nonbacktracking (.cons d.adj p)

theorem nonbacktrackingWalks_succ (n : ℕ) (u v : V) :
    nonbacktrackingWalks G (n + 1) u v = univ.biUnion fun w : G.neighborSet u =>
      (dartExtensions G n (G.dartOfNeighborSet u w) v).map
        ⟨fun p => Walk.cons w.property p, fun _ _ => by simp⟩ := by
  classical
  unfold nonbacktrackingWalks dartExtensions
  rw [SimpleGraph.finsetWalkLength, Finset.filter_biUnion]
  apply Finset.biUnion_congr rfl
  intro w _
  rw [Finset.filter_map]
  rfl

theorem dartExtensions_succ (n : ℕ) (d : G.Dart) (v : V) :
    dartExtensions G (n + 1) d v = univ.biUnion fun w : G.neighborSet d.snd =>
      ((dartExtensions G n (G.dartOfNeighborSet d.snd w) v).filter
        fun _ => d.fst ≠ w.val).map
        ⟨fun p => Walk.cons w.property p, fun _ _ => by simp⟩ := by
  classical
  unfold dartExtensions
  rw [SimpleGraph.finsetWalkLength, Finset.filter_biUnion]
  apply Finset.biUnion_congr rfl
  intro w _
  rw [Finset.filter_map]
  congr 1
  ext p
  by_cases h : d.fst = w.val <;> simp [Nonbacktracking, h, and_comm, and_left_comm]

omit [DecidableEq V] in
/-- Distinct choices of the next vertex give disjoint sets of walks. -/
theorem cons_walks_disjoint (u v : V) (s : ∀ w : G.neighborSet u, Finset (G.Walk w v)) :
    Set.PairwiseDisjoint (↑(univ : Finset (G.neighborSet u)))
      (fun w => (s w).map ⟨fun p => Walk.cons w.property p, fun _ _ => by simp⟩) := by
  classical
  intro x _ y _ hxy
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp hq
  simp only [mem_map, Function.Embedding.coeFn_mk] at hp hq
  obtain ⟨px, _, rfl⟩ := hp
  obtain ⟨py, _, hpy⟩ := hq
  have hval : y.val = x.val := by
    have := congrArg Walk.snd hpy
    simpa using this
  exact hxy (Subtype.ext hval.symm)

/-- A directed-edge matrix power counts extensions with the first edge fixed. -/
theorem matrix_pow_mul_head_eq_card_extensions (n : ℕ) (d : G.Dart) (v : V) :
    (nonbacktrackingMatrix G ^ n * (headMatrix G).transpose) d v =
      (dartExtensions G n d v).card := by
  classical
  induction n generalizing d with
  | zero =>
    by_cases h : d.snd = v
    · subst v
      simp [dartExtensions, SimpleGraph.finsetWalkLength, Finset.filter_singleton,
        Nonbacktracking, headMatrix]
    · simp [dartExtensions, SimpleGraph.finsetWalkLength, Nonbacktracking, headMatrix, h, Ne.symm h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, nonbacktracking_mul_apply, dartExtensions_succ,
      Finset.card_biUnion (cons_walks_disjoint G d.snd v _)]
    simp only [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : d.fst = w.val
    · simp [h]
    · simp [h, ih]

/-- The matrix count agrees with the native graph walks, without assuming cubicity. -/
theorem matrix_pow_eq_card_nonbacktrackingWalks (n : ℕ) (u v : V) :
    (tailMatrix G * nonbacktrackingMatrix G ^ n * (headMatrix G).transpose) u v =
      (nonbacktrackingWalks G (n + 1) u v).card := by
  classical
  rw [Matrix.mul_assoc, tail_mul_apply, nonbacktrackingWalks_succ,
    Finset.card_biUnion (cons_walks_disjoint G u v _)]
  simp only [Finset.card_map, Nat.cast_sum, matrix_pow_mul_head_eq_card_extensions]

/-- Extensions whose full walk has the specified last directed edge. -/
noncomputable def dartWalks (n : ℕ) (d e : G.Dart) : Finset (G.Walk d.snd e.snd) := by
  classical
  exact (dartExtensions G n d e.snd).filter fun p =>
    (Walk.cons d.adj p).lastDart Walk.not_nil_cons = e

theorem dartWalks_succ (n : ℕ) (d e : G.Dart) :
    dartWalks G (n + 1) d e = univ.biUnion fun w : G.neighborSet d.snd =>
      ((dartWalks G n (G.dartOfNeighborSet d.snd w) e).filter
        fun _ => d.fst ≠ w.val).map
        ⟨fun p => Walk.cons w.property p, fun _ _ => by simp⟩ := by
  classical
  unfold dartWalks
  rw [dartExtensions_succ, Finset.filter_biUnion]
  apply Finset.biUnion_congr rfl
  intro w _
  rw [Finset.filter_map]
  congr 1
  ext p
  by_cases h : d.fst = w.val <;> simp [Walk.lastDart, h, and_comm, and_left_comm]

/-- Matrix entries count native walks with both endpoint darts fixed. -/
theorem matrix_pow_eq_card_dartWalks (n : ℕ) (d e : G.Dart) :
    (nonbacktrackingMatrix G ^ n) d e = (dartWalks G n d e).card := by
  classical
  induction n generalizing d with
  | zero =>
    rcases d with ⟨⟨a, b⟩, hab⟩
    rcases e with ⟨⟨c, d⟩, hcd⟩
    by_cases hbd : b = d
    · subst d
      by_cases hac : a = c <;>
        simp [dartWalks, dartExtensions, SimpleGraph.finsetWalkLength, Nonbacktracking,
          Walk.lastDart, Finset.filter_singleton, Matrix.one_apply, Dart.ext_iff, Prod.ext_iff, hac]
    · simp [dartWalks, dartExtensions, SimpleGraph.finsetWalkLength, Nonbacktracking,
        Matrix.one_apply, Dart.ext_iff, Prod.ext_iff, hbd]
  | succ n ih =>
    rw [pow_succ', nonbacktracking_mul_apply, dartWalks_succ,
      Finset.card_biUnion (cons_walks_disjoint G d.snd e.snd _)]
    simp only [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : d.fst = w.val
    · simp [h]
    · simp [h, ih]

end ErdosGyarfas
