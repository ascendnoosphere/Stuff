import ErdosGyarfas.SubgraphRank
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Spanning trees with short root paths, including induced graph balls. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Choosing one adjacent predecessor at each positive level gives a spanning tree. -/
theorem exists_spanning_tree_of_levels (root : V) (level : V → ℕ) (hroot : level root = 0)
    (hstep : ∀ v, v ≠ root → ∃ w, G.Adj v w ∧ level w + 1 = level v) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ v, ∃ p : T.Walk root v, p.length = level v := by
  classical
  let parent : V → V := fun v => if h : v = root then root else Classical.choose (hstep v h)
  have hp (v : V) (hv : v ≠ root) : G.Adj v (parent v) ∧ level (parent v) + 1 = level v := by
    dsimp [parent]
    rw [dif_neg hv]
    exact Classical.choose_spec (hstep v hv)
  let T : SimpleGraph V := {
    Adj := fun u v => (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u)
    symm := fun _ _ h => h.symm
    loopless := fun v h => by
      rcases h with ⟨hv, he⟩ | ⟨hv, he⟩ <;>
        have hh := (hp v hv).2 <;> rw [he] at hh <;> omega }
  have hTG : T ≤ G := by
    intro u v huv
    rcases huv with ⟨hu, he⟩ | ⟨hv, he⟩
    · exact he ▸ (hp u hu).1
    · exact (he ▸ (hp v hv).1).symm
  have hpaths (n : ℕ) : ∀ v, level v = n → ∃ p : T.Walk v root, p.length = level v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hn
      by_cases hv : v = root
      · subst v
        exact ⟨.nil, hroot.symm⟩
      have hlev := (hp v hv).2
      obtain ⟨q, hq⟩ := ih (level (parent v)) (by omega) (parent v) rfl
      refine ⟨Walk.cons (show T.Adj v (parent v) from Or.inl ⟨hv, rfl⟩) q, ?_⟩
      simpa only [Walk.length_cons, hq] using hlev
  have hTc : T.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨root, fun v => (hpaths (level v) v rfl).choose.reachable.symm⟩
  let F := (univ.erase root).image (fun v => s(v, parent v))
  have hsub : T.edgeFinset ⊆ F := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      have huv : T.Adj u v := by simpa using he
      rcases huv with ⟨hu, he⟩ | ⟨hv, he⟩
      · exact mem_image.mpr ⟨u, mem_erase.mpr ⟨hu, mem_univ _⟩, by rw [he]⟩
      · exact mem_image.mpr ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, by rw [he, Sym2.eq_swap]⟩
  have hecard : T.edgeFinset.card ≤ Fintype.card V - 1 := by
    have hh := (card_le_card hsub).trans (card_image_le (f := fun v => s(v, parent v)))
    simpa only [card_erase_of_mem (mem_univ root), card_univ] using hh
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  have heNat : Nat.card T.edgeSet + 1 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    omega
  have ht : T.IsTree := (SimpleGraph.isTree_iff_connected_and_card).mpr
    ⟨hTc, le_antisymm heNat hTc.card_vert_le_card_edgeSet_add_one⟩
  refine ⟨T, hTG, ht, ?_⟩
  intro v
  obtain ⟨p, hp⟩ := hpaths (level v) v rfl
  exact ⟨p.reverse, by simpa only [Walk.length_reverse] using hp⟩

omit [Fintype V] in
theorem exists_adj_distance_pred (hc : G.Connected) (root v : V) (hv : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist root w + 1 = G.dist root v := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (hv rfl).elim
  | @cons v w root hvw p =>
    have hwp : G.dist root w ≤ p.length := by
      rw [SimpleGraph.dist_comm]
      exact G.dist_le p
    have htri := hc.dist_triangle (u := root) (v := w) (w := v)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hvw.symm] at htri
    have hlen : p.length + 1 = G.dist root v := by
      simpa only [Walk.length_cons,
        SimpleGraph.dist_comm (G := G) (u := v) (v := root)] using hp
    exact ⟨w, hvw, by omega⟩

theorem exists_breadth_first_tree (hc : G.Connected) (root : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ v, ∃ p : T.Walk root v, p.length = G.dist root v := by
  apply exists_spanning_tree_of_levels G root (G.dist root) (by exact SimpleGraph.dist_self)
  exact exists_adj_distance_pred G hc root

def ballGraph (root : V) (h : ℕ) : SimpleGraph {v : V // G.dist root v ≤ h} :=
  G.induce {v | G.dist root v ≤ h}

theorem ball_has_short_spanning_tree (hc : G.Connected) (root : V) (h : ℕ) :
    ∃ T : SimpleGraph {v : V // G.dist root v ≤ h}, T ≤ ballGraph G root h ∧ T.IsTree ∧
      ∀ v, ∃ p : T.Walk ⟨root, by simp [G.dist_self]⟩ v, p.length ≤ h := by
  classical
  let rootB : {v : V // G.dist root v ≤ h} := ⟨root, by simp [G.dist_self]⟩
  have hstep (v : {v : V // G.dist root v ≤ h}) (hv : v ≠ rootB) :
      ∃ w, (ballGraph G root h).Adj v w ∧ G.dist root w + 1 = G.dist root v := by
    have hv' : (v : V) ≠ root := by intro he; exact hv (Subtype.ext he)
    obtain ⟨w, hw, hdist⟩ := exists_adj_distance_pred G hc root v hv'
    have hwb : G.dist root w ≤ h := by omega
    exact ⟨⟨w, hwb⟩, hw, hdist⟩
  obtain ⟨T, hTG, hT, hpaths⟩ := exists_spanning_tree_of_levels (ballGraph G root h)
    rootB (fun v => G.dist root v) (by exact SimpleGraph.dist_self) hstep
  refine ⟨T, hTG, hT, ?_⟩
  intro v
  obtain ⟨p, hp⟩ := hpaths v
  exact ⟨p, hp.trans_le v.property⟩

theorem ball_connected (hc : G.Connected) (root : V) (h : ℕ) : (ballGraph G root h).Connected := by
  obtain ⟨T, hTG, hT, _⟩ := ball_has_short_spanning_tree G hc root h
  exact hT.isConnected.mono hTG

end ErdosGyarfas
