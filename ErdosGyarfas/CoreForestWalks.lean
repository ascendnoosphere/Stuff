import ErdosGyarfas.GraphCore
import ErdosGyarfas.Walks

/-! Nonbacktracking walks traverse attached trees only before and after their core segment. -/

namespace ErdosGyarfas

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem nonbacktracking_map_iff (f : G →g H) (hf : Function.Injective f)
    {u v : V} (p : G.Walk u v) : Nonbacktracking (p.map f) ↔ Nonbacktracking p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    cases p with
    | nil => rfl
    | cons h' q =>
      change (f _ ≠ f _ ∧ Nonbacktracking ((Walk.cons h' q).map f)) ↔ _
      rw [ih, hf.ne_iff]
      rfl

theorem nonbacktracking_isPath_of_isAcyclic (hG : G.IsAcyclic)
    {u v : V} (p : G.Walk u v) (hp : Nonbacktracking p) : p.IsPath := by
  classical
  rcases nonbacktracking_path_or_cycle p hp with hpath | ⟨q, ⟨w, c, hc, _⟩, _⟩
  · exact hpath
  · exact (hG c hc).elim

variable (G) (K : G.Subgraph)

theorem coreRemainderForest_le : coreRemainderForest G K ≤ G := fun _ _ h => h.1

/-- A forest path between two core vertices has length zero. -/
theorem core_forest_path_nil
    (hroots : ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v)
    {x y : K.verts} (p : (coreRemainderForest G K).Walk x.val y.val) (hp : p.IsPath) :
    x = y ∧ p.length = 0 := by
  obtain ⟨r, _, huniq⟩ := hroots y.val
  have he : x.val = y.val := (huniq x.val ⟨x.property, ⟨p⟩⟩).trans
    (huniq y.val ⟨y.property, Reachable.refl _⟩).symm
  have hxy : x = y := Subtype.ext he
  subst y
  exact ⟨rfl, by rw [(Walk.isPath_iff_eq_nil p).mp hp]; rfl⟩

/-- The middle segment is nonempty; all other edges belong to the attached forest. -/
def HasCoreWalkFactorization {u v : V} (p : G.Walk u v) : Prop :=
  ∃ x y : K.verts, ∃ a : (coreRemainderForest G K).Walk u x.val,
    ∃ m : K.coe.Walk x y, ∃ b : (coreRemainderForest G K).Walk y.val v,
      0 < m.length ∧
      (a.mapLe (coreRemainderForest_le G K)).append
        ((m.map K.hom).append (b.mapLe (coreRemainderForest_le G K))) = p

theorem nonbacktracking_forest_or_core
    (hforest : (coreRemainderForest G K).IsAcyclic)
    (hroots : ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v)
    {u v : V} (p : G.Walk u v) (hp : Nonbacktracking p) :
    (∃ a : (coreRemainderForest G K).Walk u v,
      a.mapLe (coreRemainderForest_le G K) = p) ∨ HasCoreWalkFactorization G K p := by
  induction p with
  | nil => exact Or.inl ⟨Walk.nil, rfl⟩
  | @cons u w v huw p ih =>
    rcases ih hp.tail with ⟨a, ha⟩ | ⟨x, y, a, m, b, hm, heq⟩
    · by_cases hKuw : K.Adj u w
      · let x : K.verts := ⟨u, K.edge_vert hKuw⟩
        let y : K.verts := ⟨w, K.edge_vert hKuw.symm⟩
        refine Or.inr ⟨x, y, Walk.nil, Walk.cons (show K.coe.Adj x y from hKuw) Walk.nil, a, by simp, ?_⟩
        simp only [Walk.mapLe, Walk.map_nil, Walk.map_cons, Walk.nil_append, Walk.cons_append, ha]
      · refine Or.inl ⟨Walk.cons ⟨huw, hKuw⟩ a, ?_⟩
        simp only [Walk.mapLe, Walk.map_cons, ha]
    · by_cases hKuw : K.Adj u w
      · have hna : Nonbacktracking (a.mapLe (coreRemainderForest_le G K)) := by
          apply Nonbacktracking.of_append_left _ _
          rw [heq]
          exact hp.tail
        have hpa : a.IsPath := nonbacktracking_isPath_of_isAcyclic hforest a
          ((nonbacktracking_map_iff _ Function.injective_id a).mp hna)
        let wK : K.verts := ⟨w, K.edge_vert hKuw.symm⟩
        obtain ⟨hx, hlen⟩ := core_forest_path_nil G K hroots (x := wK) a hpa
        have hwx : w = x.val := congrArg Subtype.val hx
        subst w
        have hanil : a = Walk.nil := by cases a <;> simp_all
        subst a
        let uK : K.verts := ⟨u, K.edge_vert hKuw⟩
        refine Or.inr ⟨uK, y, Walk.nil, Walk.cons (show K.coe.Adj uK x from hKuw) m, b, by simp, ?_⟩
        simpa only [Walk.mapLe, Walk.map_nil, Walk.map_cons, Walk.nil_append,
          Walk.cons_append] using congrArg (Walk.cons huw) heq
      · refine Or.inr ⟨x, y, Walk.cons ⟨huw, hKuw⟩ a, m, b, hm, ?_⟩
        simpa only [Walk.mapLe, Walk.map_cons, Walk.cons_append] using congrArg (Walk.cons huw) heq

theorem coreWalkFactorization_paths {u v : V} {p : G.Walk u v} (hp : Nonbacktracking p)
    (hforest : (coreRemainderForest G K).IsAcyclic)
    {x y : K.verts} (a : (coreRemainderForest G K).Walk u x.val)
    (m : K.coe.Walk x y) (b : (coreRemainderForest G K).Walk y.val v)
    (heq : (a.mapLe (coreRemainderForest_le G K)).append
      ((m.map K.hom).append (b.mapLe (coreRemainderForest_le G K))) = p) :
    a.IsPath ∧ Nonbacktracking m ∧ b.IsPath := by
  rw [← heq] at hp
  have ha := hp.of_append_left _ _
  have hmb := hp.of_append_right _ _
  have hm := hmb.of_append_left _ _
  have hb := hmb.of_append_right _ _
  exact ⟨nonbacktracking_isPath_of_isAcyclic hforest a
      ((nonbacktracking_map_iff _ Function.injective_id a).mp ha),
    (nonbacktracking_map_iff K.hom Subtype.val_injective m).mp hm,
    nonbacktracking_isPath_of_isAcyclic hforest b
      ((nonbacktracking_map_iff _ Function.injective_id b).mp hb)⟩

theorem core_factorization_with_fixed_paths
    (hforest : (coreRemainderForest G K).IsAcyclic)
    (hroots : ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v)
    {u v : V} {x y : K.verts} (a : (coreRemainderForest G K).Path u x.val)
    (b : (coreRemainderForest G K).Path y.val v)
    (p : G.Walk u v) (hp : Nonbacktracking p) (hfac : HasCoreWalkFactorization G K p) :
    ∃ m : K.coe.Walk x y, 0 < m.length ∧ Nonbacktracking m ∧
      (a.val.mapLe (coreRemainderForest_le G K)).append
        ((m.map K.hom).append (b.val.mapLe (coreRemainderForest_le G K))) = p := by
  obtain ⟨x', y', a', m, b', hm, heq⟩ := hfac
  obtain ⟨ha', hnm, hb'⟩ := coreWalkFactorization_paths G K hp hforest a' m b' heq
  obtain ⟨rx, _, hux⟩ := hroots u
  have hxx : x' = x := Subtype.ext ((hux x'.val ⟨x'.property, ⟨a'.reverse⟩⟩).trans
    (hux x.val ⟨x.property, ⟨a.val.reverse⟩⟩).symm)
  obtain ⟨ry, _, huy⟩ := hroots v
  have hyy : y' = y := Subtype.ext ((huy y'.val ⟨y'.property, ⟨b'⟩⟩).trans
    (huy y.val ⟨y.property, ⟨b.val⟩⟩).symm)
  subst x'
  subst y'
  have hea : a' = a.val := congrArg Subtype.val (hforest.path_unique ⟨a', ha'⟩ a)
  have heb : b' = b.val := congrArg Subtype.val (hforest.path_unique ⟨b', hb'⟩ b)
  exact ⟨m, hm, hnm, by simpa only [hea, heb] using heq⟩

theorem forest_path_length_le_walk (hG : G.IsAcyclic) {u v : V}
    (p : G.Path u v) (q : G.Walk u v) : p.val.length ≤ q.length := by
  classical
  have he : p.val = q.bypass := congrArg Subtype.val (hG.path_unique p q.toPath)
  rw [he]
  exact q.length_bypass_le

/-- Equal-length tree paths and core-using walks have disjoint endpoints. -/
theorem forest_path_shorter_than_core_walk
    (hforest : (coreRemainderForest G K).IsAcyclic)
    (hroots : ∀ v : V, ∃! root : V, root ∈ K.verts ∧ (coreRemainderForest G K).Reachable root v)
    {u v : V} (a : (coreRemainderForest G K).Path u v)
    (p : G.Walk u v) (hfac : HasCoreWalkFactorization G K p) : a.val.length < p.length := by
  obtain ⟨x, y, a', m, b', hm, heq⟩ := hfac
  obtain ⟨r, _, huniq⟩ := hroots y.val
  have hxy : x = y := Subtype.ext ((huniq x.val ⟨x.property,
    ⟨(a'.reverse.append a.val).append b'.reverse⟩⟩).trans
      (huniq y.val ⟨y.property, Reachable.refl _⟩).symm)
  subst y
  have hlen := forest_path_length_le_walk (coreRemainderForest G K) hforest a (a'.append b')
  have he := congrArg Walk.length heq
  simp only [Walk.length_append, Walk.length_map] at hlen he
  omega

end ErdosGyarfas
