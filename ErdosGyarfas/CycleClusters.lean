import ErdosGyarfas.CoreConstruction

/-! Simple cycle subgraphs and the strict rank increase used to form short-cycle clusters. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem cycle_subgraph_neighbor_card {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (w : V) (hw : w ∈ p.toSubgraph.verts) : Nat.card (p.toSubgraph.neighborSet w) = 2 := by
  exact hp.ncard_neighborSet_toSubgraph_eq_two ((p.mem_verts_toSubgraph).mp hw)

theorem two_regular_subgraph_edge_card (C : G.Subgraph)
    (hC : ∀ v ∈ C.verts, Nat.card (C.neighborSet v) = 2) :
    Nat.card C.edgeSet = Nat.card C.verts := by
  have hd (v : C.verts) : Nat.card (C.neighborSet v) = 2 := hC v v.property
  have hs := subgraph_neighbor_card_sum G C
  simp only [hd, sum_const, card_univ, smul_eq_mul] at hs
  have hv : Nat.card C.verts = Fintype.card C.verts := Nat.card_eq_fintype_card
  omega

theorem two_regular_subgraph_rank (C : G.Subgraph) (hCc : C.coe.Connected)
    (hC : ∀ v ∈ C.verts, Nat.card (C.neighborSet v) = 2) : cycleRank C.coe = 1 := by
  have he := two_regular_subgraph_edge_card G C hC
  have hr := cycleRank_add_card_vertices C.coe hCc
  rw [subgraph_edge_card, he] at hr
  omega

theorem cycle_subgraph_rank {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    cycleRank p.toSubgraph.coe = 1 :=
  two_regular_subgraph_rank G p.toSubgraph p.toSubgraph_connected.coe
    (cycle_subgraph_neighbor_card G p hp)

theorem proper_two_regular_subgraph_has_small_degree (I C : G.Subgraph) (hIC : I ≤ C)
    (hCc : C.coe.Connected) (hIn : I.verts.Nonempty) (hIne : I ≠ C)
    (hC : ∀ v ∈ C.verts, Nat.card (C.neighborSet v) = 2) :
    ∃ v ∈ I.verts, Nat.card (I.neighborSet v) < 2 := by
  have hupper (v : V) (hv : v ∈ I.verts) : Nat.card (I.neighborSet v) ≤ 2 :=
    (Set.ncard_le_ncard (Subgraph.neighborSet_subset_of_subgraph hIC v)).trans_eq
      (hC v (hIC.1 hv))
  by_contra h
  push_neg at h
  apply hIne
  apply subgraph_eq_of_neighbor_card G I C hIC hCc hIn
  intro v hv
  exact (le_antisymm (hupper v hv) (h v hv)).trans (hC v (hIC.1 hv)).symm

theorem subgraph_edge_card_lt_verts_of_small_degree (I : G.Subgraph)
    (hmax : ∀ v ∈ I.verts, Nat.card (I.neighborSet v) ≤ 2)
    (hlow : ∃ v ∈ I.verts, Nat.card (I.neighborSet v) < 2) :
    Nat.card I.edgeSet < Nat.card I.verts := by
  have hs : (∑ v : I.verts, Nat.card (I.neighborSet v)) < ∑ _v : I.verts, (2 : ℕ) := by
    apply sum_lt_sum
    · intro v _
      exact hmax v v.property
    · obtain ⟨v, hv, hdeg⟩ := hlow
      exact ⟨⟨v, hv⟩, mem_univ _, hdeg⟩
  rw [subgraph_neighbor_card_sum G I] at hs
  simp only [sum_const, card_univ, smul_eq_mul] at hs
  have hv : Nat.card I.verts = Fintype.card I.verts := Nat.card_eq_fintype_card
  omega

/-- A new cycle that meets a connected subgraph strictly increases its rank. -/
theorem subgraph_rank_lt_sup_two_regular (S C : G.Subgraph) (hSc : S.coe.Connected)
    (hCc : C.coe.Connected) (hC : ∀ v ∈ C.verts, Nat.card (C.neighborSet v) = 2)
    (hinter : (S.verts ∩ C.verts).Nonempty)
    (hnew : ∃ e ∈ C.edgeSet, e ∉ S.edgeSet) : cycleRank S.coe < cycleRank (S ⊔ C).coe := by
  let I := S ⊓ C
  have hIC : I ≤ C := inf_le_right
  have hIne : I ≠ C := by
    intro heq
    obtain ⟨e, heC, heS⟩ := hnew
    apply heS
    have heI : e ∈ I.edgeSet := heq.symm ▸ heC
    exact Subgraph.edgeSet_mono (show I ≤ S from inf_le_left) heI
  have hmax (v : V) (hv : v ∈ I.verts) : Nat.card (I.neighborSet v) ≤ 2 :=
    (Set.ncard_le_ncard (Subgraph.neighborSet_subset_of_subgraph hIC v)).trans_eq
      (hC v (hIC.1 hv))
  have hlow := proper_two_regular_subgraph_has_small_degree G I C hIC hCc hinter hIne hC
  have hIcard := subgraph_edge_card_lt_verts_of_small_degree G I hmax hlow
  have hCcard := two_regular_subgraph_edge_card G C hC
  have hUc : (S ⊔ C).coe.Connected := ((Subgraph.Connected.mk hSc).sup ⟨hCc⟩ hinter).coe
  have hV : Nat.card (S ⊔ C).verts + Nat.card I.verts = Nat.card S.verts + Nat.card C.verts :=
    Set.ncard_union_add_ncard_inter S.verts C.verts
  have hE : Nat.card (S ⊔ C).edgeSet + Nat.card I.edgeSet = Nat.card S.edgeSet + Nat.card C.edgeSet := by
    change (S ⊔ C).edgeSet.ncard + (S ⊓ C).edgeSet.ncard = S.edgeSet.ncard + C.edgeSet.ncard
    rw [Subgraph.edgeSet_sup, Subgraph.edgeSet_inf]
    exact Set.ncard_union_add_ncard_inter S.edgeSet C.edgeSet
  have hRS := cycleRank_add_card_vertices S.coe hSc
  have hRU := cycleRank_add_card_vertices (S ⊔ C).coe hUc
  rw [subgraph_edge_card] at hRS hRU
  omega

theorem subgraph_rank_lt_sup_cycle (S : G.Subgraph) (hSc : S.coe.Connected)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (hinter : (S.verts ∩ p.toSubgraph.verts).Nonempty)
    (hnew : ∃ e ∈ p.toSubgraph.edgeSet, e ∉ S.edgeSet) :
    cycleRank S.coe < cycleRank (S ⊔ p.toSubgraph).coe :=
  subgraph_rank_lt_sup_two_regular G S p.toSubgraph hSc p.toSubgraph_connected.coe
    (cycle_subgraph_neighbor_card G p hp) hinter hnew

theorem subgraph_le_of_edgeSet_subset (A B : G.Subgraph)
    (hdegree : ∀ v ∈ A.verts, 0 < Nat.card (A.neighborSet v)) (hE : A.edgeSet ⊆ B.edgeSet) : A ≤ B := by
  constructor
  · intro v hv
    obtain ⟨w, hw⟩ := (Set.ncard_pos (s := A.neighborSet v) (by toFinite_tac)).mp (hdegree v hv)
    exact B.edge_vert (hE (show s(v, w) ∈ A.edgeSet from hw))
  · intro v w hvw
    exact hE (show s(v, w) ∈ A.edgeSet from hvw)

/-- The support of an intersecting family of short cycles obeys the cluster rank and size bounds. -/
theorem connected_cycle_family_rank_bound {ι : Type*} (C : ι → G.Subgraph)
    (Γ : SimpleGraph ι) (hΓ : Γ.Connected)
    (hmeets : ∀ i j, Γ.Adj i j → ((C i).verts ∩ (C j).verts).Nonempty)
    (hCc : ∀ i, (C i).coe.Connected)
    (hCdegree : ∀ i v, v ∈ (C i).verts → Nat.card ((C i).neighborSet v) = 2)
    (L R W : ℕ) (hR : 1 ≤ R) (hCsize : ∀ i, Nat.card (C i).edgeSet ≤ L)
    (hbudget : (R + 1) * L ≤ W)
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧ Nat.card J.edgeSet ≤ W) :
    (⨆ i, C i).coe.Connected ∧ 1 ≤ cycleRank (⨆ i, C i).coe ∧ cycleRank (⨆ i, C i).coe ≤ R ∧
      Nat.card (⨆ i, C i).edgeSet ≤ cycleRank (⨆ i, C i).coe * L ∧
      ∀ v ∈ (⨆ i, C i).verts, 2 ≤ Nat.card ((⨆ i, C i).neighborSet v) := by
  classical
  obtain ⟨i₀⟩ := hΓ.nonempty
  let U := ⨆ i, C i
  let good (S : G.Subgraph) := S ≤ U ∧ S.coe.Connected ∧ 1 ≤ cycleRank S.coe ∧
    cycleRank S.coe ≤ R ∧ Nat.card S.edgeSet ≤ cycleRank S.coe * L ∧ C i₀ ≤ S
  let A := (univ : Finset G.Subgraph).filter good
  have hr₀ : cycleRank (C i₀).coe = 1 := two_regular_subgraph_rank G (C i₀) (hCc i₀) (hCdegree i₀)
  have hgood₀ : good (C i₀) := by
    refine ⟨le_iSup C i₀, hCc i₀, ?_, ?_, ?_, le_rfl⟩
    · rw [hr₀]
    · rw [hr₀]
      exact hR
    · simpa only [hr₀, one_mul] using hCsize i₀
  have hAn : A.Nonempty := ⟨C i₀, mem_filter.mpr ⟨mem_univ _, hgood₀⟩⟩
  obtain ⟨S, hSA, hmax⟩ := A.exists_max_image (fun S => Nat.card S.edgeSet) hAn
  obtain ⟨hSU, hSc, hSpos, hSR, hSE, hS₀⟩ := (mem_filter.mp hSA).2
  have hclosed (i : ι) (hi : (S.verts ∩ (C i).verts).Nonempty) : C i ≤ S := by
    by_contra hnot
    have hnew : ∃ e ∈ (C i).edgeSet, e ∉ S.edgeSet := by
      by_contra h
      push_neg at h
      apply hnot
      apply subgraph_le_of_edgeSet_subset G (C i) S
      · intro v hv
        rw [hCdegree i v hv]
        norm_num
      · exact fun _ he => h _ he
    have hUc : (S ⊔ C i).coe.Connected := ((Subgraph.Connected.mk hSc).sup ⟨hCc i⟩ hi).coe
    have hstrict := subgraph_rank_lt_sup_two_regular G S (C i) hSc (hCc i) (hCdegree i) hi hnew
    have hsum := subgraph_edge_card_sup_le G S (C i)
    have hUW : Nat.card (S ⊔ C i).edgeSet ≤ W := by
      calc
        _ ≤ Nat.card S.edgeSet + Nat.card (C i).edgeSet := hsum
        _ ≤ cycleRank S.coe * L + L := Nat.add_le_add hSE (hCsize i)
        _ ≤ (R + 1) * L := by nlinarith only [Nat.mul_le_mul_right L hSR]
        _ ≤ W := hbudget
    have hUR := subgraph_rank_le_of_no_witness G R W hno (S ⊔ C i) hUc hUW
    have hUE : Nat.card (S ⊔ C i).edgeSet ≤ cycleRank (S ⊔ C i).coe * L := by
      have hm := Nat.mul_le_mul_right L (show cycleRank S.coe + 1 ≤ cycleRank (S ⊔ C i).coe by omega)
      nlinarith only [hsum, hSE, hCsize i, hm]
    have hgood : good (S ⊔ C i) :=
      ⟨sup_le hSU (le_iSup C i), hUc, by omega, hUR, hUE, le_sup_of_le_left hS₀⟩
    have hmax' := hmax (S ⊔ C i) (mem_filter.mpr ⟨mem_univ _, hgood⟩)
    obtain ⟨e, heC, heS⟩ := hnew
    have hproper : S.edgeSet ⊂ (S ⊔ C i).edgeSet := by
      apply Set.ssubset_iff_subset_ne.mpr
      refine ⟨Subgraph.edgeSet_mono le_sup_left, ?_⟩
      intro heq
      apply heS
      rw [heq]
      exact Subgraph.edgeSet_mono le_sup_right heC
    have hcard := Set.ncard_lt_ncard hproper
    change Nat.card S.edgeSet < Nat.card (S ⊔ C i).edgeSet at hcard
    omega
  have hstep (i j : ι) (hij : Γ.Adj i j) (hi : C i ≤ S) : C j ≤ S := by
    obtain ⟨v, hvi, hvj⟩ := hmeets i j hij
    exact hclosed j ⟨v, hi.1 hvi, hvj⟩
  have hwalk : ∀ {i j : ι}, Γ.Walk i j → C i ≤ S → C j ≤ S := by
    intro i j p
    induction p with
    | nil => exact id
    | @cons i j k hij p ih => exact fun hi => ih (hstep i j hij hi)
  have hcover (i : ι) : C i ≤ S := hwalk (Classical.choice (hΓ i₀ i)) hS₀
  have hUS : U ≤ S := iSup_le hcover
  have hSUeq : S = U := le_antisymm hSU hUS
  have hmin (v : V) (hv : v ∈ U.verts) : 2 ≤ Nat.card (U.neighborSet v) := by
    change v ∈ (⨆ i, C i).verts at hv
    rw [Subgraph.verts_iSup] at hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    calc
      _ = Nat.card ((C i).neighborSet v) := (hCdegree i v hi).symm
      _ ≤ _ := Set.ncard_le_ncard (Subgraph.neighborSet_subset_of_subgraph (le_iSup C i) v)
  change U.coe.Connected ∧ 1 ≤ cycleRank U.coe ∧ cycleRank U.coe ≤ R ∧
    Nat.card U.edgeSet ≤ cycleRank U.coe * L ∧ ∀ v ∈ U.verts, 2 ≤ Nat.card (U.neighborSet v)
  rw [← hSUeq] at hmin ⊢
  exact ⟨hSc, hSpos, hSR, hSE, hmin⟩

def IsShortCycleSubgraph (L : ℕ) (C : G.Subgraph) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ L ∧ p.toSubgraph = C

def shortCycleIntersectionGraph (L : ℕ) :
    SimpleGraph {C : G.Subgraph // IsShortCycleSubgraph G L C} where
  Adj C D := C ≠ D ∧ (C.val.verts ∩ D.val.verts).Nonempty
  symm := fun _ _ h => ⟨h.1.symm, by
    obtain ⟨v, hvC, hvD⟩ := h.2
    exact ⟨v, hvD, hvC⟩⟩
  loopless := fun _ h => h.1 rfl

def shortCycleCluster (L : ℕ) (c : (shortCycleIntersectionGraph G L).ConnectedComponent) :
    G.Subgraph := ⨆ i : c.supp, i.val.val

theorem shortCycleCluster_bounds (L R W : ℕ) (hR : 1 ≤ R) (hbudget : (R + 1) * L ≤ W)
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧ Nat.card J.edgeSet ≤ W)
    (c : (shortCycleIntersectionGraph G L).ConnectedComponent) :
    (shortCycleCluster G L c).coe.Connected ∧ 1 ≤ cycleRank (shortCycleCluster G L c).coe ∧
      cycleRank (shortCycleCluster G L c).coe ≤ R ∧
      Nat.card (shortCycleCluster G L c).edgeSet ≤ cycleRank (shortCycleCluster G L c).coe * L ∧
      ∀ v ∈ (shortCycleCluster G L c).verts, 2 ≤ Nat.card ((shortCycleCluster G L c).neighborSet v) := by
  let C : c.supp → G.Subgraph := fun i => i.val.val
  let Γ := (shortCycleIntersectionGraph G L).induce c.supp
  have hΓ : Γ.Connected := c.connected_induce_supp
  have hmeets (i j : c.supp) (hij : Γ.Adj i j) : ((C i).verts ∩ (C j).verts).Nonempty := hij.2
  have hCc (i : c.supp) : (C i).coe.Connected := by
    obtain ⟨v, p, _, _, heq⟩ := i.val.property
    change i.val.val.coe.Connected
    rw [← heq]
    exact p.toSubgraph_connected.coe
  have hCdegree (i : c.supp) (v : V) (hv : v ∈ (C i).verts) : Nat.card ((C i).neighborSet v) = 2 := by
    obtain ⟨w, p, hp, _, heq⟩ := i.val.property
    change v ∈ i.val.val.verts at hv
    change Nat.card (i.val.val.neighborSet v) = 2
    rw [← heq] at hv ⊢
    exact cycle_subgraph_neighbor_card G p hp v hv
  have hCsize (i : c.supp) : Nat.card (C i).edgeSet ≤ L := by
    obtain ⟨v, p, _, hlen, heq⟩ := i.val.property
    change Nat.card i.val.val.edgeSet ≤ L
    rw [← heq]
    exact (walk_subgraph_edge_card_le G p).trans hlen
  exact connected_cycle_family_rank_bound G C Γ hΓ hmeets hCc hCdegree L R W hR hCsize hbudget hno

omit [Fintype V] in
theorem shortCycleCluster_disjoint (L : ℕ)
    (c d : (shortCycleIntersectionGraph G L).ConnectedComponent) (hne : c ≠ d) :
    Disjoint (shortCycleCluster G L c).verts (shortCycleCluster G L d).verts := by
  apply Set.disjoint_left.mpr
  intro v hvc hvd
  simp only [shortCycleCluster, Subgraph.verts_iSup, Set.mem_iUnion] at hvc hvd
  obtain ⟨i, hi⟩ := hvc
  obtain ⟨j, hj⟩ := hvd
  have hic : (shortCycleIntersectionGraph G L).connectedComponentMk i.val = c :=
    (c.mem_supp_iff i.val).mp i.property
  have hjd : (shortCycleIntersectionGraph G L).connectedComponentMk j.val = d :=
    (d.mem_supp_iff j.val).mp j.property
  have hij : (shortCycleIntersectionGraph G L).connectedComponentMk i.val =
      (shortCycleIntersectionGraph G L).connectedComponentMk j.val := by
    by_cases heq : i.val = j.val
    · rw [heq]
    · exact ConnectedComponent.sound (Adj.reachable (show (shortCycleIntersectionGraph G L).Adj i.val j.val from
        ⟨heq, ⟨v, hi, hj⟩⟩))
  exact hne (hic.symm.trans (hij.trans hjd))

omit [Fintype V] in
theorem shortCycleCluster_covers (L : ℕ) {v : V} (p : G.Walk v v) (hp : p.IsCycle) (hlen : p.length ≤ L) :
    ∃ c : (shortCycleIntersectionGraph G L).ConnectedComponent, p.toSubgraph ≤ shortCycleCluster G L c := by
  let i : {C : G.Subgraph // IsShortCycleSubgraph G L C} := ⟨p.toSubgraph, v, p, hp, hlen, rfl⟩
  let c := (shortCycleIntersectionGraph G L).connectedComponentMk i
  have hi : i ∈ c.supp := (c.mem_supp_iff i).mpr rfl
  exact ⟨c, le_iSup (fun j : c.supp => j.val.val) ⟨i, hi⟩⟩

end ErdosGyarfas
