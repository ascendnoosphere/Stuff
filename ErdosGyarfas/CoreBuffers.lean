import ErdosGyarfas.CoreExpansion

/-! Maximal core families have rank-preserving induced neighborhoods. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def coreBufferForest (K : G.Subgraph) (h : ℕ) : SimpleGraph (coreNeighborhood G K h).verts where
  Adj u v := (coreNeighborhood G K h).Adj u v ∧ ¬ K.Adj u v
  symm := fun _ _ hadj => ⟨hadj.1.symm, fun hK => hadj.2 hK.symm⟩
  loopless := fun _ hadj => G.irrefl ((coreNeighborhood G K h).adj_sub hadj.1)

/-- A rank-increasing buffer expansion strictly enlarges an admissible core family's support. -/
theorem coreFamily_expand (h R : ℕ) (hR : 1 ≤ R) (F : Finset G.Subgraph)
    (hF : CoreFamilyInvariant G h R F)
    (hN : (F : Set G.Subgraph).Pairwise (fun A B =>
      Disjoint (coreNeighborhood G A h).verts (coreNeighborhood G B h).verts))
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (K : G.Subgraph) (hK : K ∈ F)
    (hlarge : cycleRank K.coe < cycleRank (coreNeighborhood G K h).coe) :
    ∃ F' : Finset G.Subgraph, CoreFamilyInvariant G h R F' ∧
      (coreFamilyUnion G F).edgeSet ⊂ (coreFamilyUnion G F').edgeSet := by
  classical
  obtain ⟨hKc, hKr, hKR, hKe, hKmin⟩ := hF.2.1 K hK
  obtain ⟨M, hKM, hMN, hMc, hMr, hMe, hMmin⟩ := exists_short_core_expansion G K hKc hKmin h hlarge
  have hsize : Nat.card M.edgeSet ≤ (2 * cycleRank M.coe - 1) * (2 * h + 1) := by
    have hh : Nat.card M.edgeSet ≤ ((2 * cycleRank K.coe - 1) + 1) * (2 * h + 1) := by
      rw [Nat.add_mul, one_mul]
      omega
    apply hh.trans
    apply Nat.mul_le_mul_right
    omega
  have hbudget : Nat.card M.edgeSet ≤ (4 * R - 1) * (2 * h + 1) := by
    have hh : Nat.card M.edgeSet ≤ ((2 * cycleRank K.coe - 1) + 1) * (2 * h + 1) := by
      rw [Nat.add_mul, one_mul]
      omega
    apply hh.trans
    apply Nat.mul_le_mul_right
    omega
  have hMR := subgraph_rank_le_of_no_witness G R _ hno M hMc hbudget
  have hMpos : 1 ≤ cycleRank M.coe := by omega
  let F' := insert M (F.erase K)
  have hMF' : M ∈ F' := mem_insert_self _ _
  have hcover (A : G.Subgraph) (hA : A ∈ F) : ∃ B ∈ F', A ≤ B := by
    by_cases hAK : A = K
    · exact ⟨M, hMF', hAK ▸ hKM⟩
    · exact ⟨A, mem_insert_of_mem (mem_erase.mpr ⟨hAK, hA⟩), le_rfl⟩
  have hdisj (A : G.Subgraph) (hA : A ∈ F.erase K) : Disjoint M.verts A.verts := by
    obtain ⟨hAK, hA⟩ := mem_erase.mp hA
    exact (hN hK hA hAK.symm).mono hMN.1 (le_coreNeighborhood G A h).1
  have hinv : CoreFamilyInvariant G h R F' := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA B hB hAB
      rcases mem_insert.mp hA with rfl | hArest
      · rcases mem_insert.mp hB with rfl | hBrest
        · exact (hAB rfl).elim
        · exact hdisj B hBrest
      · rcases mem_insert.mp hB with rfl | hBrest
        · exact (hdisj A hArest).symm
        · exact hF.1 (mem_of_mem_erase hArest) (mem_of_mem_erase hBrest) hAB
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact ⟨hMc, hMpos, hMR, hsize, hMmin⟩
      · exact hF.2.1 A (mem_of_mem_erase hA)
    · intro v p hp hlen
      obtain ⟨A, hA, hpA⟩ := hF.2.2 v p hp hlen
      obtain ⟨B, hB, hAB⟩ := hcover A hA
      exact ⟨B, hB, hpA.trans hAB⟩
  have hnew : ∃ e ∈ M.edgeSet, e ∉ K.edgeSet := by
    apply Classical.byContradiction
    intro hn
    push_neg at hn
    have hMK : M ≤ K := subgraph_le_of_edgeSet_subset G M K
      (fun v hv => lt_of_lt_of_le (by decide : 0 < 2) (hMmin v hv)) hn
    have hh := subgraph_cycleRank_mono G M K hMK hMc hKc
    omega
  obtain ⟨e, heM, heK⟩ := hnew
  have heF : e ∉ (coreFamilyUnion G F).edgeSet := by
    intro he
    simp only [coreFamilyUnion, Subgraph.edgeSet_iSup, Set.mem_iUnion] at he
    obtain ⟨A, hA, heA⟩ := he
    by_cases hAK : A = K
    · exact heK (hAK ▸ heA)
    have hd := hdisj A (mem_erase.mpr ⟨hAK, hA⟩)
    induction e using Sym2.ind with
    | h u v => exact Set.disjoint_left.mp hd (M.edge_vert heM) (A.edge_vert heA)
  refine ⟨F', hinv, Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · apply Subgraph.edgeSet_mono
    apply iSup_le
    intro A
    apply iSup_le
    intro hA
    obtain ⟨B, hB, hAB⟩ := hcover A hA
    exact hAB.trans (le_coreFamilyUnion G F' B hB)
  · intro heq
    apply heF
    rw [heq]
    exact Subgraph.edgeSet_mono (le_coreFamilyUnion G F' M hMF') heM

/-- The induced buffers of a maximal family have exactly their cores' ranks. -/
theorem exists_rank_preserving_core_buffers [DecidableRel G.Adj] (hc : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (h R : ℕ) (hR : 1 ≤ R)
    (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ (4 * R - 1) * (2 * h + 1)) :
    ∃ F : Finset G.Subgraph, CoreFamilyInvariant G h R F ∧
      (∀ K ∈ F, (∀ v ∈ K.verts, Nat.card (K.neighborSet v) = 2 ∨ Nat.card (K.neighborSet v) = 3) ∧
        ∃ v ∈ K.verts, Nat.card (K.neighborSet v) = 2) ∧
      (F : Set G.Subgraph).Pairwise (fun A B =>
        Disjoint (coreNeighborhood G A h).verts (coreNeighborhood G B h).verts) ∧
      ∀ K ∈ F, cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe := by
  classical
  obtain ⟨F, hF, hmax, hproper, hN⟩ := exists_separated_proper_coreFamily G hc h3 h R hR horder hno
  refine ⟨F, hF, hproper, hN, ?_⟩
  intro K hK
  have hKc := (hF.2.1 K hK).1
  obtain ⟨T, _, hTN, hTv, hTc, hTr, _⟩ := exists_coreNeighborhood_extension G K hKc h
  have hNc : (coreNeighborhood G K h).coe.Connected :=
    ((Subgraph.Connected.mk hTc).mono hTN hTv).coe
  have hlo := subgraph_cycleRank_mono G K (coreNeighborhood G K h) (le_coreNeighborhood G K h) hKc hNc
  apply le_antisymm _ hlo
  by_contra hh
  obtain ⟨F', hF', hstrict⟩ := coreFamily_expand G h R hR F hF hN hno K hK (by omega)
  have hlt := Set.ncard_lt_ncard hstrict
  have hle := hmax F' hF'
  change Nat.card (coreFamilyUnion G F).edgeSet < Nat.card (coreFamilyUnion G F').edgeSet at hlt
  omega

/-- Every buffer edge outside the core follows one decreasing-level parent relation. -/
theorem exists_coreBufferParents (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe) :
    ∃ par : (coreNeighborhood G K h).verts → (coreNeighborhood G K h).verts,
      (∀ v, coreDistance G K v.val ≠ 0 → (coreBufferForest G K h).Adj v (par v) ∧
        coreDistance G K (par v).val + 1 = coreDistance G K v.val) ∧
      ∀ u v, (coreBufferForest G K h).Adj u v →
        (coreDistance G K v.val + 1 = coreDistance G K u.val ∧ par u = v) ∨
        (coreDistance G K u.val + 1 = coreDistance G K v.val ∧ par v = u) := by
  classical
  let N := coreNeighborhood G K h
  obtain ⟨parent, T, hKT, hTv, hTc, hTr, _, hparent, hedges, _⟩ := exists_rooted_level_extension G K hKc
    N.verts (le_coreNeighborhood G K h).1 (coreDistance G K) (fun _ hv => coreDistance_zero_of_mem G K hv)
    (fun _ hv hvK => coreDistance_predecessor G K h hv hvK)
  have hTN : T ≤ N := ⟨hTv.le, fun _ _ hadj =>
    ⟨hTv.le (T.edge_vert hadj), hTv.le (T.edge_vert hadj.symm), T.adj_sub hadj⟩⟩
  have hNc : N.coe.Connected := ((Subgraph.Connected.mk hTc).mono hTN hTv).coe
  have hTeq : T = N := subgraph_eq_of_rank_and_verts G T N hTN hTc hNc hTv (hTr.trans hrank.symm)
  have hNedges (u v : V) : N.Adj u v ↔ K.Adj u v ∨
      (u ∈ N.verts ∧ u ∉ K.verts ∧ parent u = v) ∨ (v ∈ N.verts ∧ v ∉ K.verts ∧ parent v = u) := by
    simpa only [hTeq] using hedges u v
  let level (v : N.verts) := coreDistance G K v
  let par (v : N.verts) : N.verts := if hv : v.val ∉ K.verts then
    ⟨parent v, (hparent v v.property hv).1⟩ else v
  have hzero (v : N.verts) : level v = 0 ↔ v.val ∈ K.verts := by
    obtain ⟨u, hu, p, _⟩ := v.property
    exact coreDistance_zero_iff G K ⟨u, hu, ⟨p⟩⟩
  have hpar_val (v : N.verts) (hv : v.val ∉ K.verts) : (par v).val = parent v := by
    dsimp [par]
    rw [dif_pos hv]
  have hstep (v : N.verts) (hv : level v ≠ 0) :
      (coreBufferForest G K h).Adj v (par v) ∧ level (par v) + 1 = level v := by
    have hvK : v.val ∉ K.verts := fun hK => hv ((hzero v).mpr hK)
    obtain ⟨hw, hadj, hlevel⟩ := hparent v v.property hvK
    have he := hpar_val v hvK
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact ⟨v.property, (par v).property, by simpa only [he] using hadj⟩
    · intro hadjK
      exact hvK (K.edge_vert hadjK)
    · change coreDistance G K (par v).val + 1 = coreDistance G K v.val
      rw [he]
      exact hlevel
  have hedge (u v : N.verts) (huv : (coreBufferForest G K h).Adj u v) :
      (level v + 1 = level u ∧ par u = v) ∨ (level u + 1 = level v ∧ par v = u) := by
    rcases (hNedges u v).mp huv.1 with hK | ⟨hu, huK, he⟩ | ⟨hv, hvK, he⟩
    · exact (huv.2 hK).elim
    · refine Or.inl ⟨?_, Subtype.ext ((hpar_val u huK).trans he)⟩
      have hh := (hparent u hu huK).2.2
      simpa only [he] using hh
    · refine Or.inr ⟨?_, Subtype.ext ((hpar_val v hvK).trans he)⟩
      have hh := (hparent v hv hvK).2.2
      simpa only [he] using hh
  exact ⟨par, hstep, hedge⟩

/-- Equal core and buffer ranks exclude every edge outside a singly rooted parent forest. -/
theorem coreBufferForest_of_rank_eq (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe) :
    (coreBufferForest G K h).IsAcyclic ∧
      ∀ c : (coreBufferForest G K h).ConnectedComponent,
        ∃! v, v ∈ c.supp ∧ v.val ∈ K.verts := by
  classical
  obtain ⟨par, hstep, hedge⟩ := exists_coreBufferParents G K hKc h hrank
  let level (v : (coreNeighborhood G K h).verts) := coreDistance G K v.val
  have hzero (v : (coreNeighborhood G K h).verts) : level v = 0 ↔ v.val ∈ K.verts := by
    obtain ⟨u, hu, p, _⟩ := v.property
    exact coreDistance_zero_iff G K ⟨u, hu, ⟨p⟩⟩
  refine ⟨isAcyclic_of_parent_levels (coreBufferForest G K h) level par hedge, ?_⟩
  intro c
  simpa only [hzero] using parent_levels_unique_root (coreBufferForest G K h) level par hstep hedge c

theorem coreBufferForest_core_roots_eq (K : G.Subgraph) (hKc : K.coe.Connected) (h : ℕ)
    (hrank : cycleRank (coreNeighborhood G K h).coe = cycleRank K.coe)
    (z w : K.verts) (v : (coreNeighborhood G K h).verts)
    (hz : (coreBufferForest G K h).Reachable ⟨z.val, (le_coreNeighborhood G K h).1 z.property⟩ v)
    (hw : (coreBufferForest G K h).Reachable ⟨w.val, (le_coreNeighborhood G K h).1 w.property⟩ v) : z = w := by
  let H := coreBufferForest G K h
  let rz : (coreNeighborhood G K h).verts := ⟨z.val, (le_coreNeighborhood G K h).1 z.property⟩
  let rw : (coreNeighborhood G K h).verts := ⟨w.val, (le_coreNeighborhood G K h).1 w.property⟩
  let c := H.connectedComponentMk rz
  obtain ⟨r, _, huniq⟩ := (coreBufferForest_of_rank_eq G K hKc h hrank).2 c
  have hzc : rz ∈ c.supp := (c.mem_supp_iff rz).mpr rfl
  have hwc : rw ∈ c.supp := (c.mem_supp_iff rw).mpr (ConnectedComponent.sound (hz.trans hw.symm)).symm
  have he : rz = rw := (huniq rz ⟨hzc, z.property⟩).trans (huniq rw ⟨hwc, w.property⟩).symm
  exact Subtype.ext (congrArg (fun v : (coreNeighborhood G K h).verts => v.val) he)

/-- Disjoint proper cores cover all short cycles and have singly rooted forest buffers. -/
theorem exists_disjoint_core_buffers [DecidableRel G.Adj] (hc : G.Connected)
    (h3 : G.IsRegularOfDegree 3) (h R : ℕ) (hR : 1 ≤ R)
    (horder : 2 * (R - 1) < Fintype.card V)
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ (4 * R - 1) * (2 * h + 1)) :
    ∃ F : Finset G.Subgraph, CoreFamilyInvariant G h R F ∧
      (∀ K ∈ F, (∀ v ∈ K.verts, Nat.card (K.neighborSet v) = 2 ∨ Nat.card (K.neighborSet v) = 3) ∧
        ∃ v ∈ K.verts, Nat.card (K.neighborSet v) = 2) ∧
      (F : Set G.Subgraph).Pairwise (fun A B =>
        Disjoint (coreNeighborhood G A h).verts (coreNeighborhood G B h).verts) ∧
      ∀ K ∈ F, (coreBufferForest G K h).IsAcyclic ∧
        ∀ c : (coreBufferForest G K h).ConnectedComponent,
          ∃! v, v ∈ c.supp ∧ v.val ∈ K.verts := by
  obtain ⟨F, hF, hproper, hN, hrank⟩ := exists_rank_preserving_core_buffers G hc h3 h R hR horder hno
  exact ⟨F, hF, hproper, hN, fun K hK => coreBufferForest_of_rank_eq G K (hF.2.1 K hK).1 h (hrank K hK)⟩

end ErdosGyarfas
