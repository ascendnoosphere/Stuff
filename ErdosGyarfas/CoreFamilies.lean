import ErdosGyarfas.CoreMerging
import ErdosGyarfas.CycleClusters

/-! Finite core families, coverage of short cycles, and maximal edge support. -/

namespace ErdosGyarfas

open SimpleGraph Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def coreFamilyUnion (F : Finset G.Subgraph) : G.Subgraph := ⨆ K ∈ F, K

def CoreFamilyInvariant (h R : ℕ) (F : Finset G.Subgraph) : Prop :=
  (F : Set G.Subgraph).Pairwise (fun A B => Disjoint A.verts B.verts) ∧
  (∀ K ∈ F, K.coe.Connected ∧ 1 ≤ cycleRank K.coe ∧ cycleRank K.coe ≤ R ∧
    Nat.card K.edgeSet ≤ (2 * cycleRank K.coe - 1) * (2 * h + 1) ∧
    ∀ v ∈ K.verts, 2 ≤ Nat.card (K.neighborSet v)) ∧
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ 2 * h + 1 → ∃ K ∈ F, p.toSubgraph ≤ K

omit [Fintype V] in
theorem le_coreFamilyUnion (F : Finset G.Subgraph) (K : G.Subgraph) (hK : K ∈ F) :
    K ≤ coreFamilyUnion G F := le_iSup_of_le K (le_iSup_of_le hK le_rfl)

omit [Fintype V] in
/-- A connector between distinct disjoint cores contributes an edge outside their entire family. -/
theorem connector_has_new_edge (F : Finset G.Subgraph)
    (hF : (F : Set G.Subgraph).Pairwise (fun A B => Disjoint A.verts B.verts))
    (A B : G.Subgraph) (hA : A ∈ F) (_hB : B ∈ F) (hAB : A ≠ B)
    {u v : V} (hu : u ∈ A.verts) (hv : v ∈ B.verts) (p : G.Walk u v) (hpos : 0 < p.length)
    (havoid : ∀ K ∈ F, ∀ w ∈ p.support, w ∈ K.verts → (w = u ∧ K = A) ∨ (w = v ∧ K = B)) :
    ∃ e ∈ p.toSubgraph.edgeSet, e ∉ (coreFamilyUnion G F).edgeSet := by
  classical
  cases p with
  | nil => simp at hpos
  | @cons u w v huw q =>
    refine ⟨s(u, w), ?_, ?_⟩
    · exact ((Walk.cons huw q).mem_edges_toSubgraph).mpr (by simp [Walk.edges_cons])
    · intro he
      simp only [coreFamilyUnion, Subgraph.edgeSet_iSup, Set.mem_iUnion] at he
      obtain ⟨K, hK, heK⟩ := he
      have huK : u ∈ K.verts := K.edge_vert heK
      have hwK : w ∈ K.verts := K.edge_vert (K.adj_symm heK)
      have hKA : K = A := by
        by_contra hne
        exact Set.disjoint_left.mp (hF hK hA hne) huK hu
      have hw : w ∈ (Walk.cons huw q).support := by simp
      rcases havoid K hK w hw hwK with ⟨hwu, _⟩ | ⟨_, hKB⟩
      · exact G.irrefl (hwu ▸ huw)
      · exact hAB (hKA.symm.trans hKB)

/-- Replacing two cores by their shortest merger preserves every invariant and strictly adds edges. -/
theorem coreFamily_merge (h R : ℕ) (F : Finset G.Subgraph) (hF : CoreFamilyInvariant G h R F)
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ (4 * R - 1) * (2 * h + 1))
    (hshort : ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ ∃ u ∈ A.verts, ∃ v ∈ B.verts,
      ∃ p : G.Walk u v, p.length ≤ 2 * h) :
    ∃ F' : Finset G.Subgraph, CoreFamilyInvariant G h R F' ∧
      (coreFamilyUnion G F).edgeSet ⊂ (coreFamilyUnion G F').edgeSet := by
  classical
  obtain ⟨A, hA, B, hB, hAB, u, hu, v, hv, p, hp, hpos, hlen, havoid⟩ :=
    exists_shortest_core_connector G F hF.1 (2 * h) hshort
  let M := A ⊔ p.toSubgraph ⊔ B
  let F' := insert M ((F.erase A).erase B)
  have hAM : A ≤ M := le_sup_of_le_left le_sup_left
  have hBM : B ≤ M := le_sup_right
  have hPM : p.toSubgraph ≤ M := le_sup_of_le_left le_sup_right
  have hMF' : M ∈ F' := mem_insert_self _ _
  have hkeep (K : G.Subgraph) (hK : K ∈ F) (hKA : K ≠ A) (hKB : K ≠ B) : K ∈ F' :=
    mem_insert_of_mem (mem_erase.mpr ⟨hKB, mem_erase.mpr ⟨hKA, hK⟩⟩)
  have hcover (K : G.Subgraph) (hK : K ∈ F) : ∃ K' ∈ F', K ≤ K' := by
    by_cases hKA : K = A
    · exact ⟨M, hMF', hKA ▸ hAM⟩
    by_cases hKB : K = B
    · exact ⟨M, hMF', hKB ▸ hBM⟩
    exact ⟨K, hkeep K hK hKA hKB, le_rfl⟩
  have hdisj (K : G.Subgraph) (hK : K ∈ (F.erase A).erase B) : Disjoint M.verts K.verts := by
    obtain ⟨hKB, hK⟩ := mem_erase.mp hK
    obtain ⟨hKA, hK⟩ := mem_erase.mp hK
    apply Set.disjoint_left.mpr
    intro w hwM hwK
    rcases hwM with (hwA | hwP) | hwB
    · exact Set.disjoint_left.mp (hF.1 hA hK hKA.symm) hwA hwK
    · rcases havoid K hK w ((p.mem_verts_toSubgraph).mp hwP) hwK with ⟨_, he⟩ | ⟨_, he⟩
      · exact hKA he
      · exact hKB he
    · exact Set.disjoint_left.mp (hF.1 hB hK hKB.symm) hwB hwK
  have hinv : CoreFamilyInvariant G h R F' := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC D hD hCD
      rcases mem_insert.mp hC with rfl | hC
      · rcases mem_insert.mp hD with rfl | hD
        · exact (hCD rfl).elim
        · exact hdisj D hD
      · rcases mem_insert.mp hD with rfl | hD
        · exact (hdisj C hC).symm
        · exact hF.1 (mem_of_mem_erase (mem_of_mem_erase hC))
            (mem_of_mem_erase (mem_of_mem_erase hD)) hCD
    · intro K hK
      rcases mem_insert.mp hK with rfl | hK
      · obtain ⟨hAc, hAr, hAR, hAe, hAmin⟩ := hF.2.1 A hA
        obtain ⟨hBc, hBr, hBR, hBe, hBmin⟩ := hF.2.1 B hB
        obtain ⟨hApath, hBpath⟩ := connector_endpoint_intersections G F A B hA hB hAB hu hv p havoid
        obtain ⟨hMc, hMr, hMR, hMe⟩ := merge_core_bounds G A B hAc hBc (hF.1 hA hB hAB)
          h R hAr hBr hAR hBR hAe hBe hno p hp hlen hApath hBpath
        exact ⟨hMc, hMr, hMR, hMe, merge_subgraphs_min_degree G A B hAmin hBmin hu hv p hp⟩
      · exact hF.2.1 K (mem_of_mem_erase (mem_of_mem_erase hK))
    · intro w q hq hqL
      obtain ⟨K, hK, hqK⟩ := hF.2.2 w q hq hqL
      obtain ⟨K', hK', hKK'⟩ := hcover K hK
      exact ⟨K', hK', hqK.trans hKK'⟩
  refine ⟨F', hinv, Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · apply Subgraph.edgeSet_mono
    apply iSup_le
    intro K
    apply iSup_le
    intro hK
    obtain ⟨K', hK', hKK'⟩ := hcover K hK
    exact hKK'.trans (le_coreFamilyUnion G F' K' hK')
  · intro heq
    obtain ⟨e, heP, heF⟩ := connector_has_new_edge G F hF.1 A B hA hB hAB hu hv p hpos havoid
    apply heF
    rw [heq]
    exact Subgraph.edgeSet_mono (hPM.trans (le_coreFamilyUnion G F' M hMF')) heP

/-- Short-cycle clusters give an admissible initial family, including the empty case. -/
theorem exists_coreFamily (h R : ℕ) (hR : 1 ≤ R)
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ (4 * R - 1) * (2 * h + 1)) :
    ∃ F : Finset G.Subgraph, CoreFamilyInvariant G h R F := by
  classical
  let C := (shortCycleIntersectionGraph G (2 * h + 1)).ConnectedComponent
  letI : Fintype C := Fintype.ofFinite C
  let F := (univ : Finset C).image (shortCycleCluster G (2 * h + 1))
  have hbudget : (R + 1) * (2 * h + 1) ≤ (4 * R - 1) * (2 * h + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro A hA B hB hAB
    obtain ⟨c, _, rfl⟩ := mem_image.mp hA
    obtain ⟨d, _, rfl⟩ := mem_image.mp hB
    apply shortCycleCluster_disjoint G (2 * h + 1) c d
    exact fun he => hAB (congrArg (shortCycleCluster G (2 * h + 1)) he)
  · intro K hK
    obtain ⟨c, _, rfl⟩ := mem_image.mp hK
    obtain ⟨hc, hr, hR', he, hmin⟩ := shortCycleCluster_bounds G (2 * h + 1) R _ hR hbudget hno c
    refine ⟨hc, hr, hR', he.trans ?_, hmin⟩
    apply Nat.mul_le_mul_right
    omega
  · intro v p hp hlen
    obtain ⟨c, hc⟩ := shortCycleCluster_covers G (2 * h + 1) p hp hlen
    exact ⟨_, mem_image.mpr ⟨c, mem_univ _, rfl⟩, hc⟩

/-- A family with maximal edge support admits no short connector between distinct cores. -/
theorem exists_separated_maximal_coreFamily (h R : ℕ) (hR : 1 ≤ R)
    (hno : ¬ ∃ J : G.Subgraph, J.coe.Connected ∧ cycleRank J.coe = R + 1 ∧
      Nat.card J.edgeSet ≤ (4 * R - 1) * (2 * h + 1)) :
    ∃ F : Finset G.Subgraph, CoreFamilyInvariant G h R F ∧
      (∀ F' : Finset G.Subgraph, CoreFamilyInvariant G h R F' →
        Nat.card (coreFamilyUnion G F').edgeSet ≤ Nat.card (coreFamilyUnion G F).edgeSet) ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ u ∈ A.verts, ∀ v ∈ B.verts,
        ∀ p : G.Walk u v, 2 * h < p.length := by
  classical
  let S := (univ : Finset (Finset G.Subgraph)).filter (CoreFamilyInvariant G h R)
  obtain ⟨F₀, hF₀⟩ := exists_coreFamily G h R hR hno
  have hS : S.Nonempty := ⟨F₀, mem_filter.mpr ⟨mem_univ _, hF₀⟩⟩
  obtain ⟨F, hFS, hmax⟩ := S.exists_max_image (fun F => Nat.card (coreFamilyUnion G F).edgeSet) hS
  have hF := (mem_filter.mp hFS).2
  have hmax' (F' : Finset G.Subgraph) (hF' : CoreFamilyInvariant G h R F') :
      Nat.card (coreFamilyUnion G F').edgeSet ≤ Nat.card (coreFamilyUnion G F).edgeSet :=
    hmax F' (mem_filter.mpr ⟨mem_univ _, hF'⟩)
  refine ⟨F, hF, hmax', ?_⟩
  intro A hA B hB hAB u hu v hv p
  by_contra hlen
  obtain ⟨F', hF', hstrict⟩ := coreFamily_merge G h R F hF hno
    ⟨A, hA, B, hB, hAB, u, hu, v, hv, p, by omega⟩
  have hlt := Set.ncard_lt_ncard hstrict
  have hle := hmax' F' hF'
  change Nat.card (coreFamilyUnion G F).edgeSet < Nat.card (coreFamilyUnion G F').edgeSet at hlt
  omega

end ErdosGyarfas
