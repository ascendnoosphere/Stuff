import ErdosGyarfas.LocalCore
import ErdosGyarfas.CoreForestLayers

/-! The squared contribution of core-using walks retains the original operator-norm constant. -/

namespace ErdosGyarfas

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem core_exit_layer_walk_sq_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (hβsq : 2 ≤ β ^ 2) (h N : ℕ) (hN : N ≤ h) (u : V) :
    (∑ d ∈ range (N + 1), ∑ v : V,
      (2 : ℝ) ^ d * ((nonbacktrackingWalks G (N - d) u v).card : ℝ) ^ 2) ≤
      ((3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) ^ 2 * β ^ (2 * h) := by
  have hβ1 : 1 ≤ β := ((core_cutoff_gt_one R hR).trans_le hβ).le
  have hβp : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hβ1
  have hterm (d : ℕ) (hdN : d ≤ N) (v : V) :
      (2 : ℝ) ^ d * ((nonbacktrackingWalks G (N - d) u v).card : ℝ) ^ 2 ≤
      β ^ (2 * h) * (β⁻¹ ^ (N - d) * (nonbacktrackingWalks G (N - d) u v).card) ^ 2 := by
    let r := N - d
    let w : ℝ := (nonbacktrackingWalks G r u v).card
    have hcoef : (2 : ℝ) ^ d * β ^ (2 * r) ≤ β ^ (2 * h) := by
      calc
        _ ≤ (β ^ 2) ^ d * β ^ (2 * r) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) hβsq d) (by positivity)
        _ = β ^ (2 * N) := by rw [← pow_mul, ← pow_add]; congr 1; dsimp [r]; omega
        _ ≤ _ := pow_le_pow_right₀ hβ1 (Nat.mul_le_mul_left _ hN)
    have hcancel : β ^ (2 * r) * (β⁻¹ ^ r * w) ^ 2 = w ^ 2 := by
      have hinv : β ^ r * β⁻¹ ^ r = 1 := by rw [← mul_pow, mul_inv_cancel₀ hβp.ne', one_pow]
      calc
        _ = (β ^ r * β⁻¹ ^ r) ^ 2 * w ^ 2 := by rw [show 2 * r = r * 2 by omega, pow_mul]; ring
        _ = _ := by rw [hinv, one_pow, one_mul]
    change 2 ^ d * w ^ 2 ≤ β ^ (2 * h) * (β⁻¹ ^ r * w) ^ 2
    rw [← hcancel, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  calc
    _ ≤ ∑ d ∈ range (N + 1), ∑ v : V,
        β ^ (2 * h) * (β⁻¹ ^ (N - d) * (nonbacktrackingWalks G (N - d) u v).card) ^ 2 := by
      apply sum_le_sum
      intro d hdN
      exact sum_le_sum fun v _ => hterm d (by simpa only [mem_range, Nat.lt_succ_iff] using hdN) v
    _ = β ^ (2 * h) * ∑ d ∈ range (N + 1), ∑ v : V,
        (β⁻¹ ^ (N - d) * (nonbacktrackingWalks G (N - d) u v).card) ^ 2 := by simp only [mul_sum]
    _ = β ^ (2 * h) * ∑ r ∈ range (N + 1), ∑ v : V,
        (β⁻¹ ^ r * (nonbacktrackingWalks G r u v).card) ^ 2 := by
      congr 1
      simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun r =>
        ∑ v : V, (β⁻¹ ^ r * (nonbacktrackingWalks G r u v).card) ^ 2) (N + 1)
    _ ≤ β ^ (2 * h) * ((3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left (core_walk_square_sum_le G hc hd hz R hR hr β hβ hβ2 N u) (by positivity)
    _ = _ := mul_comm _ _

attribute [-instance] SimpleGraph.Subgraph.coeFiniteAt in
theorem coreUsingWalks_row_sq_le (hc : G.Connected) (K : G.Subgraph) (hKc : K.coe.Connected)
    (hd : ∀ v ∈ K.verts, Nat.card (K.neighborSet v) = 2 ∨ Nat.card (K.neighborSet v) = 3)
    (hz : ∃ z ∈ K.verts, Nat.card (K.neighborSet z) = 2)
    (hKeq : cycleRank K.coe = cycleRank G) (hmax : ∀ v, Nat.card (G.neighborSet v) ≤ 3)
    (R : ℕ) (hR : 3 ≤ R) (hKr : cycleRank K.coe ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (hβ2 : β ≤ 2)
    (hβsq : 2 ≤ β ^ 2) (h : ℕ) (u : V) :
    (∑ v : V, ((coreUsingWalks G K h u v).card : ℝ) ^ 2) ≤
      ((3 / 2 : ℝ) * (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) ^ 2 * β ^ (2 * h) := by
  classical
  let F := coreRemainderForest G K
  let level := coreDistance G K
  let C (v : V) : ℝ := (coreUsingWalks G K h u v).card
  obtain ⟨hforest, hroots⟩ := coreRemainderForest_of_rank_eq G hc K hKc hKeq
  obtain ⟨x, ⟨hx, hxu⟩, _⟩ := hroots u
  let xK : K.verts := ⟨x, hx⟩
  obtain ⟨a', ha'⟩ := hxu.symm.exists_isPath
  let a : F.Path u x := ⟨a', ha'⟩
  let N := h - a.val.length
  have hpoint (v : V) : C v ^ 2 ≤ ∑ y : K.verts, ∑ d ∈ range (N + 1),
      if v ∈ levelShell F level y.val d then ((nonbacktrackingWalks K.coe (N - d) xK y).card : ℝ) ^ 2 else 0 := by
    by_cases he : coreUsingWalks G K h u v = ∅
    · simp only [C, he, card_empty, Nat.cast_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      exact sum_nonneg fun y _ => sum_nonneg fun d _ => by split_ifs <;> positivity
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨hlen, hnp, hfac⟩ := (mem_coreUsingWalks G K h u v p).mp hp
    obtain ⟨y, ⟨hy, hyv⟩, _⟩ := hroots v
    let yK : K.verts := ⟨y, hy⟩
    obtain ⟨b', hb'⟩ := hyv.exists_isPath
    let b : F.Path y v := ⟨b', hb'⟩
    have hblen : b.val.length = level v := coreRemainderForest_path_length G K hc hKc hKeq (z := yK) b
    obtain ⟨m, _, _, heq⟩ := core_factorization_with_fixed_paths G K hforest hroots (x := xK) (y := yK) a b p hnp hfac
    have hlen' := congrArg Walk.length heq
    simp only [Walk.length_append, Walk.length_map] at hlen'
    have hvN : level v ≤ N := by dsimp only [N]; omega
    have hcnt : C v ≤ ((nonbacktrackingWalks K.coe (N - level v) xK yK).card : ℝ) := by
      have hh := coreUsingWalks_card_le G K hforest hroots h (x := xK) (y := yK) a b
      rw [hblen] at hh
      dsimp only [C, N]
      exact_mod_cast hh
    have hvmem : v ∈ levelShell F level yK.val (level v) := (mem_levelShell _ _ _ _ _).mpr ⟨hyv, rfl⟩
    calc
      _ ≤ ((nonbacktrackingWalks K.coe (N - level v) xK yK).card : ℝ) ^ 2 := pow_le_pow_left₀ (by dsimp [C]; positivity) hcnt 2
      _ = (if v ∈ levelShell F level yK.val (level v) then
          ((nonbacktrackingWalks K.coe (N - level v) xK yK).card : ℝ) ^ 2 else 0) := (if_pos hvmem).symm
      _ ≤ ∑ d ∈ range (N + 1), if v ∈ levelShell F level yK.val d then
          ((nonbacktrackingWalks K.coe (N - d) xK yK).card : ℝ) ^ 2 else 0 := by
        apply single_le_sum (f := fun d => if v ∈ levelShell F level yK.val d then
          ((nonbacktrackingWalks K.coe (N - d) xK yK).card : ℝ) ^ 2 else 0)
        · intro d _; split_ifs <;> positivity
        · exact mem_range.mpr (by omega)
      _ ≤ _ := single_le_sum (f := fun y : K.verts => ∑ d ∈ range (N + 1),
        if v ∈ levelShell F level y.val d then ((nonbacktrackingWalks K.coe (N - d) xK y).card : ℝ) ^ 2 else 0)
        (fun y _ => sum_nonneg fun d _ => by split_ifs <;> positivity) (mem_univ yK)
  have hmin (v : V) (hv : v ∈ K.verts) : 2 ≤ Nat.card (K.neighborSet v) := by
    rcases hd v hv with he | he <;> omega
  have hd' (v : K.verts) : K.coe.degree v = 2 ∨ K.coe.degree v = 3 := by
    rw [subgraph_coe_degree_eq_neighbor_card G K v]
    exact hd v v.property
  have hz' : ∃ v : K.verts, K.coe.degree v = 2 := by
    obtain ⟨z, hzK, hzd⟩ := hz
    exact ⟨⟨z, hzK⟩, (subgraph_coe_degree_eq_neighbor_card G K ⟨z, hzK⟩).trans hzd⟩
  calc
    _ ≤ ∑ v : V, ∑ y : K.verts, ∑ d ∈ range (N + 1), if v ∈ levelShell F level y.val d then
        ((nonbacktrackingWalks K.coe (N - d) xK y).card : ℝ) ^ 2 else 0 := sum_le_sum fun v _ => hpoint v
    _ = ∑ y : K.verts, ∑ v : V, ∑ d ∈ range (N + 1), if v ∈ levelShell F level y.val d then
        ((nonbacktrackingWalks K.coe (N - d) xK y).card : ℝ) ^ 2 else 0 := sum_comm
    _ = ∑ y : K.verts, ∑ d ∈ range (N + 1), ∑ v : V, if v ∈ levelShell F level y.val d then
        ((nonbacktrackingWalks K.coe (N - d) xK y).card : ℝ) ^ 2 else 0 := by
      apply sum_congr rfl
      intro y _
      exact sum_comm
    _ = ∑ y : K.verts, ∑ d ∈ range (N + 1), ((levelShell F level y.val d).card : ℝ) *
        ((nonbacktrackingWalks K.coe (N - d) xK y).card : ℝ) ^ 2 := by
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro d _
      have he : univ.filter (fun v => v ∈ levelShell F level y.val d) = levelShell F level y.val d := by ext v; simp
      rw [← sum_filter, he]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y : K.verts, ∑ d ∈ range (N + 1), (2 : ℝ) ^ d *
        ((nonbacktrackingWalks K.coe (N - d) xK y).card : ℝ) ^ 2 := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast coreRemainderForest_shell_card_le G K hc hKc hKeq hmax hmin y d
    _ = ∑ d ∈ range (N + 1), ∑ y : K.verts, (2 : ℝ) ^ d *
        ((nonbacktrackingWalks K.coe (N - d) xK y).card : ℝ) ^ 2 := sum_comm
    _ ≤ _ := core_exit_layer_walk_sq_le K.coe hKc hd' hz' R hR hKr β hβ hβ2 hβsq h N (Nat.sub_le _ _) xK

end ErdosGyarfas
