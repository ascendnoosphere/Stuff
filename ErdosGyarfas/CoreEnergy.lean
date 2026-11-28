import ErdosGyarfas.Rank
import ErdosGyarfas.IharaBass
import ErdosGyarfas.WalkMatrices
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! The quantitative energy bound for a connected proper core. -/

namespace ErdosGyarfas

open SimpleGraph Finset Matrix

theorem core_cutoff_gt_one (R : ℕ) (hR : 3 ≤ R) :
    1 < (2 : ℝ) - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) := by
  have hR2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  linarith

variable {V : Type*}

def edgeSquare (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (x u - x v) ^ 2, by intro u v; ring⟩

@[simp] theorem edgeSquare_pair (x : V → ℝ) (u v : V) :
    edgeSquare x s(u, v) = (x u - x v) ^ 2 := rfl

theorem edgeSquare_nonneg (x : V → ℝ) (e : Sym2 V) : 0 ≤ edgeSquare x e := by
  induction e using Sym2.ind with | h u v => exact sq_nonneg _

variable {G : SimpleGraph V}

theorem walk_difference_sum (x : V → ℝ) {u v : V} (p : G.Walk u v) :
    (p.darts.map (fun d => x d.fst - x d.snd)).sum = x u - x v := by
  induction p with
  | nil => simp
  | cons _ p ih => simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]; simp

theorem walk_square_sum (x : V → ℝ) {u v : V} (p : G.Walk u v) :
    (p.darts.map (fun d => (x d.fst - x d.snd) ^ 2)).sum =
      (p.edges.map (edgeSquare x)).sum := by
  induction p with
  | nil => rfl
  | cons _ p ih => simp only [Walk.darts_cons, Walk.edges_cons, List.map_cons, List.sum_cons, ih]; rfl

variable [Fintype V] [DecidableEq V] (G) [DecidableRel G.Adj]

def edgeEnergy (x : V → ℝ) : ℝ := ∑ e ∈ G.edgeFinset, edgeSquare x e

omit [DecidableEq V] in
theorem edgeEnergy_nonneg (x : V → ℝ) : 0 ≤ edgeEnergy G x :=
  sum_nonneg fun e _ => edgeSquare_nonneg x e

theorem path_difference_sq_le_energy (x : V → ℝ) {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    (x u - x v) ^ 2 ≤ p.length * edgeEnergy G x := by
  classical
  have hd := Walk.darts_nodup_of_support_nodup hp.support_nodup
  have hcs := sum_mul_sq_le_sq_mul_sq p.darts.toFinset
    (fun d => x d.fst - x d.snd) (fun _ => (1 : ℝ))
  have hlen : (p.darts.toFinset.card : ℝ) = p.length := by
    rw [List.toFinset_card_of_nodup hd, Walk.length_darts]
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hcs
  rw [List.sum_toFinset _ hd, walk_difference_sum, hlen] at hcs
  have he : (∑ d ∈ p.darts.toFinset, (x d.fst - x d.snd) ^ 2) ≤ edgeEnergy G x := by
    rw [List.sum_toFinset _ hd, walk_square_sum,
      ← List.sum_toFinset _ hp.isTrail.edges_nodup]
    apply sum_le_sum_of_subset_of_nonneg
    · intro e he
      exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · intro e _ _
      exact edgeSquare_nonneg x e
  nlinarith [mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ p.length by positivity)]

/-- A shortest path to the degree-two set has only degree-three internal vertices. -/
theorem exists_path_to_degree_two (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2) (v : V) :
    ∃ (z : V) (p : G.Walk v z), G.degree z = 2 ∧ p.IsPath ∧
      p.length ≤ (univ.filter fun w => G.degree w = 3).card := by
  classical
  have hex : ∃ m : ℕ, ∃ (z : V) (p : G.Walk v z),
      G.degree z = 2 ∧ p.IsPath ∧ p.length = m := by
    obtain ⟨z, hz⟩ := hz
    obtain ⟨p, hp⟩ := hc.exists_isPath v z
    exact ⟨p.length, z, p, hz, hp, rfl⟩
  obtain ⟨z, p, hzd, hp, hpm⟩ := Nat.find_spec hex
  have hsplit : p.support.dropLast ++ [z] = p.support := by
    simpa only [Walk.getLast_support] using List.dropLast_append_getLast (by simp : p.support ≠ [])
  have hnodup : p.support.dropLast.Nodup ∧ [z].Nodup ∧ p.support.dropLast.Disjoint [z] :=
    List.nodup_append.mp (by rw [hsplit]; exact hp.support_nodup)
  have hsub : p.support.dropLast.toFinset ⊆ univ.filter fun w => G.degree w = 3 := by
    intro w hw
    have hw' := List.mem_toFinset.mp hw
    have hwz : w ≠ z := by
      intro he
      exact List.disjoint_left.mp hnodup.2.2 hw' (by simp [he])
    have hwm : w ∈ p.support := List.mem_of_mem_dropLast hw'
    have hw3 : G.degree w = 3 := by
      rcases hd w with hw2 | hw3
      · have hmin := Nat.find_min' hex
          ⟨w, p.takeUntil w hwm, hw2, hp.takeUntil hwm, rfl⟩
        have hlt := p.length_takeUntil_lt hwm hwz
        omega
      · exact hw3
    exact mem_filter.mpr ⟨mem_univ _, hw3⟩
  refine ⟨z, p, hzd, hp, ?_⟩
  have hcard := card_le_card hsub
  simpa only [List.toFinset_card_of_nodup hnodup.1, List.length_dropLast,
    Walk.length_support, Nat.add_sub_cancel] using hcard

theorem core_energy_bound (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2) (x : V → ℝ) :
    (∑ v : V, x v ^ 2) ≤
      (2 * ((univ.filter fun v => G.degree v = 3).card : ℝ) + 1) *
        (∑ z ∈ univ.filter (fun v => G.degree v = 2), x z ^ 2) +
      2 * ((univ.filter fun v => G.degree v = 3).card : ℝ) ^ 2 * edgeEnergy G x := by
  classical
  let Z := univ.filter fun v => G.degree v = 2
  let T := univ.filter fun v => G.degree v = 3
  let B : ℝ := T.card
  let S : ℝ := ∑ z ∈ Z, x z ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE := edgeEnergy_nonneg G x
  have hv (v : V) : x v ^ 2 ≤ 2 * S + 2 * B * edgeEnergy G x := by
    obtain ⟨z, p, hzd, hp, hlen⟩ := exists_path_to_degree_two G hc hd hz v
    have hzS : x z ^ 2 ≤ S := single_le_sum (fun w _ => sq_nonneg (x w)) (by simp [Z, hzd])
    have he := path_difference_sq_le_energy G x p hp
    have hlenr : (p.length : ℝ) ≤ B := by dsimp [B, T]; exact_mod_cast hlen
    have he' := mul_le_mul_of_nonneg_right hlenr hE
    nlinarith [sq_nonneg (x v - 2 * x z)]
  have hsum : (∑ v ∈ T, x v ^ 2) ≤ B * (2 * S + 2 * B * edgeEnergy G x) := by
    have he := sum_le_sum (fun v (_ : v ∈ T) => hv v)
    simpa only [sum_const, nsmul_eq_mul] using he
  have hpart : (∑ v : V, x v ^ 2) = S + ∑ v ∈ T, x v ^ 2 := by
    dsimp [S, Z, T]
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rcases hd v with h | h <;> simp [h]
  change (∑ v : V, x v ^ 2) ≤ (2 * B + 1) * S + 2 * B ^ 2 * edgeEnergy G x
  rw [hpart]
  nlinarith

theorem core_rank_energy_bound (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (x : V → ℝ) :
    (∑ v : V, x v ^ 2) ≤ 8 * ((R - 1 : ℕ) : ℝ) ^ 2 *
      (edgeEnergy G x + (1 / 2 : ℝ) * ∑ z ∈ univ.filter (fun v => G.degree v = 2), x z ^ 2) := by
  classical
  let B : ℝ := (univ.filter fun v => G.degree v = 3).card
  let r : ℝ := (R - 1 : ℕ)
  let S := ∑ z ∈ univ.filter (fun v => G.degree v = 2), x z ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr2 : 2 ≤ r := by dsimp [r]; exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hBr : B ≤ 2 * r := by
    have he := degree_three_card G hc hd
    have hm : (univ.filter fun v => G.degree v = 3).card ≤ 2 * (R - 1) := by omega
    dsimp [B, r]
    exact_mod_cast hm
  have hS : 0 ≤ S := sum_nonneg fun v _ => sq_nonneg _
  have hE := edgeEnergy_nonneg G x
  have h1 : 2 * B + 1 ≤ 4 * r ^ 2 := by nlinarith
  have h2 : 2 * B ^ 2 ≤ 8 * r ^ 2 := by nlinarith
  have he := core_energy_bound G hc hd hz x
  change (∑ v : V, x v ^ 2) ≤ (2 * B + 1) * S + 2 * B ^ 2 * edgeEnergy G x at he
  change (∑ v : V, x v ^ 2) ≤ 8 * r ^ 2 * (edgeEnergy G x + (1 / 2 : ℝ) * S)
  nlinarith [mul_le_mul_of_nonneg_right h1 hS, mul_le_mul_of_nonneg_right h2 hE]

omit [DecidableEq V] in
theorem dart_square_sum (x : V → ℝ) :
    (∑ d : G.Dart, (x d.fst - x d.snd) ^ 2) =
      ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
  classical
  rw [← Fintype.sum_prod_type (fun p : V × V => if G.Adj p.1 p.2 then (x p.1 - x p.2) ^ 2 else 0)]
  change _ = ∑ p : V × V, if G.Adj p.1 p.2 then (x p.1 - x p.2) ^ 2 else 0
  rw [← sum_filter]
  apply sum_bij (fun d _ => d.toProd)
  · intro d _
    exact mem_filter.mpr ⟨mem_univ _, d.adj⟩
  · intro d _ e _ he
    exact Dart.ext _ _ he
  · intro p hp
    exact ⟨⟨p, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩
  · intro d _
    rfl

theorem dart_square_sum_eq_twice_energy (x : V → ℝ) :
    (∑ d : G.Dart, (x d.fst - x d.snd) ^ 2) = 2 * edgeEnergy G x := by
  classical
  change (∑ d : G.Dart, edgeSquare x d.edge) = _
  rw [← sum_fiberwise_of_maps_to (fun (d : G.Dart) (_ : d ∈ univ) =>
    show d.edge ∈ G.edgeFinset from SimpleGraph.mem_edgeFinset.mpr d.edge_mem)]
  calc
    _ = ∑ e ∈ G.edgeFinset, (2 : ℝ) * edgeSquare x e := by
      apply sum_congr rfl
      intro e he
      have hcard := G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp he)
      calc
        _ = ∑ _d ∈ univ.filter (fun d : G.Dart => d.edge = e), edgeSquare x e := by
          apply sum_congr rfl
          intro d hd
          rw [(mem_filter.mp hd).2]
        _ = _ := by simp only [sum_const, nsmul_eq_mul, hcard, Nat.cast_ofNat]
    _ = _ := by rw [← mul_sum]; rfl

theorem lapMatrix_energy (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = edgeEnergy G x := by
  rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂' ℝ G,
    ← dart_square_sum, dart_square_sum_eq_twice_energy]
  ring

noncomputable def coreMatrix (β : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun v => β + ((G.degree v : ℝ) - 1) / β) - G.adjMatrix ℝ

theorem coreMatrix_quadratic (β : ℝ) (x : V → ℝ) :
    x ⬝ᵥ (coreMatrix G β *ᵥ x) = edgeEnergy G x +
      ∑ v : V, (β + ((G.degree v : ℝ) - 1) / β - G.degree v) * x v ^ 2 := by
  rw [← lapMatrix_energy, coreMatrix, Matrix.sub_mulVec, dotProduct_sub,
    SimpleGraph.lapMatrix, Matrix.sub_mulVec, dotProduct_sub]
  simp only [dotProduct, Matrix.mulVec_diagonal, SimpleGraph.degMatrix]
  have he : (∑ i : V, x i * ((β + ((G.degree i : ℝ) - 1) / β) * x i)) =
      (∑ i : V, x i * ((G.degree i : ℝ) * x i)) +
      ∑ i : V, (β + ((G.degree i : ℝ) - 1) / β - G.degree i) * x i ^ 2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [he]
  ring

theorem coreMatrix_two_quadratic (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (x : V → ℝ) :
    x ⬝ᵥ (coreMatrix G 2 *ᵥ x) = edgeEnergy G x +
      (1 / 2 : ℝ) * ∑ z ∈ univ.filter (fun v => G.degree v = 2), x z ^ 2 := by
  rw [coreMatrix_quadratic, sum_filter, mul_sum]
  congr 1
  apply sum_congr rfl
  intro v _
  rcases hd v with h | h <;> norm_num [h]

theorem core_diagonal_lower {c β : ℝ} (hc : 64 ≤ c) (hβ : 2 - 1 / c ≤ β)
    {d : ℕ} (hd : d = 2 ∨ d = 3) :
    2 + ((d : ℝ) - 1) / 2 - 1 / c ≤ β + ((d : ℝ) - 1) / β := by
  have hcp : 0 < c := by linarith
  have hinv : 0 < 1 / c := by positivity
  have hinvub : 1 / c ≤ 1 / 64 := by gcongr
  have hbp : 0 < β := by linarith
  have hdm : (1 : ℝ) ≤ (d : ℝ) - 1 ∧ (d : ℝ) - 1 ≤ 2 := by
    rcases hd with rfl | rfl <;> norm_num
  let b := 2 - 1 / c
  change b ≤ β at hβ
  have hb : 0 < b := by dsimp [b]; linarith
  have hβb : 0 ≤ β - b := sub_nonneg.mpr hβ
  have hprod : 2 < β * b := by
    have hbmin : (3 / 2 : ℝ) ≤ b := by dsimp [b]; linarith
    have hbb : (9 / 4 : ℝ) ≤ b * b := by nlinarith [sq_nonneg (b - 3 / 2)]
    have hmul := mul_le_mul_of_nonneg_right hβ (le_of_lt hb)
    exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 9 / 4) (hbb.trans hmul)
  have hmono : b + ((d : ℝ) - 1) / b ≤ β + ((d : ℝ) - 1) / β := by
    have hm := mul_nonneg hβb (show 0 ≤ β * b - ((d : ℝ) - 1) by linarith)
    have he : (β + ((d : ℝ) - 1) / β) - (b + ((d : ℝ) - 1) / b) =
        (β - b) * (β * b - ((d : ℝ) - 1)) / (b * β) := by
      field_simp [ne_of_gt hb, ne_of_gt hbp]
      ring
    have hn : 0 ≤ (β + ((d : ℝ) - 1) / β) - (b + ((d : ℝ) - 1) / b) := by
      rw [he]
      exact div_nonneg hm (le_of_lt (mul_pos hb hbp))
    linarith
  have hbase : 2 + ((d : ℝ) - 1) / 2 - 1 / c ≤ b + ((d : ℝ) - 1) / b := by
    have hlow : ((d : ℝ) - 1) / 2 ≤ ((d : ℝ) - 1) / b := by
      apply div_le_div_of_nonneg_left (by linarith) hb
      dsimp [b]
      linarith
    dsimp [b] at hlow ⊢
    linarith
  exact hbase.trans hmono

theorem coreMatrix_comparison {c β : ℝ} (hc : 64 ≤ c) (hβ : 2 - 1 / c ≤ β)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (x : V → ℝ) :
    x ⬝ᵥ (coreMatrix G 2 *ᵥ x) - (1 / c) * (∑ v : V, x v ^ 2) ≤
      x ⬝ᵥ (coreMatrix G β *ᵥ x) := by
  rw [coreMatrix_quadratic, coreMatrix_quadratic]
  have hs : (∑ v : V, ((2 + ((G.degree v : ℝ) - 1) / 2 - G.degree v) * x v ^ 2 -
      (1 / c) * x v ^ 2)) ≤
      ∑ v : V, (β + ((G.degree v : ℝ) - 1) / β - G.degree v) * x v ^ 2 := by
    apply sum_le_sum
    intro v _
    have he := mul_le_mul_of_nonneg_right (core_diagonal_lower hc hβ (hd v)) (sq_nonneg (x v))
    nlinarith
  rw [sum_sub_distrib, ← mul_sum] at hs
  linarith

/-- Lemma 10's quantitative lower bound, with the core rank as its graph hypothesis. -/
theorem coreMatrix_coercive (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (x : V → ℝ) :
    (1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) * (∑ v : V, x v ^ 2) ≤
      x ⬝ᵥ (coreMatrix G β *ᵥ x) := by
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  have hr2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : 64 ≤ c := by dsimp [c]; nlinarith
  have hcp : 0 < c := by linarith
  have he := core_rank_energy_bound G hc hd hz R hR hr x
  rw [← coreMatrix_two_quadratic G hd] at he
  have htwo : (2 / c) * (∑ v : V, x v ^ 2) ≤ x ⬝ᵥ (coreMatrix G 2 *ᵥ x) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hcp).mpr
    convert mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2) using 1
    dsimp [c]
    ring
  have hb := coreMatrix_comparison G hc64 hβ hd x
  change (1 / c) * (∑ v : V, x v ^ 2) ≤ _
  calc
    _ = (2 / c) * (∑ v : V, x v ^ 2) - (1 / c) * (∑ v : V, x v ^ 2) := by ring
    _ ≤ x ⬝ᵥ (coreMatrix G 2 *ᵥ x) - (1 / c) * (∑ v : V, x v ^ 2) := sub_le_sub_right htwo _
    _ ≤ _ := hb

theorem coreMatrix_isHermitian (β : ℝ) : (coreMatrix G β).IsHermitian := by
  apply (isHermitian_diagonal _).sub
  change (G.adjMatrix ℝ)ᴴ = G.adjMatrix ℝ
  rw [conjTranspose_eq_transpose_of_trivial, G.isSymm_adjMatrix]

theorem coreMatrix_posDef (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) :
    (coreMatrix G β).PosDef := by
  refine ⟨coreMatrix_isHermitian G β, ?_⟩
  intro x hx
  rw [star_trivial]
  have hrp : (0 : ℝ) < (R - 1 : ℕ) := by exact_mod_cast (show 0 < R - 1 by omega)
  have hs : 0 < ∑ v : V, x v ^ 2 := by
    apply sum_pos'
    · intro v _
      exact sq_nonneg _
    · obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
      exact ⟨v, mem_univ _, sq_pos_of_ne_zero (by simpa using hv)⟩
  exact (mul_pos (by positivity : 0 < 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) hs).trans_le
    (coreMatrix_coercive G hc hd hz R hR hr β hβ x)

theorem coreMatrix_det_pos (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) :
    0 < (coreMatrix G β).det := (coreMatrix_posDef G hc hd hz R hR hr β hβ).det_pos

omit [DecidableEq V] in
theorem adjacency_abs_comparison (x : V → ℝ) :
    -(fun v => |x v|) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun v => |x v|) ≤
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  rw [neg_dotProduct, SimpleGraph.dotProduct_mulVec_adjMatrix,
    SimpleGraph.dotProduct_mulVec_adjMatrix, ← sum_neg_distrib]
  apply sum_le_sum
  intro v _
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro w _
  split_ifs
  · rw [← abs_mul]
    exact neg_abs_le _
  · simp

/-- The same coercivity constant applies when the adjacency term has a plus sign. -/
theorem coreMatrix_plusAdj_coercive (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (x : V → ℝ) :
    (1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2)) * (∑ v : V, x v ^ 2) ≤
      x ⬝ᵥ ((diagonal (fun v => β + ((G.degree v : ℝ) - 1) / β) + G.adjMatrix ℝ) *ᵥ x) := by
  have he := coreMatrix_coercive G hc hd hz R hR hr β hβ (fun v => |x v|)
  simp only [sq_abs] at he
  have ha := adjacency_abs_comparison G x
  have hdiag : (fun v => |x v|) ⬝ᵥ (diagonal
      (fun v => β + ((G.degree v : ℝ) - 1) / β) *ᵥ fun v => |x v|) =
      x ⬝ᵥ (diagonal (fun v => β + ((G.degree v : ℝ) - 1) / β) *ᵥ x) := by
    simp only [dotProduct, mulVec_diagonal]
    apply sum_congr rfl
    intro v _
    calc
      _ = (β + ((G.degree v : ℝ) - 1) / β) * |x v| ^ 2 := by ring
      _ = (β + ((G.degree v : ℝ) - 1) / β) * x v ^ 2 := by rw [sq_abs]
      _ = _ := by ring
  rw [coreMatrix, sub_mulVec, dotProduct_sub, hdiag] at he
  rw [add_mulVec, dotProduct_add]
  rw [neg_dotProduct] at ha
  linarith only [he, ha]

theorem coreMatrix_inv_sq_le (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) (x : V → ℝ) :
    (∑ v : V, ((coreMatrix G β)⁻¹ *ᵥ x) v ^ 2) ≤
      (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ^ 2 * ∑ v : V, x v ^ 2 := by
  let c : ℝ := 16 * ((R - 1 : ℕ) : ℝ) ^ 2
  let y := (coreMatrix G β)⁻¹ *ᵥ x
  let S := ∑ v : V, y v ^ 2
  have hrp : (0 : ℝ) < (R - 1 : ℕ) := by exact_mod_cast (show 0 < R - 1 by omega)
  have hcp : 0 < c := by dsimp [c]; positivity
  have hdet := ne_of_gt (coreMatrix_det_pos G hc hd hz R hR hr β hβ)
  have hsol : coreMatrix G β *ᵥ y = x := by
    dsimp [y]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have he := coreMatrix_coercive G hc hd hz R hR hr β hβ y
  rw [hsol] at he
  have hS : 0 ≤ S := sum_nonneg fun v _ => sq_nonneg _
  have hdot : 0 ≤ y ⬝ᵥ x := (mul_nonneg (by positivity) hS).trans he
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) y x
  change (y ⬝ᵥ x) ^ 2 ≤ S * ∑ v : V, x v ^ 2 at hcs
  have hce : S ≤ c * (y ⬝ᵥ x) := by
    change (1 / c) * S ≤ y ⬝ᵥ x at he
    rw [one_div, ← div_eq_inv_mul] at he
    exact (div_le_iff₀ hcp).mp he |>.trans_eq (mul_comm _ _)
  have hsquare := pow_le_pow_left₀ hS hce 2
  have hmult := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
  change S ≤ c ^ 2 * ∑ v : V, x v ^ 2
  by_cases hzero : S = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    have hb : S * S ≤ S * (c ^ 2 * ∑ v : V, x v ^ 2) := by
      calc
        _ = S ^ 2 := by ring
        _ ≤ (c * (y ⬝ᵥ x)) ^ 2 := hsquare
        _ = c ^ 2 * (y ⬝ᵥ x) ^ 2 := mul_pow _ _ _
        _ ≤ _ := by convert hmult using 1; ring
    exact (mul_le_mul_left hpos).mp hb

theorem bassMatrix_eq_coreMatrix (β : ℝ) (hβ : β ≠ 0) :
    bassMatrix G β = β • coreMatrix G β := by
  ext v w
  by_cases h : v = w
  · subst w
    simp [bassMatrix, coreMatrix, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    field_simp
    ring
  · simp [bassMatrix, coreMatrix, Matrix.diagonal_apply, Matrix.one_apply, h, smul_eq_mul]

/-- No positive real directed-edge eigenvalue reaches the core cutoff. -/
theorem core_nonbacktracking_det_pos (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) :
    0 < (β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G).det := by
  have hr2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hinv : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  have hβ1 : 1 < β := by linarith
  have hβp : 0 < β := by linarith
  have hsq : 0 < β ^ 2 - 1 := by nlinarith
  have hdet : 0 < (bassMatrix G β).det := by
    rw [bassMatrix_eq_coreMatrix G β (ne_of_gt hβp), Matrix.det_smul]
    exact mul_pos (pow_pos hβp _) (coreMatrix_det_pos G hc hd hz R hR hr β hβ)
  rw [ihara_bass_reduction G β (by linarith : β ^ 2 ≠ 1)]
  positivity

theorem coreMatrix_expanded (β : ℝ) : coreMatrix G β = β • 1 - G.adjMatrix ℝ +
    β⁻¹ • (Matrix.diagonal (fun v => (G.degree v : ℝ)) - 1) := by
  ext v w
  by_cases h : v = w
  · subst w
    simp [coreMatrix, div_eq_mul_inv, smul_eq_mul]
    ring
  · simp [coreMatrix, Matrix.one_apply, Matrix.diagonal_apply, h, smul_eq_mul]

theorem coreMatrix_incidence (β : ℝ) (hβ : β ≠ 0) :
    coreMatrix G β * tailMatrix G =
      (tailMatrix G - β⁻¹ • headMatrix G) *
        (β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G) := by
  rw [coreMatrix_expanded, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, tail_mul_nonbacktracking]
  simp only [Matrix.smul_mul, head_mul_nonbacktracking, smul_smul,
    inv_mul_cancel₀ hβ, mul_inv_cancel₀ hβ, one_smul]
  module

theorem coreMatrix_head_incidence (β : ℝ) (hβ : β ≠ 0) :
    (β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G) *
      ((headMatrix G).transpose - β⁻¹ • (tailMatrix G).transpose) =
      (headMatrix G).transpose * coreMatrix G β := by
  have hh : nonbacktrackingMatrix G * (headMatrix G).transpose =
      (headMatrix G).transpose * G.adjMatrix ℝ - (tailMatrix G).transpose := by
    rw [nonbacktrackingMatrix_eq, Matrix.sub_mul, Matrix.mul_assoc,
      tail_mul_head_transpose, reversal_mul_head_transpose]
  have ht : nonbacktrackingMatrix G * (tailMatrix G).transpose =
      (headMatrix G).transpose * (Matrix.diagonal (fun v => (G.degree v : ℝ)) - 1) := by
    rw [nonbacktrackingMatrix_eq, Matrix.sub_mul, Matrix.mul_assoc,
      tail_mul_tail_transpose, reversal_mul_tail_transpose, Matrix.mul_sub, Matrix.mul_one]
  rw [coreMatrix_expanded, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hh, ht,
    Matrix.mul_add, Matrix.mul_sub, smul_smul, inv_mul_cancel₀ hβ, mul_inv_cancel₀ hβ, one_smul]
  module

/-- The core walk resolvent has the stated rational expression; convergence is separate. -/
theorem core_walk_resolvent (hc : G.Connected)
    (hd : ∀ v, G.degree v = 2 ∨ G.degree v = 3) (hz : ∃ z, G.degree z = 2)
    (R : ℕ) (hR : 3 ≤ R) (hr : cycleRank G ≤ R) (β : ℝ)
    (hβ : 2 - 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ β) :
    (1 : Matrix V V ℝ) + tailMatrix G *
      (β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G)⁻¹ * (headMatrix G).transpose =
      (β - β⁻¹) • (coreMatrix G β)⁻¹ := by
  have hr2 : (2 : ℝ) ≤ (R - 1 : ℕ) := by exact_mod_cast (show 2 ≤ R - 1 by omega)
  have hc64 : (64 : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hi : 1 / (16 * ((R - 1 : ℕ) : ℝ) ^ 2) ≤ (1 / 64 : ℝ) := by gcongr
  have hβp : 0 < β := by linarith
  let M := β • (1 : Matrix G.Dart G.Dart ℝ) - nonbacktrackingMatrix G
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (core_nonbacktracking_det_pos G hc hd hz R hR hr β hβ))
  have hQ : IsUnit (coreMatrix G β).det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (coreMatrix_det_pos G hc hd hz R hR hr β hβ))
  have he : coreMatrix G β *
      (1 + tailMatrix G * M⁻¹ * (headMatrix G).transpose) = (β - β⁻¹) • 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      coreMatrix_incidence G β (ne_of_gt hβp)]
    change coreMatrix G β + (tailMatrix G - β⁻¹ • headMatrix G) * M * M⁻¹ *
      (headMatrix G).transpose = _
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ hM, Matrix.sub_mul, Matrix.smul_mul,
      tail_mul_head_transpose, head_mul_head_transpose]
    ext v w
    by_cases h : v = w
    · subst w
      simp [coreMatrix, div_eq_mul_inv, smul_eq_mul]
      ring
    · simp [coreMatrix, Matrix.one_apply, Matrix.diagonal_apply, h, smul_eq_mul]
  have hf := congrArg (fun N => (coreMatrix G β)⁻¹ * N) he
  dsimp only at hf
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at hf
  exact hf

end ErdosGyarfas
