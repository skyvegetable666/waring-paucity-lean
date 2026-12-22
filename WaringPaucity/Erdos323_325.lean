import WaringPaucity.Main

/-!
# Applications to Erdős Problems #323 and #325

Formalizes Corollary 1.2 of the paper in Lean 4 (no custom postulates, fully proved):
Let `f_erdos k s N` denote the number of integers `0 ≤ n ≤ N` representable as a sum of `s`
nonnegative `k`-th powers (`f_{k, s}(N)` in Erdős Problems #323 and #325).

1. **Second-Moment Cauchy–Schwarz Bound (`cauchy_schwarz_distinct_sums`)**:
   Whenever `s * B ^ k ≤ N`, `((B : ℝ) ^ s) ^ 2 ≤ (f_erdos k s N : ℝ) * (I s k B : ℝ)`.
2. **Erdős Problem #323, Subcritical Case `2 ≤ s < k` (`erdos_323_subcritical`)**:
   From `waring_paucity_from_oai` (`I s k B = s! B^s + O(B^{s - 1/2})`), there exists `c > 0`
   such that `f_erdos k s N ≥ c * N^{s / k}` for all `N ≥ 2^k * s`.
3. **Erdős Problem #325 for all `k ≥ 4` (`erdos_325_ge_four`)**:
   Specializing `s = 3 < k` establishes `f_erdos k 3 N ≥ c * N^{3 / k}` for all `k ≥ 4`.
4. **Erdős Problem #323, Critical Case `s = k` (`erdos_323_critical`)**:
   From Hypothesis `K*` (`I k k B ≤ C_δ * B^{k + δ}`), for every `ε > 0` there exists `c > 0`
   such that `f_erdos k k N ≥ c * N^{1 - ε}` for all `N ≥ 2^k * k`.
-/

namespace WaringPaucity

open scoped Classical

/-- Sum of `k`-th powers of a positive box tuple `x : Fin s → Fin B` (entries in `{1, ..., B}`). -/
def powerSum (s k B : ℕ) (x : Fin s → Fin B) : ℕ :=
  ∑ i : Fin s, (boxTuple B x i) ^ k

/-- Distinct integers `n ≤ N` representable as a sum of `s` nonnegative `k`-th powers. -/
noncomputable def distinctPowerSums (s k N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n =>
    ∃ v : Fin s → ℕ, (∑ i : Fin s, (v i) ^ k) = n

/-- The Erdős–Graham counting function `f_{k, s}(N)` of Erdős Problems #323 and #325. -/
noncomputable def f_erdos (k s N : ℕ) : ℕ := (distinctPowerSums s k N).card

/-- Elementary finite Cauchy–Schwarz inequality `(∑_{n ∈ S} a_n)^2 ≤ |S| * ∑_{n ∈ S} a_n^2`. -/
private theorem finset_sq_sum_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    (∑ n ∈ S, a n) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, (a n) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ m ∈ S, ∑ n ∈ S, (a m - a n) ^ 2 :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => sq_nonneg _
  have h1 : ∀ m : ι, (∑ n ∈ S, (a m - a n) ^ 2) =
      ((S.card : ℝ) * (a m) ^ 2 - a m * (2 * ∑ n ∈ S, a n)) + ∑ n ∈ S, (a n) ^ 2 := by
    intro m
    have hexp : ∀ n : ι, (a m - a n) ^ 2 = ((a m) ^ 2 - (2 * a m) * a n) + (a n) ^ 2 :=
      fun _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    ring
  have hid : (∑ m ∈ S, ∑ n ∈ S, (a m - a n) ^ 2) =
      2 * ((S.card : ℝ) * (∑ n ∈ S, (a n) ^ 2) - (∑ n ∈ S, a n) ^ 2) := by
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- **Second-Moment Lower Bound**: whenever `s * B ^ k ≤ N`,
`((B : ℝ)^s)^2 ≤ f_{k, s}(N) * I_{s, k}(B)`. -/
theorem cauchy_schwarz_distinct_sums {s k B N : ℕ} (hBN : s * B ^ k ≤ N) :
    ((B : ℝ) ^ s) ^ 2 ≤ (f_erdos k s N : ℝ) * (I s k B : ℝ) := by
  let S : Finset ℕ := Finset.univ.image (powerSum s k B)
  have hS_sub : S ⊆ distinctPowerSums s k N := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, -, rfl⟩
    rw [distinctPowerSums, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, boxTuple B x, rfl⟩
    have hle : powerSum s k B x ≤ s * B ^ k := by
      unfold powerSum
      calc ∑ i : Fin s, (boxTuple B x i) ^ k
          ≤ ∑ _i : Fin s, B ^ k := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (x i).isLt) k
        _ = s * B ^ k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hS_card : S.card ≤ f_erdos k s N := Finset.card_le_card hS_sub
  let fiber (n : ℕ) : Finset (Fin s → Fin B) :=
    Finset.univ.filter fun x => powerSum s k B x = n
  have hsum1 : B ^ s ≤ ∑ n ∈ S, (fiber n).card := by
    have huniv : (Finset.univ : Finset (Fin s → Fin B)) ⊆ S.biUnion fiber := by
      intro x _
      exact Finset.mem_biUnion.mpr
        ⟨powerSum s k B x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
    calc B ^ s = (Finset.univ : Finset (Fin s → Fin B)).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      _ ≤ (S.biUnion fiber).card := Finset.card_le_card huniv
      _ ≤ ∑ n ∈ S, (fiber n).card := Finset.card_biUnion_le
  have hsum2 : ∑ n ∈ S, (fiber n).card ^ 2 ≤ I s k B := by
    have hdisj : (S : Set ℕ).PairwiseDisjoint (fun n => fiber n ×ˢ fiber n) := by
      intro n₁ _ n₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      rw [Finset.mem_product] at hp₁ hp₂
      have h1 := (Finset.mem_filter.mp hp₁.1).2
      have h2 := (Finset.mem_filter.mp hp₂.1).2
      exact hne (h1.symm.trans h2)
    have hsub_sol : S.biUnion (fun n => fiber n ×ˢ fiber n) ⊆ allSolutions s k B := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨n, -, hp⟩
      rw [Finset.mem_product] at hp
      have h1 := (Finset.mem_filter.mp hp.1).2
      have h2 := (Finset.mem_filter.mp hp.2).2
      rw [allSolutions, Finset.mem_filter]
      exact ⟨Finset.mem_univ p, h1.trans h2.symm⟩
    calc ∑ n ∈ S, (fiber n).card ^ 2
        = ∑ n ∈ S, (fiber n ×ˢ fiber n).card := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.card_product, sq]
      _ = (S.biUnion (fun n => fiber n ×ˢ fiber n)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ I s k B := Finset.card_le_card hsub_sol
  have hsum1_r : (B : ℝ) ^ s ≤ ∑ n ∈ S, ((fiber n).card : ℝ) := by
    have h : ((B ^ s : ℕ) : ℝ) ≤ ((∑ n ∈ S, (fiber n).card : ℕ) : ℝ) := Nat.cast_le.mpr hsum1
    simpa only [Nat.cast_pow, Nat.cast_sum] using h
  have hsum2_r : (∑ n ∈ S, ((fiber n).card : ℝ) ^ 2) ≤ (I s k B : ℝ) := by
    have h : ((∑ n ∈ S, (fiber n).card ^ 2 : ℕ) : ℝ) ≤ (I s k B : ℝ) := Nat.cast_le.mpr hsum2
    simpa only [Nat.cast_sum, Nat.cast_pow] using h
  have hS_card_r : (S.card : ℝ) ≤ (f_erdos k s N : ℝ) := Nat.cast_le.mpr hS_card
  have hsq_le : ((B : ℝ) ^ s) ^ 2 ≤ (∑ n ∈ S, ((fiber n).card : ℝ)) ^ 2 := by
    calc ((B : ℝ) ^ s) ^ 2 = (B : ℝ) ^ s * (B : ℝ) ^ s := sq _
      _ ≤ (∑ n ∈ S, ((fiber n).card : ℝ)) * (∑ n ∈ S, ((fiber n).card : ℝ)) :=
          mul_le_mul hsum1_r hsum1_r (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = (∑ n ∈ S, ((fiber n).card : ℝ)) ^ 2 := (sq _).symm
  calc ((B : ℝ) ^ s) ^ 2
      ≤ (∑ n ∈ S, ((fiber n).card : ℝ)) ^ 2 := hsq_le
    _ ≤ (S.card : ℝ) * ∑ n ∈ S, ((fiber n).card : ℝ) ^ 2 :=
        finset_sq_sum_le S (fun n => ((fiber n).card : ℝ))
    _ ≤ (f_erdos k s N : ℝ) * (I s k B : ℝ) :=
        mul_le_mul hS_card_r hsum2_r
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Optimal box choice `B = ⌊(N / s)^{1/k}⌋₊` for `N ≥ 2^k * s`. -/
private theorem exists_box_for_erdos {s k N : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hN : 2 ^ k * s ≤ N) :
    ∃ B : ℕ, 1 ≤ B ∧ s * B ^ k ≤ N ∧
      ((N : ℝ) / (s : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) / 2 ≤ (B : ℝ) := by
  let b : ℝ := ((N : ℝ) / (s : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
  let B : ℕ := ⌊b⌋₊
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hk_cancel : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp [hk_ne]
  have hk_cancel' : ((1 : ℝ) / (k : ℝ)) * (k : ℝ) = 1 := by field_simp [hk_ne]
  have hN_cast : (2 : ℝ) ^ k * (s : ℝ) ≤ (N : ℝ) := by
    have h : ((2 ^ k * s : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hNs_ge : (2 : ℝ) ^ k ≤ (N : ℝ) / (s : ℝ) := (le_div_iff₀ hs_pos).mpr hN_cast
  have hNs_nonneg : (0 : ℝ) ≤ (N : ℝ) / (s : ℝ) := by positivity
  have hb_ge2 : (2 : ℝ) ≤ b := by
    have h2pow : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) = 2 := by
      rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          hk_cancel, Real.rpow_one]
    calc (2 : ℝ) = ((2 : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := h2pow.symm
      _ ≤ b := Real.rpow_le_rpow (by positivity) hNs_ge (by positivity)
  have hlt : b < (B : ℝ) + 1 := Nat.lt_floor_add_one b
  have hB_pos_r : (0 : ℝ) < (B : ℝ) := by linarith
  have hB_pos : 0 < B := Nat.cast_pos.mp hB_pos_r
  have hB_le : (B : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hsBk : s * B ^ k ≤ N := by
    have hBk_le : (B : ℝ) ^ k ≤ (N : ℝ) / (s : ℝ) := by
      calc (B : ℝ) ^ k = (B : ℝ) ^ (k : ℝ) := (Real.rpow_natCast (B : ℝ) k).symm
        _ ≤ b ^ (k : ℝ) := Real.rpow_le_rpow (by positivity) hB_le (by positivity)
        _ = (N : ℝ) / (s : ℝ) := by
            dsimp only [b]
            rw [← Real.rpow_mul hNs_nonneg, hk_cancel', Real.rpow_one]
    have hmul : (B : ℝ) ^ k * (s : ℝ) ≤ (N : ℝ) := (le_div_iff₀ hs_pos).mp hBk_le
    have hmul' : ((s * B ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hmul'
  exact ⟨B, by omega, hsBk, by linarith⟩

/-- **Erdős Problem #323 (Subcritical Regime `2 ≤ s < k`)**:
From Theorem 1.1 (`waring_paucity_from_oai`), there exists a constant `c > 0` depending only on
`s, k` such that `f_{k, s}(N) ≥ c * N^{s / k}` for all `N ≥ 2^k * s`. -/
theorem erdos_323_subcritical {s k : ℕ} (hs : 2 ≤ s) (hsk : s < k)
    (bridge : ConeSlicingFromOAI s k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ^ k * s ≤ N →
      c * (N : ℝ) ^ ((s : ℝ) / (k : ℝ)) ≤ (f_erdos k s N : ℝ) := by
  obtain ⟨-, ⟨C₂, hC₂_nonneg, hI⟩⟩ :=
    waring_paucity_from_oai hs hsk bridge (show (0 : ℝ) < 1 / 2 by norm_num)
  let M_const : ℝ := (Nat.factorial s : ℝ) + C₂
  have hM_pos : 0 < M_const := by
    have hfac : (0 : ℝ) < (Nat.factorial s : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    dsimp only [M_const]
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_rpow_pos : (0 : ℝ) < (s : ℝ) ^ ((s : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos hs_pos _
  let c : ℝ := ((1 : ℝ) / 2) ^ s * ((s : ℝ) ^ ((s : ℝ) / (k : ℝ)))⁻¹ / M_const
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact div_pos (mul_pos (by positivity) (inv_pos.mpr hs_rpow_pos)) hM_pos
  refine ⟨c, hc_pos, ?_⟩
  intro N hN
  obtain ⟨B, hB1, hsBk, hB_lo⟩ := exists_box_for_erdos (by omega : 1 ≤ s) (by omega : 1 ≤ k) hN
  have hCS := cauchy_schwarz_distinct_sums hsBk
  have hI_B : (I s k B : ℝ) ≤ M_const * (B : ℝ) ^ s := by
    have habs := (abs_le.mp (hI B hB1)).2
    have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hrpow : (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + 1 / 2) ≤ (B : ℝ) ^ s := by
      rw [← Real.rpow_natCast (B : ℝ) s]
      refine Real.rpow_le_rpow_of_exponent_le hB1_r ?_
      have hsub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      linarith
    have hC2_mul : C₂ * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + 1 / 2) ≤ C₂ * (B : ℝ) ^ s :=
      mul_le_mul_of_nonneg_left hrpow hC₂_nonneg
    dsimp only [M_const]
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBs_pos : (0 : ℝ) < (B : ℝ) ^ s := by positivity
  have hBs_ne : (B : ℝ) ^ s ≠ 0 := ne_of_gt hBs_pos
  have hf_ge_Bs : (B : ℝ) ^ s / M_const ≤ (f_erdos k s N : ℝ) := by
    rw [div_le_iff₀ hM_pos]
    have h1 : ((B : ℝ) ^ s) ^ 2 ≤ (f_erdos k s N : ℝ) * (M_const * (B : ℝ) ^ s) :=
      hCS.trans (mul_le_mul_of_nonneg_left hI_B (Nat.cast_nonneg _))
    have h2 : (B : ℝ) ^ s * (B : ℝ) ^ s ≤ ((f_erdos k s N : ℝ) * M_const) * (B : ℝ) ^ s := by
      linarith [sq ((B : ℝ) ^ s)]
    have h3 : (B : ℝ) ^ s ≤ (((f_erdos k s N : ℝ) * M_const) * (B : ℝ) ^ s) / (B : ℝ) ^ s :=
      (le_div_iff₀ hBs_pos).mpr h2
    have h4 : (((f_erdos k s N : ℝ) * M_const) * (B : ℝ) ^ s) / (B : ℝ) ^ s =
        (f_erdos k s N : ℝ) * M_const := by
      field_simp [hBs_ne]
    rwa [h4] at h3
  have hBs_lo : ((1 : ℝ) / 2) ^ s * ((s : ℝ) ^ ((s : ℝ) / (k : ℝ)))⁻¹ *
      (N : ℝ) ^ ((s : ℝ) / (k : ℝ)) ≤ (B : ℝ) ^ s := by
    have hbase : ((1 : ℝ) / 2) * ((N : ℝ) / (s : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤ (B : ℝ) := by
      linarith
    have hsk_div : ((1 : ℝ) / (k : ℝ)) * (s : ℝ) = (s : ℝ) / (k : ℝ) := by ring
    have hpow : (((1 : ℝ) / 2) * ((N : ℝ) / (s : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ s ≤ (B : ℝ) ^ s := by
      calc (((1 : ℝ) / 2) * ((N : ℝ) / (s : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ s
          = (((1 : ℝ) / 2) * ((N : ℝ) / (s : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ (s : ℝ) :=
            (Real.rpow_natCast _ s).symm
        _ ≤ (B : ℝ) ^ (s : ℝ) := Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg s)
        _ = (B : ℝ) ^ s := Real.rpow_natCast (B : ℝ) s
    rw [mul_pow, ← Real.rpow_natCast (((N : ℝ) / (s : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) s,
        ← Real.rpow_mul (by positivity), hsk_div,
        Real.div_rpow (Nat.cast_nonneg N) (le_of_lt hs_pos)] at hpow
    have hdiv_inv : (N : ℝ) ^ ((s : ℝ) / (k : ℝ)) / (s : ℝ) ^ ((s : ℝ) / (k : ℝ)) =
        ((s : ℝ) ^ ((s : ℝ) / (k : ℝ)))⁻¹ * (N : ℝ) ^ ((s : ℝ) / (k : ℝ)) := by
      rw [div_eq_mul_inv, mul_comm]
    rw [hdiv_inv, ← mul_assoc] at hpow
    exact hpow
  calc c * (N : ℝ) ^ ((s : ℝ) / (k : ℝ))
      = (((1 : ℝ) / 2) ^ s * ((s : ℝ) ^ ((s : ℝ) / (k : ℝ)))⁻¹ *
          (N : ℝ) ^ ((s : ℝ) / (k : ℝ))) / M_const := by
        dsimp only [c]; ring
    _ ≤ (B : ℝ) ^ s / M_const := div_le_div_of_nonneg_right hBs_lo (le_of_lt hM_pos)
    _ ≤ (f_erdos k s N : ℝ) := hf_ge_Bs

/-- **Erdős Problem #325 for all `k ≥ 4`**:
For every integer `k ≥ 4`, there exists `c > 0` such that the number `f_{k, 3}(N)` of integers
`≤ N` representable as a sum of three nonnegative `k`-th powers satisfies
`f_{k, 3}(N) ≥ c * N^{3 / k}` for all `N ≥ 3 * 2^k`. -/
theorem erdos_325_ge_four {k : ℕ} (hk : 4 ≤ k) (bridge : ConeSlicingFromOAI 3 k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 3 * 2 ^ k ≤ N →
      c * (N : ℝ) ^ ((3 : ℝ) / (k : ℝ)) ≤ (f_erdos k 3 N : ℝ) := by
  obtain ⟨c, hc_pos, h323⟩ := erdos_323_subcritical (by norm_num : 2 ≤ 3) (by omega : 3 < k) bridge
  refine ⟨c, hc_pos, fun N hN => ?_⟩
  have hN' : 2 ^ k * 3 ≤ N := by rw [mul_comm]; exact hN
  simpa only [Nat.cast_ofNat] using h323 N hN'

/-- **Erdős Problem #323 (Critical Regime `s = k`)**:
Given Hypothesis `K*` (`I_{k,k}(B) ≪_{k,δ} B^{k + δ}`), for every `ε > 0` there exists `c > 0`
such that `f_{k, k}(N) ≥ c * N^{1 - ε}` for all `N ≥ 2^k * k`. -/
theorem erdos_323_critical {k : ℕ} (hk : 1 ≤ k)
    (hypKStar : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 1 ≤ B →
      (I k k B : ℝ) ≤ C * (B : ℝ) ^ ((k : ℝ) + δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ^ k * k ≤ N →
      c * (N : ℝ) ^ ((1 : ℝ) - ε) ≤ (f_erdos k k N : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  obtain ⟨C, hC_pos, hI⟩ := hypKStar ((k : ℝ) * ε) (mul_pos hk_pos hε)
  have hC_ne : C ≠ 0 := ne_of_gt hC_pos
  have hk_rpow_pos : (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) - ε) := Real.rpow_pos_of_pos hk_pos _
  have hk_rpow_ne : (k : ℝ) ^ ((1 : ℝ) - ε) ≠ 0 := ne_of_gt hk_rpow_pos
  let c : ℝ := ((1 : ℝ) / 2) ^ k / (C * (k : ℝ) ^ ((1 : ℝ) - ε))
  have hc_pos : 0 < c := div_pos (by positivity) (mul_pos hC_pos hk_rpow_pos)
  refine ⟨c, hc_pos, ?_⟩
  intro N hN
  have hN_cast : (2 : ℝ) ^ k * (k : ℝ) ≤ (N : ℝ) := by
    have h : ((2 ^ k * k : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k * (k : ℝ) := mul_pos (by positivity) hk_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le h2k_pos hN_cast
  have hNk_pos : (0 : ℝ) < (N : ℝ) / (k : ℝ) := div_pos hN_pos hk_pos
  obtain ⟨B, hB1, hkBk, hB_lo⟩ := exists_box_for_erdos hk hk hN
  have hCS := cauchy_schwarz_distinct_sums hkBk
  have hB_le : (B : ℝ) ≤ ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
    have h1 : (B : ℝ) ^ k * (k : ℝ) ≤ (N : ℝ) := by
      have h : ((k * B ^ k : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkBk
      push_cast at h
      linarith
    have h2 : (B : ℝ) ^ (k : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
      rw [Real.rpow_natCast]
      exact (le_div_iff₀ hk_pos).mpr h1
    have hk_cancel : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp [hk_ne]
    calc (B : ℝ) = ((B : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg B), hk_cancel, Real.rpow_one]
      _ ≤ ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBk_pos : (0 : ℝ) < (B : ℝ) ^ k := by positivity
  have hBk_ne : (B : ℝ) ^ k ≠ 0 := ne_of_gt hBk_pos
  have hBeps_pos : (0 : ℝ) < (B : ℝ) ^ ((k : ℝ) * ε) := Real.rpow_pos_of_pos hB_pos _
  have hI_split : (I k k B : ℝ) ≤ C * (B : ℝ) ^ k * (B : ℝ) ^ ((k : ℝ) * ε) := by
    calc (I k k B : ℝ) ≤ C * (B : ℝ) ^ ((k : ℝ) + (k : ℝ) * ε) := hI B hB1
      _ = C * ((B : ℝ) ^ (k : ℝ) * (B : ℝ) ^ ((k : ℝ) * ε)) := by
          rw [Real.rpow_add hB_pos]
      _ = C * (B : ℝ) ^ k * (B : ℝ) ^ ((k : ℝ) * ε) := by
          rw [Real.rpow_natCast]; ring
  have hf_ge : (B : ℝ) ^ k / (C * (B : ℝ) ^ ((k : ℝ) * ε)) ≤ (f_erdos k k N : ℝ) := by
    rw [div_le_iff₀ (mul_pos hC_pos hBeps_pos)]
    have h1 : ((B : ℝ) ^ k) ^ 2 ≤
        (f_erdos k k N : ℝ) * (C * (B : ℝ) ^ k * (B : ℝ) ^ ((k : ℝ) * ε)) :=
      hCS.trans (mul_le_mul_of_nonneg_left hI_split (Nat.cast_nonneg _))
    have h2 : (B : ℝ) ^ k * (B : ℝ) ^ k ≤
        ((f_erdos k k N : ℝ) * (C * (B : ℝ) ^ ((k : ℝ) * ε))) * (B : ℝ) ^ k := by
      linarith [sq ((B : ℝ) ^ k)]
    have h3 : (B : ℝ) ^ k ≤
        (((f_erdos k k N : ℝ) * (C * (B : ℝ) ^ ((k : ℝ) * ε))) * (B : ℝ) ^ k) / (B : ℝ) ^ k :=
      (le_div_iff₀ hBk_pos).mpr h2
    have h4 : (((f_erdos k k N : ℝ) * (C * (B : ℝ) ^ ((k : ℝ) * ε))) * (B : ℝ) ^ k) /
        (B : ℝ) ^ k = (f_erdos k k N : ℝ) * (C * (B : ℝ) ^ ((k : ℝ) * ε)) := by
      field_simp [hBk_ne]
    rwa [h4] at h3
  have hBk_lo : ((1 : ℝ) / 2) ^ k * ((N : ℝ) / (k : ℝ)) ≤ (B : ℝ) ^ k := by
    have hbase : ((1 : ℝ) / 2) * ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) ≤ (B : ℝ) := by
      linarith
    have hk_cancel' : ((1 : ℝ) / (k : ℝ)) * (k : ℝ) = 1 := by field_simp [hk_ne]
    have hpow : (((1 : ℝ) / 2) * ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ k ≤ (B : ℝ) ^ k := by
      calc (((1 : ℝ) / 2) * ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ k
          = (((1 : ℝ) / 2) * ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ (k : ℝ) :=
            (Real.rpow_natCast _ k).symm
        _ ≤ (B : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg k)
        _ = (B : ℝ) ^ k := Real.rpow_natCast (B : ℝ) k
    rw [mul_pow, ← Real.rpow_natCast (((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) k,
        ← Real.rpow_mul (le_of_lt hNk_pos), hk_cancel', Real.rpow_one] at hpow
    exact hpow
  have hBeps_hi : (B : ℝ) ^ ((k : ℝ) * ε) ≤ ((N : ℝ) / (k : ℝ)) ^ ε := by
    have hexp : ((1 : ℝ) / (k : ℝ)) * ((k : ℝ) * ε) = ε := by field_simp [hk_ne]
    calc (B : ℝ) ^ ((k : ℝ) * ε)
        ≤ (((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) ^ ((k : ℝ) * ε) :=
          Real.rpow_le_rpow (le_of_lt hB_pos) hB_le (le_of_lt (mul_pos hk_pos hε))
      _ = ((N : ℝ) / (k : ℝ)) ^ ε := by
          rw [← Real.rpow_mul (le_of_lt hNk_pos), hexp]
  have hNk_split : (N : ℝ) / (k : ℝ) =
      ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) - ε) * ((N : ℝ) / (k : ℝ)) ^ ε := by
    have h1 : ((1 : ℝ) - ε) + ε = (1 : ℝ) := by ring
    calc (N : ℝ) / (k : ℝ) = ((N : ℝ) / (k : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = ((N : ℝ) / (k : ℝ)) ^ (((1 : ℝ) - ε) + ε) := by rw [h1]
      _ = ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) - ε) * ((N : ℝ) / (k : ℝ)) ^ ε :=
          Real.rpow_add hNk_pos ((1 : ℝ) - ε) ε
  have hc_le_div : c * (N : ℝ) ^ ((1 : ℝ) - ε) ≤
      (B : ℝ) ^ k / (C * (B : ℝ) ^ ((k : ℝ) * ε)) := by
    rw [le_div_iff₀ (mul_pos hC_pos hBeps_pos)]
    have hN_rpow_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) - ε) := Real.rpow_pos_of_pos hN_pos _
    have hcoeff_nonneg : 0 ≤ c * (N : ℝ) ^ ((1 : ℝ) - ε) * C :=
      le_of_lt (mul_pos (mul_pos hc_pos hN_rpow_pos) hC_pos)
    have hdiv : ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) - ε) =
        (N : ℝ) ^ ((1 : ℝ) - ε) / (k : ℝ) ^ ((1 : ℝ) - ε) :=
      Real.div_rpow (le_of_lt hN_pos) (le_of_lt hk_pos) ((1 : ℝ) - ε)
    have hfirst : c * (N : ℝ) ^ ((1 : ℝ) - ε) * C =
        ((1 : ℝ) / 2) ^ k * ((N : ℝ) / (k : ℝ)) ^ ((1 : ℝ) - ε) := by
      rw [hdiv]
      dsimp only [c]
      field_simp [hC_ne, hk_rpow_ne]
    calc c * (N : ℝ) ^ ((1 : ℝ) - ε) * (C * (B : ℝ) ^ ((k : ℝ) * ε))
        = (c * (N : ℝ) ^ ((1 : ℝ) - ε) * C) * (B : ℝ) ^ ((k : ℝ) * ε) := by ring
      _ ≤ (c * (N : ℝ) ^ ((1 : ℝ) - ε) * C) * ((N : ℝ) / (k : ℝ)) ^ ε :=
          mul_le_mul_of_nonneg_left hBeps_hi hcoeff_nonneg
      _ = ((1 : ℝ) / 2) ^ k * ((N : ℝ) / (k : ℝ)) := by
          rw [hfirst, mul_assoc, ← hNk_split]
      _ ≤ (B : ℝ) ^ k := hBk_lo
  exact hc_le_div.trans hf_ge

/-- **Erdős Problem #325 (Weaker Variant Across All `k ≥ 3`, cf. `Erdos325.erdos_325.variants.weaker`)**:
Combining `erdos_325_ge_four` (which proves the strong `N^{3/k}` bound for all `k ≥ 4`) with
`erdos_323_critical` at `k = 3` (from Hypothesis `K*` for cubes), for every integer `k ≥ 3`
and every `ε > 0` there exists `c > 0` such that `f_{k, 3}(N) ≥ c * N^{3 / k - ε}`
for all `N ≥ 3 * 2^k`. -/
theorem erdos_325_weaker {k : ℕ} (hk : 3 ≤ k)
    (bridge : 4 ≤ k → ConeSlicingFromOAI 3 k)
    (hypKStar3 : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 1 ≤ B →
      (I 3 3 B : ℝ) ≤ C * (B : ℝ) ^ ((3 : ℝ) + δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 3 * 2 ^ k ≤ N →
      c * (N : ℝ) ^ (((3 : ℝ) / (k : ℝ)) - ε) ≤ (f_erdos k 3 N : ℝ) := by
  by_cases hk3 : k = 3
  · subst hk3
    obtain ⟨c, hc_pos, hcrit⟩ := erdos_323_critical (by norm_num : 1 ≤ 3) hypKStar3 hε
    refine ⟨c, hc_pos, fun N hN => ?_⟩
    have hexp : (3 : ℝ) / ((3 : ℕ) : ℝ) - ε = (1 : ℝ) - ε := by norm_num
    rw [hexp]
    exact hcrit N (by omega)
  · have hk4 : 4 ≤ k := by omega
    obtain ⟨c, hc_pos, hstrong⟩ := erdos_325_ge_four hk4 (bridge hk4)
    refine ⟨c, hc_pos, fun N hN => ?_⟩
    have h2k_pos_r : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by push_cast; positivity
    have h2k_pos : 0 < 2 ^ k := Nat.cast_pos.mp h2k_pos_r
    have h1N : 1 ≤ N := by omega
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1N
    have hrpow : (N : ℝ) ^ (((3 : ℝ) / (k : ℝ)) - ε) ≤ (N : ℝ) ^ ((3 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact (mul_le_mul_of_nonneg_left hrpow (le_of_lt hc_pos)).trans (hstrong N hN)

end WaringPaucity
