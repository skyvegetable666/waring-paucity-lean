import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
import WaringPaucity.Basic

/-!
# Sections 1 & 6 (+ Appendix A.4): Diagonal Count & Primitive-to-All Summation

Formalizes in pure Mathlib (no custom axioms, fully proved):
1. Exact diagonal solution bounds:
   `s! * B^{\underline{s}} ≤ (diagSolutions s k B).card ≤ s! * B^s`
   and `|(diagSolutions s k B).card - s! * B^s| ≤ C_s * B^{s - 1}`.
2. Primitive-to-all integer vector summation bound (Appendix A.4):
   if `N(t) ≤ C * t^{a + ε}` for `a ≥ 1`, `ε > 0`, then
   `2 * ∑_{d=1}^B N(B / d) ≤ C' * B^{a + ε}` via convergence of `∑ d^{-(a + ε)}`.
-/

namespace WaringPaucity

/-! ### 1. Counting injective tuples and diagonal solutions -/

/-- The set of injective `s`-tuples in `Fin B`. -/
def injTuples (s B : ℕ) : Finset (Fin s → Fin B) :=
  Finset.univ.filter Function.Injective

/-- Every injective tuple `x` has `s!` distinct diagonal partners `x ∘ σ`. -/
theorem diag_card_ge_factorial_mul_inj (s k B : ℕ) :
    Nat.factorial s * (injTuples s B).card ≤ (diagSolutions s k B).card := by
  let f : Equiv.Perm (Fin s) × (Fin s → Fin B) → (Fin s → Fin B) × (Fin s → Fin B) :=
    fun p => (p.2, p.2 ∘ p.1)
  have hmem : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))) ×ˢ injTuples s B,
      f p ∈ diagSolutions s k B := by
    intro p hp
    rw [Finset.mem_product] at hp
    rw [diagSolutions, Finset.mem_filter, allSolutions, Finset.mem_filter]
    have hdiag : IsDiagonal s (boxTuple B p.2) (boxTuple B (p.2 ∘ p.1)) :=
      ⟨p.1, fun _ => rfl⟩
    exact ⟨⟨Finset.mem_univ _, isSolution_of_isDiagonal hdiag⟩, hdiag⟩
  have hinj : Set.InjOn f ↑((Finset.univ : Finset (Equiv.Perm (Fin s))) ×ˢ injTuples s B) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, injTuples,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 : p₁.2 = p₂.2 := congr_arg Prod.fst heq
    have h2 : p₁.2 ∘ p₁.1 = p₂.2 ∘ p₂.1 := congr_arg Prod.snd heq
    rw [h1] at h2
    have hperm : p₁.1 = p₂.1 := by
      apply Equiv.ext
      intro i
      exact hp₂ (congr_fun h2 i)
    exact Prod.ext hperm h1
  calc Nat.factorial s * (injTuples s B).card
      = ((Finset.univ : Finset (Equiv.Perm (Fin s))) ×ˢ injTuples s B).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    _ = (((Finset.univ : Finset (Equiv.Perm (Fin s))) ×ˢ injTuples s B).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (diagSolutions s k B).card := by
        refine Finset.card_le_card ?_
        intro q hq
        rw [Finset.mem_image] at hq
        rcases hq with ⟨p, hp, rfl⟩
        exact hmem p hp

/-- Upper bound: every `x : Fin s → Fin B` has at most `s!` diagonal partners `y = x ∘ σ`,
so `(diagSolutions s k B).card ≤ s! * B^s`. -/
theorem diag_card_le_factorial_mul_pow (s k B : ℕ) :
    (diagSolutions s k B).card ≤ Nat.factorial s * B ^ s := by
  let f : Equiv.Perm (Fin s) × (Fin s → Fin B) → (Fin s → Fin B) × (Fin s → Fin B) :=
    fun p => (p.2, p.2 ∘ p.1)
  have hsub : diagSolutions s k B ⊆
      ((Finset.univ : Finset (Equiv.Perm (Fin s))) ×ˢ (Finset.univ : Finset (Fin s → Fin B))).image f := by
    intro q hq
    rw [diagSolutions, Finset.mem_filter] at hq
    rcases hq.2 with ⟨σ, hσ⟩
    rw [Finset.mem_image]
    refine ⟨(σ, q.1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    dsimp only [f]
    refine Prod.ext rfl ?_
    funext i
    have hi := hσ i
    unfold boxTuple at hi
    exact Fin.ext (Nat.succ.inj hi.symm)
  calc (diagSolutions s k B).card
      ≤ (((Finset.univ : Finset (Equiv.Perm (Fin s))) ×ˢ
          (Finset.univ : Finset (Fin s → Fin B))).image f).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Equiv.Perm (Fin s))) ×ˢ
          (Finset.univ : Finset (Fin s → Fin B))).card := Finset.card_image_le
    _ = Nat.factorial s * B ^ s := by
        rw [Finset.card_product, Finset.card_univ, Finset.card_univ,
            Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The number of non-injective tuples `Fin s → Fin B` is at most `s^2 * B^(s - 1)`. -/
theorem non_inj_tuples_card_le (s B : ℕ) (_hs : 1 ≤ s) :
    ((Finset.univ : Finset (Fin s → Fin B)) \ injTuples s B).card ≤ s ^ 2 * B ^ (s - 1) := by
  -- Every non-injective tuple lies in the union over `i ≠ j` of `{x | x i = x j}`.
  let pairSet : Fin s × Fin s → Finset (Fin s → Fin B) := fun p =>
    if p.1 = p.2 then ∅ else Finset.univ.filter fun x => x p.1 = x p.2
  have hsub : (Finset.univ : Finset (Fin s → Fin B)) \ injTuples s B ⊆
      Finset.univ.biUnion pairSet := by
    intro x hx
    rw [Finset.mem_sdiff, injTuples, Finset.mem_filter] at hx
    have hnot : ¬ Function.Injective x := fun h => hx.2 ⟨Finset.mem_univ _, h⟩
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    rw [Finset.mem_biUnion]
    exact ⟨(i, j), Finset.mem_univ _, by simp [pairSet, hne, hij]⟩
  have hpair : ∀ p : Fin s × Fin s, (pairSet p).card ≤ B ^ (s - 1) := by
    intro ⟨i, j⟩
    dsimp only [pairSet]
    split_ifs with h
    · simp
    · -- Fixing `x i = x j` determines `x` from its restriction to `{a : Fin s // a ≠ i}`.
      let res : (Fin s → Fin B) → ({a : Fin s // a ≠ i} → Fin B) := fun x a => x a.1
      have hinj : Set.InjOn res ↑(Finset.univ.filter fun x : Fin s → Fin B => x i = x j) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        funext a
        by_cases hai : a = i
        · subst hai
          rw [hx, hy]
          exact congr_fun hxy ⟨j, Ne.symm h⟩
        · exact congr_fun hxy ⟨a, hai⟩
      calc (Finset.univ.filter fun x : Fin s → Fin B => x i = x j).card
          = ((Finset.univ.filter fun x : Fin s → Fin B => x i = x j).image res).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset ({a : Fin s // a ≠ i} → Fin B)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = B ^ (s - 1) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
            have : (Finset.univ.filter (fun a : Fin s => a ≠ i)) = Finset.univ.erase i := by
              ext a; simp [and_comm]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  calc ((Finset.univ : Finset (Fin s → Fin B)) \ injTuples s B).card
      ≤ (Finset.univ.biUnion pairSet).card := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin s × Fin s, (pairSet p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin s × Fin s, B ^ (s - 1) := Finset.sum_le_sum fun p _ => hpair p
    _ = s ^ 2 * B ^ (s - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, sq]

/-- **Section 6 Diagonal Asymptotic**:
`|(diagSolutions s k B).card - s! * B^s| ≤ s! * s^2 * B^(s - 1)` for `s ≥ 1`. -/
theorem diag_card_asymptotic (s k B : ℕ) (hs : 1 ≤ s) :
    |((diagSolutions s k B).card : ℝ) - (Nat.factorial s : ℝ) * (B : ℝ) ^ s| ≤
      (Nat.factorial s : ℝ) * (s : ℝ) ^ 2 * (B : ℝ) ^ (s - 1) := by
  have hupper : (diagSolutions s k B).card ≤ Nat.factorial s * B ^ s :=
    diag_card_le_factorial_mul_pow s k B
  have hlower_nat : Nat.factorial s * (injTuples s B).card ≤ (diagSolutions s k B).card :=
    diag_card_ge_factorial_mul_inj s k B
  have hsplit : (injTuples s B).card +
      ((Finset.univ : Finset (Fin s → Fin B)) \ injTuples s B).card = B ^ s := by
    have hsub : injTuples s B ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Nat.add_sub_of_le (Finset.card_le_card hsub)]
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hnoninj := non_inj_tuples_card_le s B hs
  have hupper_r : ((diagSolutions s k B).card : ℝ) ≤ (Nat.factorial s : ℝ) * (B : ℝ) ^ s := by
    exact_mod_cast hupper
  have hlower_r : (Nat.factorial s : ℝ) * (B : ℝ) ^ s -
      (Nat.factorial s : ℝ) * (s : ℝ) ^ 2 * (B : ℝ) ^ (s - 1) ≤
      ((diagSolutions s k B).card : ℝ) := by
    have h1 : B ^ s ≤ (injTuples s B).card + s ^ 2 * B ^ (s - 1) := by omega
    have h2 : Nat.factorial s * B ^ s ≤
        (diagSolutions s k B).card + Nat.factorial s * (s ^ 2 * B ^ (s - 1)) := by
      calc Nat.factorial s * B ^ s
          ≤ Nat.factorial s * ((injTuples s B).card + s ^ 2 * B ^ (s - 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = Nat.factorial s * (injTuples s B).card + Nat.factorial s * (s ^ 2 * B ^ (s - 1)) :=
            Nat.mul_add _ _ _
        _ ≤ (diagSolutions s k B).card + Nat.factorial s * (s ^ 2 * B ^ (s - 1)) :=
            Nat.add_le_add_right hlower_nat _
    have h2r : ((Nat.factorial s * B ^ s : ℕ) : ℝ) ≤
        ((diagSolutions s k B).card : ℝ) + ((Nat.factorial s * (s ^ 2 * B ^ (s - 1)) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h2r
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ### 2. Primitive-to-all integer vectors summation (Appendix A.4) -/

/-- **Appendix A.4 Summation Step**:
If `a ≥ 1`, `ε > 0`, and `N(t) ≤ C * t^(a + ε)` for `t > 0`, then
`2 * ∑_{d=1}^B N(B / d) ≤ (2 * C * ∑'_{d : ℕ} (d : ℝ)^(-(a + ε))) * B^(a + ε)`. -/
theorem primitive_to_all_sum_bound {a : ℕ} (ha : 1 ≤ a) {ε C : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (N : ℝ → ℝ)
    (hN : ∀ t : ℝ, 0 < t → N t ≤ C * t ^ ((a : ℝ) + ε)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ B : ℕ, 1 ≤ B →
      2 * ∑ d ∈ Finset.Icc 1 B, N ((B : ℝ) / (d : ℝ)) ≤ C' * (B : ℝ) ^ ((a : ℝ) + ε) := by
  have hexp : 1 < (a : ℝ) + ε := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have hsum : Summable (fun d : ℕ => ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hexp
  refine ⟨2 * C * ∑' d : ℕ, ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹, ?_, ?_⟩
  · have htsum : 0 ≤ ∑' d : ℕ, ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹ :=
      tsum_nonneg fun d => by positivity
    positivity
  · intro B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ d ∈ Finset.Icc 1 B,
        N ((B : ℝ) / (d : ℝ)) ≤ C * (B : ℝ) ^ ((a : ℝ) + ε) * ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹ := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      calc N ((B : ℝ) / (d : ℝ))
          ≤ C * ((B : ℝ) / (d : ℝ)) ^ ((a : ℝ) + ε) :=
            hN ((B : ℝ) / (d : ℝ)) (div_pos hB_pos hd_pos)
        _ = C * (B : ℝ) ^ ((a : ℝ) + ε) * ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹ := by
            rw [Real.div_rpow (le_of_lt hB_pos) (le_of_lt hd_pos), div_eq_mul_inv, mul_assoc]
    have hfin : ∑ d ∈ Finset.Icc 1 B, N ((B : ℝ) / (d : ℝ)) ≤
        C * (B : ℝ) ^ ((a : ℝ) + ε) * ∑ d ∈ Finset.Icc 1 B, ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hle_tsum : ∑ d ∈ Finset.Icc 1 B, ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹ ≤
        ∑' d : ℕ, ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹ :=
      hsum.sum_le_tsum (Finset.Icc 1 B) (fun d _ => by positivity)
    have hmul : C * (B : ℝ) ^ ((a : ℝ) + ε) *
        ∑ d ∈ Finset.Icc 1 B, ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹ ≤
        C * (B : ℝ) ^ ((a : ℝ) + ε) * ∑' d : ℕ, ((d : ℝ) ^ ((a : ℝ) + ε))⁻¹ :=
      mul_le_mul_of_nonneg_left hle_tsum (by positivity)
    linarith

end WaringPaucity
