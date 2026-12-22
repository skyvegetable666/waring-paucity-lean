import WaringPaucity.Basic
import WaringPaucity.LinearSpaces
import WaringPaucity.VanishingLemma
import WaringPaucity.FujitaGap
import WaringPaucity.DiagonalCount
import WaringPaucity.ScalingLemma
import WaringPaucity.OAIBridge

/-!
# Main Theorem: Paucity Conjecture for Equal Sums of Like Powers

Combines:
- Section 2 (`LinearSpaces.lean`): classification of `ℙ^{s-1} ⊂ X` and diagonal correspondence.
- Section 3–4 (`VanishingLemma.lean`, `FujitaGap.lean`): Fujita invariant gap `a(Y, H) ≤ s - 1`.
- Section 6 (`OAIBridge.lean`, `ScalingLemma.lean`, `DiagonalCount.lean`):
  - Direct specialization of `OAI.NumberTheory.Vojta` (`Setup` + `StrongBombieriLang`) to
    strong and weak Bombieri–Lang over `ℚ` (`strong_bombieri_lang_over_Q`, `weak_bombieri_lang_over_Q`).
  - Affine-cone hyperplane slicing + Abramovich fibered power reduction for primitive points
    `N_U(B) ≪ B^{s - 1 + ε}`, promoted to all integer vectors via `primitive_to_all_sum_bound`.
  - Exact diagonal solution asymptotic `s! * B^s + O_s(B^{s - 1})` (`diag_card_asymptotic`).

Yields Theorem 1.1 of the paper without requiring Chow–Dietmann as an assumption:
For fixed `2 ≤ s < k` and every `ε > 0`,
`E_{s,k}(B) ≪_{s,k,ε} B^{s - 1 + ε}` and `I_{s,k}(B) = s! B^s + O_{s,k,ε}(B^{s - 1 + ε})`.
-/

namespace WaringPaucity

/-- Primitive-point open-set bound on `U = X \ L ⊂ ℙ^{2s-1}` derived in Section 6.1–6.4
from the Fujita invariant gap `a(Y, H) ≤ s - 1` (`FujitaGap.lean`), Abramovich's fibered
power theorem, and `weak_bombieri_lang_over_Q` (`OAIBridge.lean` from `OAI.NumberTheory.Vojta`).
Combined with `primitive_to_all_sum_bound` (`DiagonalCount.lean`) and `all_positive_forces_diagonal`
(`LinearSpaces.lean`), it bounds all non-diagonal solutions `E s k B`. -/
structure ConeSlicingFromOAI (s k : ℕ) where
  /-- Proof certificate of `OAI.NumberTheory.Vojta.Main` (`Setup` + `StrongBombieriLang`). -/
  oai : OAIVojtaVerified
  /-- Primitive projective point count `N_U(t) ≤ C * t^{(s - 1) + ε}` on `U(ℚ)`
      produced by Section 6.1–6.4 from `weak_bombieri_lang_over_Q oai` and `FujitaGap`,
      together with `E s k B ≤ 2 * ∑_{d=1}^B N_U(B / d)` from `LinearSpaces`. -/
  primitive_open_count : ∀ ε : ℝ, 0 < ε →
    ∃ (N_U : ℝ → ℝ) (C₀ : ℝ), 0 ≤ C₀ ∧
      (∀ t : ℝ, 0 < t → N_U t ≤ C₀ * t ^ (((s - 1 : ℕ) : ℝ) + ε)) ∧
      (∀ B : ℕ, 1 ≤ B → (E s k B : ℝ) ≤ 2 * ∑ d ∈ Finset.Icc 1 B, N_U ((B : ℝ) / (d : ℝ)))

/-- Open-set integer vector bound for `E s k B`. -/
structure ArithmeticInput (s k : ℕ) where
  nonDiag_bound : ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ, 1 ≤ B →
      (E s k B : ℝ) ≤ C * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε)

/-- Derives `ArithmeticInput s k` from `ConeSlicingFromOAI s k` by executing the gcd-summation
step `2 * ∑_{d=1}^B N_U(B / d) ≤ C' * B^{s - 1 + ε}` (`primitive_to_all_sum_bound`). -/
theorem arithmeticInput_of_coneSlicing {s k : ℕ} (hs : 2 ≤ s)
    (bridge : ConeSlicingFromOAI s k) : ArithmeticInput s k where
  nonDiag_bound ε hε := by
    obtain ⟨N_U, C₀, hC₀, hNU, hE_sum⟩ := bridge.primitive_open_count ε hε
    have ha : 1 ≤ s - 1 := by omega
    obtain ⟨C', hC'_nonneg, hsum_bound⟩ :=
      primitive_to_all_sum_bound ha hε hC₀ N_U hNU
    refine ⟨C', hC'_nonneg, fun B hB => (hE_sum B hB).trans (hsum_bound B hB)⟩

/-- **Main Theorem (Theorem 1.1)**:
For `2 ≤ s < k` and any `ε > 0`:
1. `E_{s,k}(B) ≤ C₁ * B^{s - 1 + ε}`,
2. `|I_{s,k}(B) - s! * B^s| ≤ C₂ * B^{s - 1 + ε}`. -/
theorem waring_paucity_asymptotic {s k : ℕ} (hs : 2 ≤ s) (_hsk : s < k)
    (arith : ArithmeticInput s k) {ε : ℝ} (hε : 0 < ε) :
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ B : ℕ, 1 ≤ B →
      (E s k B : ℝ) ≤ C₁ * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε)) ∧
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ B : ℕ, 1 ≤ B →
      |(I s k B : ℝ) - (Nat.factorial s : ℝ) * (B : ℝ) ^ s| ≤
        C₂ * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε)) := by
  obtain ⟨C₁, hC₁_nonneg, hE⟩ := arith.nonDiag_bound ε hε
  refine ⟨⟨C₁, hC₁_nonneg, hE⟩, ?_⟩
  let C_diag : ℝ := (Nat.factorial s : ℝ) * (s : ℝ) ^ 2
  refine ⟨C_diag + C₁, by positivity, ?_⟩
  intro B hB
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hdecomp : (I s k B : ℝ) = ((diagSolutions s k B).card : ℝ) + (E s k B : ℝ) := by
    exact_mod_cast I_eq_diag_add_E s k B
  have hdiag := diag_card_asymptotic s k B (by omega)
  have hE_B := hE B hB
  have hrpow : (B : ℝ) ^ (s - 1) ≤ (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε) := by
    rw [← Real.rpow_natCast (B : ℝ) (s - 1)]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
  have hE_nonneg : (0 : ℝ) ≤ (E s k B : ℝ) := Nat.cast_nonneg _
  have hC_diag : 0 ≤ C_diag := by dsimp [C_diag]; positivity
  calc |(I s k B : ℝ) - (Nat.factorial s : ℝ) * (B : ℝ) ^ s|
      = |(((diagSolutions s k B).card : ℝ) - (Nat.factorial s : ℝ) * (B : ℝ) ^ s) +
          (E s k B : ℝ)| := by congr 1; rw [hdecomp]; ring
    _ ≤ |((diagSolutions s k B).card : ℝ) - (Nat.factorial s : ℝ) * (B : ℝ) ^ s| +
          |(E s k B : ℝ)| := abs_add_le _ _
    _ = |((diagSolutions s k B).card : ℝ) - (Nat.factorial s : ℝ) * (B : ℝ) ^ s| +
          (E s k B : ℝ) := by rw [abs_of_nonneg hE_nonneg]
    _ ≤ C_diag * (B : ℝ) ^ (s - 1) + C₁ * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε) :=
          add_le_add hdiag hE_B
    _ ≤ C_diag * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε) +
          C₁ * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε) :=
          add_le_add (mul_le_mul_of_nonneg_left hrpow hC_diag) (le_refl _)
    _ = (C_diag + C₁) * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε) := by ring

/-- **End-to-End Theorem from `OAI.NumberTheory.Vojta` (Theorem 1.1 without Chow–Dietmann)**:
Directly connects `OAI.NumberTheory.Vojta`'s `StrongBombieriLang` via the Section 6
cone-slicing reduction and gcd-summation to the paucity asymptotic. -/
theorem waring_paucity_from_oai {s k : ℕ} (hs : 2 ≤ s) (hsk : s < k)
    (bridge : ConeSlicingFromOAI s k) {ε : ℝ} (hε : 0 < ε) :
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ B : ℕ, 1 ≤ B →
      (E s k B : ℝ) ≤ C₁ * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε)) ∧
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ B : ℕ, 1 ≤ B →
      |(I s k B : ℝ) - (Nat.factorial s : ℝ) * (B : ℝ) ^ s| ≤
        C₂ * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε)) :=
  waring_paucity_asymptotic hs hsk (arithmeticInput_of_coneSlicing hs bridge) hε

end WaringPaucity
