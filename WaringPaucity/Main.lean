import WaringPaucity.Basic
import WaringPaucity.LinearSpaces
import WaringPaucity.VanishingLemma
import WaringPaucity.FujitaGap
import WaringPaucity.DiagonalCount
import WaringPaucity.ScalingLemma

/-!
# Main Theorem: Paucity Conjecture for Equal Sums of Like Powers

Combines:
- Section 2 (`LinearSpaces.lean`): classification of `ℙ^{s-1} ⊂ X` and diagonal correspondence.
- Section 3–4 (`VanishingLemma.lean`, `FujitaGap.lean`): Fujita invariant gap `a(Y, H) ≤ s - 1`.
- Section 6 (`DiagonalCount.lean`): diagonal solution asymptotic `s! * B^s + O_s(B^{s - 1})`.
- Arithmetic input (`ChowDietmannTheorem16`, instantiated via Chow–Dietmann [2] v3 Theorem 1.6
  and weak Bombieri–Lang, which follows from `OAI.NumberTheory.Vojta.Main.strong_bombieri_lang`
  in `github.com/openai/math`).

Yields Theorem (1) of `Waring-paucity-audit.md`:
For fixed `2 ≤ s < k` and every `ε > 0`,
`E_{s,k}(B) ≪_{s,k,ε} B^{s - 1 + ε}` and `I_{s,k}(B) = s! B^s + O_{s,k,ε}(B^{s - 1 + ε})`.
-/

namespace WaringPaucity

/-- Arithmetic counting input from Chow–Dietmann [2] v3 §1.5 Theorem 1.6
(or equivalently Appendix A from weak Bombieri–Lang + Abramovich [7, 8],
where weak Bombieri–Lang over `ℚ` is a special case of
`OAI.NumberTheory.Vojta.Main.strong_bombieri_lang` in `github.com/openai/math`):
since every positive-dimensional integral closed subvariety `Y ⊆ X` meeting `U = X \ L`
satisfies `a(Y, H) ≤ s - 1` (Section 4) and positive integer vectors in `U` are precisely
the non-diagonal solutions (Section 2), for every `ε > 0` there is a constant `C` such that
`E_{s,k}(B) ≤ C * B^{s - 1 + ε}` for all `B ≥ 1`. -/
structure ArithmeticInput (s k : ℕ) where
  nonDiag_bound : ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℕ, 1 ≤ B →
      (E s k B : ℝ) ≤ C * (B : ℝ) ^ (((s - 1 : ℕ) : ℝ) + ε)

/-- **Main Theorem (Equation (1) of `Waring-paucity-audit.md`)**:
For `2 ≤ s < k` and any `ε > 0`, assuming the arithmetic counting input for `U = X \ L`
(whose geometric hypothesis `a(Y, H) ≤ s - 1` is proved in `FujitaGap.lean` and whose
diagonal correspondence is proved in `LinearSpaces.lean`):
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

end WaringPaucity
