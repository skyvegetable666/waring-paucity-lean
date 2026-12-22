import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Waring Paucity Conjecture — Basic Definitions

Defines the counting functions `I s k B` (all ordered positive integer solutions to
`x₁^k + ... + x_s^k = y₁^k + ... + y_s^k` in `[1, B]`), `diagSolutions` (diagonal solutions),
and `E s k B` (non-diagonal solutions), matching Section 1 of `Waring-paucity-audit.md`.
-/

namespace WaringPaucity

/-- The diagonal Fermat-type form `F(x, y) = ∑ x_i^k - ∑ y_i^k`. -/
def diagForm {R : Type*} [CommRing R] (s k : ℕ) (x y : Fin s → R) : R :=
  ∑ i : Fin s, (x i) ^ k - ∑ i : Fin s, (y i) ^ k

/-- An ordered pair `(x, y)` of `s`-tuples of natural numbers satisfies the equal-sums equation. -/
def IsSolution (s k : ℕ) (x y : Fin s → ℕ) : Prop :=
  ∑ i : Fin s, (x i) ^ k = ∑ i : Fin s, (y i) ^ k

instance (s k : ℕ) (x y : Fin s → ℕ) : Decidable (IsSolution s k x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- An ordered pair `(x, y)` is a diagonal solution if `y` is a permutation of `x`. -/
def IsDiagonal (s : ℕ) (x y : Fin s → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin s), ∀ i, y i = x (σ i)

instance (s : ℕ) (x y : Fin s → ℕ) : Decidable (IsDiagonal s x y) :=
  Fintype.decidableExistsFintype

/-- Every diagonal pair is automatically a solution to `x₁^k + ... + x_s^k = y₁^k + ... + y_s^k`. -/
theorem isSolution_of_isDiagonal {s k : ℕ} {x y : Fin s → ℕ} (h : IsDiagonal s x y) :
    IsSolution s k x y := by
  rcases h with ⟨σ, hσ⟩
  unfold IsSolution
  have h1 : (∑ i : Fin s, (y i) ^ k) = ∑ i : Fin s, (x (σ i)) ^ k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ i]
  rw [h1]
  exact (Equiv.sum_comp σ (fun i => (x i) ^ k)).symm

/-- The finite box `{1, ..., B}^s` represented via `Fin s → Fin B` (shifted by `+ 1`). -/
def boxTuple (B : ℕ) (x : Fin s → Fin B) : Fin s → ℕ :=
  fun i => (x i).val + 1

/-- All ordered positive integer solutions in `[1, B]^{2s}`. -/
def allSolutions (s k B : ℕ) : Finset ((Fin s → Fin B) × (Fin s → Fin B)) :=
  Finset.univ.filter fun p => IsSolution s k (boxTuple B p.1) (boxTuple B p.2)

/-- Diagonal solutions in `[1, B]^{2s}`. -/
def diagSolutions (s k B : ℕ) : Finset ((Fin s → Fin B) × (Fin s → Fin B)) :=
  (allSolutions s k B).filter fun p => IsDiagonal s (boxTuple B p.1) (boxTuple B p.2)

/-- Non-diagonal solutions in `[1, B]^{2s}`. -/
def nonDiagSolutions (s k B : ℕ) : Finset ((Fin s → Fin B) × (Fin s → Fin B)) :=
  (allSolutions s k B).filter fun p => ¬ IsDiagonal s (boxTuple B p.1) (boxTuple B p.2)

/-- Total number of ordered positive integer solutions `I_{s,k}(B)`. -/
def I (s k B : ℕ) : ℕ := (allSolutions s k B).card

/-- Number of non-diagonal ordered positive integer solutions `E_{s,k}(B)`. -/
def E (s k B : ℕ) : ℕ := (nonDiagSolutions s k B).card

/-- Decomposition `I_{s,k}(B) = #diag + E_{s,k}(B)`. -/
theorem I_eq_diag_add_E (s k B : ℕ) :
    I s k B = (diagSolutions s k B).card + E s k B := by
  unfold I E diagSolutions nonDiagSolutions
  exact (Finset.filter_card_add_filter_neg_card_eq_card (s := allSolutions s k B)
    (p := fun p => IsDiagonal s (boxTuple B p.1) (boxTuple B p.2))).symm

end WaringPaucity
