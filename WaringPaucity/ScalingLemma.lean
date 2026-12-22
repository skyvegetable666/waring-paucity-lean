import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Appendix A.4: Scaling & Slice Dimension Lemmas

Formalizes two key elementary ingredients in Appendix A.4 of `Waring-paucity-audit.md`:
1. The slice dimension inequality: `m + 1 > a + ε` and `2 / h < ε` imply `h * a + 2 < h * (m + 1)`,
   which validates the hypothesis `l = h * a + 2 < h * (m + 1)` of Appendix A.3.
2. The grid non-vanishing lemma (Schwartz–Zippel on `{1, ..., D + 1}^h`): a nonzero multivariate
   polynomial of degree `≤ D` in each variable cannot vanish on `{1, ..., D + 1}^h`.
-/

namespace WaringPaucity

/-- Slice dimension inequality bridging A.4 to A.3:
if `m + 1 > a + ε` and `2 / h < ε` (with `h ≥ 1`), then `h * a + 2 < h * (m + 1)`. -/
theorem slice_dim_lt {m a h : ℕ} {ε : ℝ} (hh : 1 ≤ h)
    (hm : (a : ℝ) + ε < (m : ℝ) + 1) (hε : (2 : ℝ) / (h : ℝ) < ε) :
    h * a + 2 < h * (m + 1) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have h1 : (2 : ℝ) < ε * (h : ℝ) := (div_lt_iff₀ hh_pos).mp hε
  have h2 : (h : ℝ) * (a : ℝ) + (h : ℝ) * ε < (h : ℝ) * ((m : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left hm hh_pos
    linarith
  have h3 : ((h * a + 2 : ℕ) : ℝ) < ((h * (m + 1) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h3

/-- Univariate grid non-vanishing: a nonzero polynomial of degree `≤ D` over a domain of
characteristic `0` has a non-root in `{1, ..., D + 1}`. -/
theorem exists_nat_eval_ne_zero_univar {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (p : Polynomial K) (hp : p ≠ 0) (D : ℕ) (hdeg : p.natDegree ≤ D) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ D + 1 ∧ p.eval (n : K) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  -- The image of `Finset.Icc 1 (D + 1)` in `K` has cardinality `D + 1` and all are roots of `p`.
  let S : Finset K := (Finset.Icc 1 (D + 1)).image (Nat.cast : ℕ → K)
  have hcard : S.card = D + 1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective]
    simp
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    dsimp only [S] at hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    exact h n hn.1 hn.2
  have hle : S.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hroots : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  omega

/-- Multivariate grid non-vanishing (Appendix A.4):
if `P ∈ K[X_1, ..., X_h]` (`CharZero K`) is nonzero and has degree `≤ D` in each variable,
then there exists `λ : Fin h → ℕ` with `1 ≤ λ i ≤ D + 1` such that `eval (λ ·) P ≠ 0`. -/
theorem exists_grid_eval_ne_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K] :
    ∀ {h : ℕ} (P : MvPolynomial (Fin h) K) (hP : P ≠ 0) (D : ℕ)
      (hdeg : ∀ i, P.degreeOf i ≤ D),
      ∃ lam : Fin h → ℕ, (∀ i, 1 ≤ lam i ∧ lam i ≤ D + 1) ∧
        MvPolynomial.eval (fun i => (lam i : K)) P ≠ 0
  | 0, P, hP, _, _ => by
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro heval
    apply hP
    rw [MvPolynomial.eq_C_of_isEmpty P]
    have h0 : MvPolynomial.eval (fun i : Fin 0 => (Fin.elim0 i : K))
        (MvPolynomial.C (P.coeff 0)) = 0 := by
      rwa [← MvPolynomial.eq_C_of_isEmpty P]
    rw [MvPolynomial.eval_C] at h0
    rw [h0, map_zero]
  | h + 1, P, hP, D, hdeg => by
    -- View `P` as a univariate polynomial in variable `0` over `MvPolynomial (Fin h) K`.
    let e := MvPolynomial.finSuccEquiv K h
    let Q : Polynomial (MvPolynomial (Fin h) K) := e P
    have hQ : Q ≠ 0 := by
      intro h0
      exact hP (e.injective (by simp [Q, h0]))
    -- Its leading coefficient `Q.leadingCoeff` is a nonzero polynomial in `Fin h` variables.
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hlc_deg : ∀ j : Fin h, Q.leadingCoeff.degreeOf j ≤ D := by
      intro j
      -- Every monomial of `Q.leadingCoeff` comes from a monomial of `P` with degree `≤ D` in `j.succ`.
      rw [MvPolynomial.degreeOf_def]
      refine Finset.sup_le fun s hs => ?_
      have hs' : MvPolynomial.coeff s Q.leadingCoeff ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      have hcoeff := MvPolynomial.coeff_coeff_finSuccEquiv (R := K) (n := h) P Q.natDegree s
      rw [Polynomial.leadingCoeff] at hs'
      rw [← hcoeff] at hs'
      have hmem : Finsupp.cons Q.natDegree s ∈ P.support := MvPolynomial.mem_support_iff.mpr hs'
      have hle := MvPolynomial.degreeOf_le_iff.mp (hdeg j.succ) (Finsupp.cons Q.natDegree s) hmem
      simpa [Finsupp.cons_succ] using hle
    -- Apply induction hypothesis to `Q.leadingCoeff` to get `lam_tail : Fin h → ℕ`.
    obtain ⟨lam_tail, hlam_tail, hlc_eval⟩ :=
      exists_grid_eval_ne_zero Q.leadingCoeff hlc_ne D hlc_deg
    -- Specialize the tail variables of `Q` at `lam_tail` to get a univariate polynomial `q ∈ K[X]`.
    let evTail : MvPolynomial (Fin h) K →+* K :=
      MvPolynomial.eval (fun j => (lam_tail j : K))
    let q : Polynomial K := Q.map evTail
    have hq_ne : q ≠ 0 := by
      intro h0
      have : q.coeff Q.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at this
      exact hlc_eval this
    have hq_deg : q.natDegree ≤ D := by
      calc q.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
        _ = P.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv P
        _ ≤ D := hdeg 0
    obtain ⟨lam0, hlam0_lo, hlam0_hi, hq_eval⟩ :=
      exists_nat_eval_ne_zero_univar q hq_ne D hq_deg
    refine ⟨Fin.cons lam0 lam_tail, ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨hlam0_lo, hlam0_hi⟩ hlam_tail i
    · have hcomp : MvPolynomial.eval (fun i : Fin (h + 1) => ((Fin.cons lam0 lam_tail i : ℕ) : K)) P =
          q.eval (lam0 : K) := by
        have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := K) (n := h)
          (Fin.cons (lam0 : K) (fun j => (lam_tail j : K))) P
        have hfun : (fun i : Fin (h + 1) => ((Fin.cons lam0 lam_tail i : ℕ) : K)) =
            Fin.cons (lam0 : K) (fun j => (lam_tail j : K)) := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hfun]
        simpa [q, Q, e, evTail, Polynomial.eval_map] using h1
      rw [hcomp]
      exact hq_eval

end WaringPaucity
