import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import WaringPaucity.Basic

/-!
# Section 2: Smoothness and Classification of Maximal Linear Spaces `ℙ^{s-1} ⊂ X`

Formalizes Section 2 of `Waring-paucity-audit.md` in pure Mathlib (zero custom axioms, zero sorry):
1. Smoothness of `X = {∑ x_i^k - ∑ y_i^k = 0} ⊂ ℙ^{2s-1}` in characteristic `0`.
2. Complete classification of linear subspaces `ℙ^{s-1} ⊂ X` via `(k - 2)`-th partial derivatives:
   if `∑ e_i u_i^k = ∑ e'_j L_j(u)^k` with `e_i, e'_j ∈ {1, -1}` and `k ≥ 3`, then there exist
   a permutation `σ : Equiv.Perm (Fin s)` and scalars `α : Fin s → K` such that
   `L_j = α_j · u_{σ(j)}` and `e_{σ(j)} = e'_j · α_j^k`.
3. All-positive real point criterion: if a `ℙ^{s-1} ⊂ X` contains a point with all positive
   real coordinates, then every `α_j = 1` and `e_{σ(j)} = e'_j`, so every paired coordinate
   consists of one `x`-variable and one `y`-variable, i.e., a diagonal plane.
-/

namespace WaringPaucity

open MvPolynomial

/-! ### 1. Smoothness of `X` -/

/-- The gradient of `F(x, y) = ∑ x_i^k - ∑ y_i^k` vanishes only at `(0, 0)` in characteristic `0`. -/
theorem smooth_diagForm {K : Type*} [Field K] [CharZero K] {s k : ℕ} (hk : 1 ≤ k)
    (x y : Fin s → K)
    (hx : ∀ i, (k : K) * (x i) ^ (k - 1) = 0)
    (hy : ∀ i, -((k : K) * (y i) ^ (k - 1)) = 0) :
    x = 0 ∧ y = 0 := by
  have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · funext i
    have h1 := (mul_eq_zero.mp (hx i)).resolve_left hk0
    by_cases hk1 : k - 1 = 0
    · rw [hk1, pow_zero] at h1
      exact absurd h1 one_ne_zero
    · exact eq_zero_of_pow_eq_zero h1
  · funext i
    have h0 : (k : K) * (y i) ^ (k - 1) = 0 := neg_eq_zero.mp (hy i)
    have h1 := (mul_eq_zero.mp h0).resolve_left hk0
    by_cases hk1 : k - 1 = 0
    · rw [hk1, pow_zero] at h1
      exact absurd h1 one_ne_zero
    · exact eq_zero_of_pow_eq_zero h1

/-! ### 2. Linear forms and `(k - 2)`-th partial derivatives -/

/-- A homogeneous linear form `L(u) = ∑ a, c a · X a` in `MvPolynomial (Fin s) K`. -/
noncomputable def linForm {K : Type*} [CommRing K] {s : ℕ} (c : Fin s → K) :
    MvPolynomial (Fin s) K :=
  ∑ a : Fin s, C (c a) * X a

theorem pderiv_linForm {K : Type*} [CommRing K] {s : ℕ} (c : Fin s → K) (i : Fin s) :
    pderiv i (linForm c) = C (c i) := by
  unfold linForm
  rw [map_sum]
  have hterm : ∀ a : Fin s, pderiv i (C (c a) * X a) = if a = i then C (c i) else 0 := by
    intro a
    by_cases h : a = i
    · subst h; simp [Derivation.leibniz, pderiv_C, pderiv_X]
    · simp [h, Derivation.leibniz, pderiv_C, pderiv_X, Pi.single_apply]
  simp [hterm]

/-- Iterated partial derivative of a power of a linear form:
`(∂_i)^m (L^k) = (k^{\underline{m}} · c_i^m) · L^{k - m}`. -/
theorem pderiv_iter_linForm_pow {K : Type*} [CommRing K] {s : ℕ}
    (c : Fin s → K) (i : Fin s) (k : ℕ) :
    ∀ m, m ≤ k →
      (pderiv i)^[m] ((linForm c) ^ k) =
        C ((Nat.descFactorial k m : K) * (c i) ^ m) * (linForm c) ^ (k - m)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [Function.iterate_succ_apply', pderiv_iter_linForm_pow c i k m (by omega)]
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
    rw [Derivation.leibniz_pow, pderiv_linForm, smul_eq_mul]
    have hsub : k - m - 1 = k - (m + 1) := by omega
    rw [hsub]
    have hdesc : Nat.descFactorial k (m + 1) = (k - m) * Nat.descFactorial k m :=
      Nat.descFactorial_succ k m
    rw [hdesc]
    push_cast
    rw [pow_succ]
    simp only [map_mul, map_natCast]
    ring

/-- The standard basis squares `X_i^2` are linearly independent in `MvPolynomial (Fin s) K`. -/
theorem linearIndependent_X_sq {K : Type*} [Field K] (s : ℕ) :
    LinearIndependent K (fun i : Fin s => (X i : MvPolynomial (Fin s) K) ^ 2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hcoeff := congr_arg (fun p : MvPolynomial (Fin s) K => p.coeff (Finsupp.single i 2)) hg
  simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    smul_eq_mul] at hcoeff
  have hsingle : ∀ a : Fin s,
      ((X a : MvPolynomial (Fin s) K) ^ 2).coeff (Finsupp.single i 2) =
      if a = i then 1 else 0 := by
    intro a
    rw [show (X a : MvPolynomial (Fin s) K) ^ 2 = monomial (Finsupp.single a 2) 1 by
      rw [X, monomial_pow, one_pow, smul_eq_mul, mul_one]]
    rw [coeff_monomial]
    split_ifs with h1 h2
    · rfl
    · exfalso; apply h2
      have := congr_fun (congr_arg DFunLike.coe h1) a
      simp [Finsupp.single_apply] at this
      by_contra hne
      rw [if_neg (Ne.symm hne)] at this
      omega
    · exfalso; subst h2; exact h1 rfl
    · rfl
  simp [hsingle] at hcoeff
  exact hcoeff

/-- Coefficient of `X_a * X_b` (`a ≠ b`) in `(linForm c)^2` is `2 * c a * c b`. -/
theorem coeff_cross_linForm_sq {K : Type*} [CommRing K] {s : ℕ}
    (c : Fin s → K) {a b : Fin s} (hab : a ≠ b) :
    ((linForm c) ^ 2).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      2 * c a * c b := by
  rw [sq, linForm, Finset.sum_mul]
  simp only [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ u v : Fin s,
      (C (c u) * X u * (C (c v) * X v)).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then c u * c v else 0 := by
    intro u v
    have hmul : C (c u) * X u * (C (c v) * X v) =
        monomial (Finsupp.single u 1 + Finsupp.single v 1) (c u * c v) := by
      rw [X, X, C_mul_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
    rw [hmul, coeff_monomial]
    have hiff : Finsupp.single u 1 + Finsupp.single v 1 =
        Finsupp.single a 1 + Finsupp.single b 1 ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      constructor
      · intro heq
        have ha := congr_fun (congr_arg DFunLike.coe heq) a
        have hb := congr_fun (congr_arg DFunLike.coe heq) b
        simp [Finsupp.single_apply, hab, hab.symm] at ha hb
        by_cases hua : u = a
        · subst hua
          simp [hab] at ha hb
          left; exact ⟨rfl, hb.symm⟩
        · by_cases hub : u = b
          · subst hub
            simp [hab, hab.symm] at ha hb
            right; exact ⟨rfl, ha.symm⟩
          · simp [hua, hub] at ha hb
            have h1 : (if v = a then (1 : ℕ) else 0) = 1 := ha
            have h2 : (if v = b then (1 : ℕ) else 0) = 1 := hb
            split_ifs at h1 h2 with h3 h4
            · exact absurd (h3.symm.trans h4) hab
            · omega
            · omega
            · omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact add_comm _ _
    simp [hiff]
  simp only [hterm]
  rw [Finset.sum_eq_add a b hab]
  · simp [hab, hab.symm]
    ring
  · intro u _ hua hub
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [hua, hub]
  · exact Finset.mem_univ a
  · exact Finset.mem_univ b

/-- Coefficient of `X_a * X_b` (`a ≠ b`) in any `X_i^2` is `0`. -/
theorem coeff_cross_X_sq {K : Type*} [CommRing K] {s : ℕ}
    (i : Fin s) {a b : Fin s} (hab : a ≠ b) :
    ((X i : MvPolynomial (Fin s) K) ^ 2).coeff (Finsupp.single a 1 + Finsupp.single b 1) = 0 := by
  rw [show (X i : MvPolynomial (Fin s) K) ^ 2 = monomial (Finsupp.single i 2) 1 by
    rw [X, monomial_pow, one_pow, smul_eq_mul, mul_one]]
  rw [coeff_monomial, if_neg]
  intro heq
  have ha := congr_fun (congr_arg DFunLike.coe heq) a
  have hb := congr_fun (congr_arg DFunLike.coe heq) b
  simp [Finsupp.single_apply, hab, hab.symm] at ha hb
  by_cases hia : i = a
  · subst hia; simp [hab] at ha
  · simp [hia] at ha

/-- **Section 2 Classification Theorem**:
If `k ≥ 3`, `e_i, e'_j ∈ {1, -1}`, and `∑ e_i X_i^k = ∑ e'_j L_j^k` over a field `K` of
characteristic `0`, then there exist a permutation `σ : Equiv.Perm (Fin s)` and scalars
`α : Fin s → K` such that `L_j = α_j · X_{σ(j)}` and `e_{σ(j)} = e'_j · α_j^k`. -/
theorem classify_maximal_linear_space {K : Type*} [Field K] [CharZero K] {s k : ℕ}
    (hk : 3 ≤ k)
    (e e' : Fin s → K)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (he' : ∀ j, e' j = 1 ∨ e' j = -1)
    (c : Fin s → Fin s → K)
    (hEq : ∑ i : Fin s, C (e i) * (X i : MvPolynomial (Fin s) K) ^ k =
           ∑ j : Fin s, C (e' j) * (linForm (c j)) ^ k) :
    ∃ (σ : Equiv.Perm (Fin s)) (α : Fin s → K),
      (∀ j, linForm (c j) = C (α j) * X (σ j)) ∧
      (∀ j, e (σ j) = e' j * (α j) ^ k) := by
  let S_X := Submodule.span K (Set.range (fun i : Fin s => (X i : MvPolynomial (Fin s) K) ^ 2))
  let S_L := Submodule.span K (Set.range (fun j : Fin s => (linForm (c j)) ^ 2))
  -- Step 1: Apply `(∂_i)^{k - 2}` to show `X_i^2 ∈ S_L` for all `i`.
  have hX_in_L : ∀ i : Fin s, (X i : MvPolynomial (Fin s) K) ^ 2 ∈ S_L := by
    intro i
    have hderiv := congr_arg ((pderiv i)^[k - 2]) hEq
    -- Helper: `(∂_i)^m` is `K`-linear on sums and `C a * _`
    have hiter_sum : ∀ (t : Finset (Fin s)) (f : Fin s → MvPolynomial (Fin s) K) (m : ℕ),
        (pderiv i)^[m] (∑ a ∈ t, f a) = ∑ a ∈ t, (pderiv i)^[m] (f a) := by
      intro t f m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_sum]
        exact Finset.sum_congr rfl fun a _ => (Function.iterate_succ_apply' (pderiv i) m (f a)).symm
    have hiter_C_mul : ∀ (a : K) (p : MvPolynomial (Fin s) K) (m : ℕ),
        (pderiv i)^[m] (C a * p) = C a * (pderiv i)^[m] p := by
      intro a p m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, Derivation.leibniz, pderiv_C,
            smul_zero, add_zero, smul_eq_mul, ← Function.iterate_succ_apply' (pderiv i) m p]
    rw [hiter_sum Finset.univ (fun a : Fin s => C (e a) * (X a : MvPolynomial (Fin s) K) ^ k) (k - 2),
        hiter_sum Finset.univ (fun j : Fin s => C (e' j) * (linForm (c j)) ^ k) (k - 2)] at hderiv
    simp only [hiter_C_mul] at hderiv
    -- Evaluate LHS using `X a = linForm (Pi.single a 1)`
    have hLHS : ∀ a : Fin s,
        (pderiv i)^[k - 2] ((X a : MvPolynomial (Fin s) K) ^ k) =
        if a = i then C (Nat.descFactorial k (k - 2) : K) * (X i) ^ 2 else 0 := by
      intro a
      have hXa : (X a : MvPolynomial (Fin s) K) = linForm (fun b => if b = a then 1 else 0) := by
        unfold linForm
        simp
      rw [hXa, pderiv_iter_linForm_pow _ i k (k - 2) (by omega)]
      have hksub : k - (k - 2) = 2 := by omega
      rw [hksub]
      split_ifs with h
      · subst h
        simp [← hXa]
      · have hne : i ≠ a := Ne.symm h
        have hkm : k - 2 ≠ 0 := by omega
        simp [hne, zero_pow hkm]
    simp only [hLHS] at hderiv
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hderiv
    -- Evaluate RHS
    have hRHS : ∀ j : Fin s,
        (pderiv i)^[k - 2] ((linForm (c j)) ^ k) =
        C ((Nat.descFactorial k (k - 2) : K) * (c j i) ^ (k - 2)) * (linForm (c j)) ^ 2 := by
      intro j
      have := pderiv_iter_linForm_pow (c j) i k (k - 2) (by omega)
      rwa [show k - (k - 2) = 2 by omega] at this
    simp only [hRHS] at hderiv
    -- Cancel `e i * descFactorial k (k - 2) ≠ 0`
    have he_ne : e i ≠ 0 := by rcases he i with h | h <;> simp [h]
    have hdf_pos : 0 < Nat.descFactorial k (k - 2) := Nat.descFactorial_pos.mpr (by omega)
    have hdf_ne : (Nat.descFactorial k (k - 2) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdf_pos)
    have hcomb : (X i : MvPolynomial (Fin s) K) ^ 2 =
        ∑ j : Fin s, ((e i)⁻¹ * e' j * (c j i) ^ (k - 2)) • ((linForm (c j)) ^ 2) := by
      have hscaled : C ((e i * (Nat.descFactorial k (k - 2) : K))⁻¹) *
          (C (e i) * (C (Nat.descFactorial k (k - 2) : K) * (X i) ^ 2)) =
          C ((e i * (Nat.descFactorial k (k - 2) : K))⁻¹) *
          ∑ j : Fin s, C (e' j) *
            (C ((Nat.descFactorial k (k - 2) : K) * (c j i) ^ (k - 2)) * (linForm (c j)) ^ 2) :=
        congr_arg (C ((e i * (Nat.descFactorial k (k - 2) : K))⁻¹) * ·) hderiv
      have hL : C ((e i * (Nat.descFactorial k (k - 2) : K))⁻¹) *
          (C (e i) * (C (Nat.descFactorial k (k - 2) : K) * (X i) ^ 2)) = (X i) ^ 2 := by
        rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc,
            inv_mul_cancel₀ (mul_ne_zero he_ne hdf_ne), map_one, one_mul]
      rw [hL, Finset.mul_sum] at hscaled
      rw [hscaled]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
      simp only [MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      field_simp [he_ne, hdf_ne]
    rw [hcomb]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, rfl⟩
  -- Step 2: `S_X = S_L` by dimension comparison (`finrank S_X = s ≥ finrank S_L`).
  have hle : S_X ≤ S_L := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hX_in_L i)
  have hfin_X : Module.finrank K S_X = s := by
    rw [finrank_span_eq_card (linearIndependent_X_sq s), Fintype.card_fin]
  -- Helper: `finrank (span (range v)) ≤ Fintype.card ι`
  have hfin_range : ∀ {ι : Type*} [Fintype ι] (v : ι → MvPolynomial (Fin s) K),
      Module.finrank K (Submodule.span K (Set.range v)) ≤ Fintype.card ι := by
    intro ι _ v
    classical
    calc Module.finrank K (Submodule.span K (Set.range v))
        ≤ (Set.range v).toFinset.card := finrank_span_le_card (Set.range v)
      _ = (Finset.univ.image v).card := by simp [Set.toFinset_range]
      _ ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
      _ = Fintype.card ι := Finset.card_univ
  have hfin_L : Module.finrank K S_L ≤ s := by
    calc Module.finrank K S_L
        ≤ Fintype.card (Fin s) := hfin_range (fun j : Fin s => (linForm (c j)) ^ 2)
      _ = s := Fintype.card_fin s
  have h_eq_span : S_X = S_L := by
    have : FiniteDimensional K S_L :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  -- Step 3: Each `L_j^2 ∈ S_X`, so `c j a * c j b = 0` for all `a ≠ b`.
  have hcross : ∀ j a b, a ≠ b → c j a * c j b = 0 := by
    intro j a b hab
    have hmem : (linForm (c j)) ^ 2 ∈ S_X := by
      rw [h_eq_span]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hcoeff0 : ((linForm (c j)) ^ 2).coeff (Finsupp.single a 1 + Finsupp.single b 1) = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hx hy => by simp [MvPolynomial.coeff_add, hx, hy])
        (fun r _ _ hx => by simp [MvPolynomial.coeff_smul, hx]) hmem
      rintro _ ⟨i, rfl⟩
      exact coeff_cross_X_sq i hab
    rw [coeff_cross_linForm_sq (c j) hab] at hcoeff0
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    rw [mul_assoc] at hcoeff0
    exact (mul_eq_zero.mp hcoeff0).resolve_left h2
  -- Step 4: Every `L_j` has a unique nonzero coordinate `σ j`, and `σ` is a bijection.
  have hnonzero : ∀ j : Fin s, ∃ a : Fin s, c j a ≠ 0 := by
    intro j
    by_contra h0
    push Not at h0
    have hLj0 : (linForm (c j)) ^ 2 = 0 := by
      have : linForm (c j) = 0 := by unfold linForm; simp [h0]
      simp [this]
    -- Then `S_L` is spanned by the remaining `s - 1` elements, contradicting `finrank S_L = s`.
    let subSpan := Submodule.span K
      (Set.range (fun m : {m : Fin s // m ≠ j} => (linForm (c m.1)) ^ 2))
    have hsub : S_L ≤ subSpan := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨m, rfl⟩
      dsimp only
      by_cases hmj : m = j
      · subst hmj; rw [hLj0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨m, hmj⟩, rfl⟩
    have hcard_lt : Module.finrank K S_L < s := by
      have : FiniteDimensional K subSpan :=
        FiniteDimensional.span_of_finite K (Set.finite_range _)
      have h1 : Module.finrank K S_L ≤ Module.finrank K subSpan :=
        Submodule.finrank_mono hsub
      have h2 : Module.finrank K subSpan ≤ Fintype.card {m : Fin s // m ≠ j} :=
        hfin_range (fun m : {m : Fin s // m ≠ j} => (linForm (c m.1)) ^ 2)
      have h3 : Fintype.card {m : Fin s // m ≠ j} < s := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter (fun m : Fin s => m ≠ j)) = Finset.univ.erase j := by
          ext m; simp [and_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        have : 0 < s := Fin.pos j
        omega
      omega
    rw [← h_eq_span, hfin_X] at hcard_lt
    omega
  choose f hf using hnonzero
  have hlin_eq : ∀ j : Fin s, linForm (c j) = C (c j (f j)) * X (f j) := by
    intro j
    unfold linForm
    rw [Finset.sum_eq_single (f j)]
    · intro a _ ha
      have hmul := hcross j a (f j) ha
      have hca : c j a = 0 := (mul_eq_zero.mp hmul).resolve_right (hf j)
      simp [hca]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `f : Fin s → Fin s` must be surjective (hence bijective), otherwise `S_L` is contained
  -- in a proper subspace of `S_X`.
  have hf_surj : Function.Surjective f := by
    intro i
    by_contra hi
    push Not at hi
    let subSpan := Submodule.span K
      (Set.range (fun a : {a : Fin s // a ≠ i} => (X a.1 : MvPolynomial (Fin s) K) ^ 2))
    have hsub : S_L ≤ subSpan := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [hlin_eq j, mul_pow, ← map_pow]
      have : C (c j (f j) ^ 2) * (X (f j)) ^ 2 = (c j (f j) ^ 2) • ((X (f j)) ^ 2) := by
        rw [Algebra.smul_def]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f j, hi j⟩, rfl⟩)
    have hfin_lt : Module.finrank K S_L < s := by
      have : FiniteDimensional K subSpan :=
        FiniteDimensional.span_of_finite K (Set.finite_range _)
      have h1 := Submodule.finrank_mono hsub
      have h2 := hfin_range (fun a : {a : Fin s // a ≠ i} => (X a.1 : MvPolynomial (Fin s) K) ^ 2)
      have h3 : Fintype.card {a : Fin s // a ≠ i} < s := by
        rw [Fintype.card_subtype]
        have : (Finset.univ.filter (fun a : Fin s => a ≠ i)) = Finset.univ.erase i := by
          ext a; simp [and_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        have : 0 < s := Fin.pos i
        omega
      omega
    rw [← h_eq_span, hfin_X] at hfin_lt
    omega
  let σ : Equiv.Perm (Fin s) :=
    Equiv.ofBijective f ⟨(Finite.injective_iff_surjective (f := f)).mpr hf_surj, hf_surj⟩
  refine ⟨σ, fun j => c j (f j), hlin_eq, ?_⟩
  -- Step 5: Match coefficients of `X_{σ(j)}^k` in `hEq`.
  intro j
  have hcoeff := congr_arg (fun p : MvPolynomial (Fin s) K => p.coeff (Finsupp.single (σ j) k)) hEq
  simp only [MvPolynomial.coeff_sum] at hcoeff
  have hL : ∀ i : Fin s,
      (C (e i) * (X i : MvPolynomial (Fin s) K) ^ k).coeff (Finsupp.single (σ j) k) =
      if i = σ j then e (σ j) else 0 := by
    intro i
    rw [show C (e i) * (X i : MvPolynomial (Fin s) K) ^ k = monomial (Finsupp.single i k) (e i) by
      rw [X, monomial_pow, one_pow, C_mul_monomial, mul_one, smul_eq_mul, mul_one]]
    rw [coeff_monomial]
    split_ifs with h1 h2
    · subst h2; rfl
    · exfalso; apply h2
      have := congr_fun (congr_arg DFunLike.coe h1) i
      simp [Finsupp.single_apply] at this
      by_contra hne
      rw [if_neg (Ne.symm hne)] at this
      omega
    · exfalso; subst h2; exact h1 rfl
    · rfl
  have hR : ∀ m : Fin s,
      (C (e' m) * (linForm (c m)) ^ k).coeff (Finsupp.single (σ j) k) =
      if m = j then e' j * (c j (f j)) ^ k else 0 := by
    intro m
    rw [hlin_eq m, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    rw [show C (e' m * (c m (f m)) ^ k) * (X (f m) : MvPolynomial (Fin s) K) ^ k =
        monomial (Finsupp.single (f m) k) (e' m * (c m (f m)) ^ k) by
      rw [X, monomial_pow, one_pow, C_mul_monomial, mul_one, smul_eq_mul, mul_one]]
    rw [coeff_monomial]
    have hiff : Finsupp.single (f m) k = Finsupp.single (σ j) k ↔ m = j := by
      constructor
      · intro h1
        have := congr_fun (congr_arg DFunLike.coe h1) (f m)
        simp [Finsupp.single_apply] at this
        have hfm : f m = σ j := by
          by_contra hne
          rw [if_neg (Ne.symm hne)] at this
          omega
        exact σ.injective hfm
      · rintro rfl; rfl
    split_ifs with h1 h2
    · subst h2; rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  simp [hL, hR] at hcoeff
  exact hcoeff

/-! ### 3. All-positive real point criterion (Section 2) -/

/-- If a maximal linear space `L_j = α_j · u_{σ(j)}` with `e_{σ(j)} = e'_j · α_j^k`
contains a point with all positive real coordinates, then `α_j = 1` and `e_{σ(j)} = e'_j`. -/
theorem all_positive_forces_diagonal {s k : ℕ} (hk : 1 ≤ k)
    (e e' : Fin s → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (he' : ∀ j, e' j = 1 ∨ e' j = -1)
    (σ : Equiv.Perm (Fin s)) (α : Fin s → ℝ)
    (hpow : ∀ j, e (σ j) = e' j * (α j) ^ k)
    (u : Fin s → ℝ) (hu : ∀ i, 0 < u i) (hLpos : ∀ j, 0 < α j * u (σ j)) :
    (∀ j, α j = 1) ∧ (∀ j, e (σ j) = e' j) := by
  have hα_pos : ∀ j, 0 < α j := by
    intro j
    exact pos_of_mul_pos_left (hLpos j) (le_of_lt (hu (σ j)))
  have hα_one : ∀ j, α j = 1 := by
    intro j
    have hpow_pos : 0 < (α j) ^ k := pow_pos (hα_pos j) k
    have hpow_eq : (α j) ^ k = 1 := by
      rcases he (σ j) with h1 | h1 <;> rcases he' j with h2 | h2
      · have := hpow j; rw [h1, h2, one_mul] at this; exact this.symm
      · have := hpow j; rw [h1, h2] at this; linarith
      · have := hpow j; rw [h1, h2, one_mul] at this; linarith
      · have := hpow j; rw [h1, h2] at this; linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (α j) ^ k < 1 ^ k := pow_lt_pow_left₀ hlt (le_of_lt (hα_pos j)) (by omega)
      rw [one_pow, hpow_eq] at this
      exact lt_irrefl 1 this
    · have : 1 ^ k < (α j) ^ k := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      rw [one_pow, hpow_eq] at this
      exact lt_irrefl 1 this
  refine ⟨hα_one, fun j => ?_⟩
  have := hpow j
  rw [hα_one j, one_pow, mul_one] at this
  exact this

end WaringPaucity
