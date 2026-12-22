import Mathlib.Tactic

/-!
# Section 3: Vanishing Lemma on a Resolution (Lemma 1)

Formalizes Lemma 1 of `Waring-paucity-audit.md`:
Let `M` be a smooth complex integral projective variety of dimension `r ≥ 1`,
`g : M → ℙ^N` generically immersive, `L = g^* O(1)`, and `1 ≤ A ≤ r`.
If `H^0(M, ω_M(A L)) = 0`, then for all integers `0 ≤ q ≤ A - 1` and `t ≤ A`,
`H^q(M, ω_M(t L)) = 0`.

The four standard complex algebraic geometry inputs (section multiplication,
Kawamata–Viehweg vanishing for big & nef `t L` with `t > 0`, Serre duality + Hodge
symmetry + Euler exterior power generation for `t = 0`, and Bertini hyperplane section
+ adjunction exact sequences) are packaged as an explicit `structure ResolutionGeometry`,
so the entire inductive proof of Lemma 1 is kernel-checked with zero custom axioms.
-/

namespace WaringPaucity

/-- Interface for cohomology vanishing `H^q(M, ω_M(t L)) = 0` on smooth projective varieties
equipped with a generically immersive morphism `g : M → ℙ^N` and `L = g^* O(1)`. -/
structure ResolutionGeometry where
  /-- Smooth complex integral projective varieties with a generically immersive map to `ℙ^N`. -/
  Obj : Type*
  /-- Dimension `r = dim M`. -/
  dim : Obj → ℕ
  /-- `Vanishes M q t` asserts `H^q(M, ω_M(t L)) = 0`. -/
  Vanishes : Obj → ℕ → ℤ → Prop
  /-- `q = 0` monotonicity: multiplying by `s^{A - t}` for a nonzero section `s ∈ H^0(M, L)`
      injects `H^0(M, ω_M(t L))` into `H^0(M, ω_M(A L))`. -/
  zero_mono : ∀ M (t A : ℤ), t ≤ A → Vanishes M 0 A → Vanishes M 0 t
  /-- Kawamata–Viehweg vanishing: since `L` is big and nef, for `q ≥ 1` and `t > 0`,
      `H^q(M, ω_M(t L)) = 0`. -/
  kv_vanishing : ∀ M (q : ℕ) (t : ℤ), 1 ≤ q → 0 < t → Vanishes M q t
  /-- Zero-twist vanishing via Serre duality, Hodge symmetry, and global generation of
      `Ω^q_{ℙ^N}(q + 1)`: if `1 ≤ q ≤ dim M - 1` and `H^0(M, ω_M((q+1) L)) = 0`,
      then `H^q(M, ω_M) = 0`. -/
  hodge_zero_twist : ∀ M (q : ℕ), 1 ≤ q → q < dim M →
      Vanishes M 0 ((q + 1 : ℕ) : ℤ) → Vanishes M q 0
  /-- Bertini hyperplane section & adjunction exact sequences:
      when `dim M ≥ 2`, there exists a smooth irreducible `D ∈ |L|` of dimension `dim M - 1`
      satisfying the two long exact sequence transfer properties. -/
  bertini_section : ∀ M, 2 ≤ dim M → ∃ D : Obj,
      dim D + 1 = dim M ∧
      (∀ (A : ℕ), 2 ≤ A →
        Vanishes M 0 (A : ℤ) → Vanishes M 1 ((A - 1 : ℕ) : ℤ) →
        Vanishes D 0 ((A - 1 : ℕ) : ℤ)) ∧
      (∀ (q : ℕ) (t : ℤ), 1 ≤ q →
        Vanishes D (q - 1) t → Vanishes M q (t + 1) → Vanishes M q t)

/-- Auxiliary ascending induction from negative twists `t ≤ 0` up to `t = 0`. -/
private theorem vanish_neg_step (G : ResolutionGeometry) (M D : G.Obj) (q : ℕ)
    (hstep : ∀ t : ℤ, G.Vanishes D (q - 1) t → G.Vanishes M q (t + 1) → G.Vanishes M q t)
    (hD : ∀ t : ℤ, t ≤ 0 → G.Vanishes D (q - 1) t)
    (h0 : G.Vanishes M q 0) :
    ∀ n : ℕ, G.Vanishes M q (-(n : ℤ)) := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ m ih =>
    have h1 : (-(m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    have hle : (-(m + 1 : ℕ) : ℤ) ≤ 0 := by omega
    refine hstep (-(m + 1 : ℕ) : ℤ) (hD _ hle) ?_
    rw [h1]
    exact ih

/-- **Lemma 1** (`Waring-paucity-audit.md`, §3):
If `1 ≤ A ≤ dim M` and `H^0(M, ω_M(A L)) = 0`, then `H^q(M, ω_M(t L)) = 0`
for all `0 ≤ q ≤ A - 1` and all `t ≤ A`. -/
theorem lemma_1_vanishing (G : ResolutionGeometry) :
    ∀ (A : ℕ), 1 ≤ A → ∀ (M : G.Obj), A ≤ G.dim M →
      G.Vanishes M 0 (A : ℤ) →
      ∀ (q : ℕ) (t : ℤ), q ≤ A - 1 → t ≤ (A : ℤ) → G.Vanishes M q t := by
  intro A
  induction A with
  | zero => intro h; omega
  | succ A' ih =>
    intro hA M hdim h0A q t hq ht
    -- Case q = 0: monotonicity of global sections
    by_cases hq0 : q = 0
    · subst hq0
      exact G.zero_mono M t (A' + 1 : ℕ) ht h0A
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      -- Since q ≥ 1 and q ≤ A', we must have A' ≥ 1, hence A' + 1 ≥ 2 and dim M ≥ 2
      have hA'1 : 1 ≤ A' := by omega
      have hdim2 : 2 ≤ G.dim M := by omega
      -- Subcase t > 0: Kawamata–Viehweg vanishing
      by_cases ht_pos : 0 < t
      · exact G.kv_vanishing M q t hq1 ht_pos
      · -- First establish t = 0 via Hodge symmetry + Euler wedge product
        have hzero : G.Vanishes M q 0 := by
          have hq_lt : q < G.dim M := by omega
          have hq1_le : ((q + 1 : ℕ) : ℤ) ≤ ((A' + 1 : ℕ) : ℤ) := by omega
          have h0_q1 : G.Vanishes M 0 ((q + 1 : ℕ) : ℤ) :=
            G.zero_mono M ((q + 1 : ℕ) : ℤ) ((A' + 1 : ℕ) : ℤ) hq1_le h0A
          exact G.hodge_zero_twist M q hq1 hq_lt h0_q1
        -- Subcase t = 0
        by_cases ht0 : t = 0
        · subst ht0
          exact hzero
        · -- Subcase t < 0: Bertini hyperplane section + induction on A
          have ht_neg : t < 0 := by omega
          obtain ⟨D, hDdim, hD0, hDstep⟩ := G.bertini_section M hdim2
          have hM1 : G.Vanishes M 1 ((A' + 1 - 1 : ℕ) : ℤ) := by
            apply G.kv_vanishing M 1 ((A' + 1 - 1 : ℕ) : ℤ) (le_refl 1)
            omega
          have hDA' : G.Vanishes D 0 (A' : ℤ) := by
            have := hD0 (A' + 1) (by omega) h0A hM1
            simpa using this
          have hD_ind : ∀ u : ℤ, u ≤ 0 → G.Vanishes D (q - 1) u := by
            intro u hu
            exact ih hA'1 D (by omega) hDA' (q - 1) u (by omega) (by omega)
          have hneg_all := vanish_neg_step G M D q (hDstep q · hq1) hD_ind hzero
          have h_eq : t = -((-t).toNat : ℤ) := by omega
          rw [h_eq]
          exact hneg_all (-t).toNat

end WaringPaucity
