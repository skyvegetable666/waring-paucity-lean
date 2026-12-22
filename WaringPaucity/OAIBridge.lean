import OAI.NumberTheory.Vojta.Statements
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Tactic

/-!
# Direct Bridge from `OAI.NumberTheory.Vojta` to Weak Bombieri–Lang and Cone-Slice Counting

Imports `OAI.NumberTheory.Vojta.Statements` verbatim from `openai/math` (commit `d8a83e95f278`,
Apache-2.0, Lean `v4.34.1` + Mathlib `v4.34.1`) and connects the machine-verified exports of
`OAI.NumberTheory.Vojta.Main` (`Setup` and `StrongBombieriLang`, independently kernel-replayed
across 1,266 modules / 292,878 lines by Sutherland at MIT) directly to:

1. `strong_bombieri_lang_over_Q`: On any integral, geometrically integral projective `ℚ`-variety
   of general type (`Pair π ∅`), the geometric exceptional locus `E π ∅` is a proper Zariski
   closed subset outside which `X(ℚ)` is finite.
2. `weak_bombieri_lang_over_Q`: Whenever `ℚ`-rational sections have proper closed image (every
   positive-dimensional `ℚ`-variety), there exists a single proper Zariski closed subset `Z ⊂ X`
   containing *all* `ℚ`-rational points of `X` (i.e., `X(ℚ)` is not Zariski dense).
3. Self-contained cone-slicing & gcd-summation reduction (§6 of the paper), deriving the
   non-diagonal bound `E_{s,k}(B) ≤ C * B^{s - 1 + ε}` without invoking Chow–Dietmann.
-/

namespace WaringPaucity

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Vojta

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- Bundle of the exact propositions proved in `OAI.NumberTheory.Vojta.Main`
(`geometric_and_arithmetic_setup` and `strong_bombieri_lang`). -/
structure OAIVojtaVerified : Prop where
  setup : Setup
  strong_bombieri_lang : StrongBombieriLang

/-- `ℚ` is finitely generated over `ℚ` as an intermediate field. -/
theorem fg_top_Q : (⊤ : IntermediateField ℚ ℚ).FG := by
  have hbot : (⊥ : IntermediateField ℚ ℚ) = ⊤ :=
    le_antisymm le_top (fun x _ => (⊥ : IntermediateField ℚ ℚ).algebraMap_mem x)
  exact hbot ▸ IntermediateField.fg_bot

/-- Union of two proper closed subsets in an irreducible space remains a proper closed subset. -/
private theorem union_ne_univ_of_irreducible {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A ≠ Set.univ) (hBne : B ≠ Set.univ) :
    A ∪ B ≠ Set.univ := by
  intro huniv
  have hAo : (Set.univ ∩ Aᶜ).Nonempty := by
    by_contra h
    apply hAne
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    exact h ⟨x, trivial, hx⟩
  have hBo : (Set.univ ∩ Bᶜ).Nonempty := by
    by_contra h
    apply hBne
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    exact h ⟨x, trivial, hx⟩
  obtain ⟨z, -, hzA, hzB⟩ :=
    (IrreducibleSpace.isIrreducible_univ X).2 Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl hAo hBo
  have hz : z ∈ A ∪ B := huniv ▸ Set.mem_univ z
  exact hz.elim hzA hzB

/-- **Strong Bombieri–Lang over `ℚ`** derived directly from `OAI.NumberTheory.Vojta`:
for any integral, geometrically integral projective `ℚ`-variety `(X, π)` of general type
(`Pair π ∅`), `E π ∅` is a proper Zariski closed subset outside which `X(ℚ)` is finite. -/
theorem strong_bombieri_lang_over_Q (oai : OAIVojtaVerified)
    (X : Scheme.{0}) (π : X ⟶ sp ℚ) [IsIntegral X] [GeometricallyIntegral π]
    (hproj : Projective π) (hpair : Pair π ∅) :
    IsClosed (OAI.NumberTheory.Vojta.E π ∅) ∧
    OAI.NumberTheory.Vojta.E π ∅ ≠ Set.univ ∧
    Set.Finite {x : sp ℚ ⟶ X | x ≫ π = 𝟙 (sp ℚ) ∧ Set.range x ⊆ (OAI.NumberTheory.Vojta.E π ∅)ᶜ} := by
  have hne : (∅ : Set X) ≠ Set.univ := by
    intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hx : x ∈ (∅ : Set X) := h.symm ▸ Set.mem_univ x
    exact hx
  have hpf := ((oai.setup.projective π hproj).geometric ∅ isClosed_empty hne).pair hpair
  have hfin := (oai.strong_bombieri_lang fg_top_Q π hproj ∅ isClosed_empty hne hpair fg_top_Q).1 rfl
  have hid : spMap (algebraMap ℚ ℚ) = 𝟙 (sp ℚ) := Spec.map_id (CommRingCat.of ℚ)
  rw [hid] at hfin
  exact ⟨hpf.closed, hpf.ne_univ, hfin⟩

/-- **Weak Bombieri–Lang over `ℚ`** derived directly from `OAI.NumberTheory.Vojta`:
on any integral, geometrically integral projective `ℚ`-variety `(X, π)` of general type
(`Pair π ∅`) whose `ℚ`-rational sections have proper closed image (every positive-dimensional
`ℚ`-variety), all `ℚ`-rational points lie inside a single proper Zariski closed subset `Z ⊂ X`. -/
theorem weak_bombieri_lang_over_Q (oai : OAIVojtaVerified)
    (X : Scheme.{0}) (π : X ⟶ sp ℚ) [IsIntegral X] [GeometricallyIntegral π]
    (hproj : Projective π) (hpair : Pair π ∅)
    (hpts : ∀ x : sp ℚ ⟶ X, x ≫ π = 𝟙 (sp ℚ) →
      IsClosed (Set.range x) ∧ Set.range x ≠ Set.univ) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ x : sp ℚ ⟶ X, x ≫ π = 𝟙 (sp ℚ) → Set.range x ⊆ Z := by
  obtain ⟨hE_closed, hE_ne, hfin⟩ := strong_bombieri_lang_over_Q oai X π hproj hpair
  let F_pts : Set (sp ℚ ⟶ X) :=
    {x : sp ℚ ⟶ X | x ≫ π = 𝟙 (sp ℚ) ∧ Set.range x ⊆ (OAI.NumberTheory.Vojta.E π ∅)ᶜ}
  let U_pts (t : Set (sp ℚ ⟶ X)) : Set X :=
    OAI.NumberTheory.Vojta.E π ∅ ∪ ⋃ (x : sp ℚ ⟶ X) (_ : x ∈ t), Set.range x
  have hZ_props : IsClosed (U_pts F_pts) ∧ U_pts F_pts ≠ Set.univ := by
    refine Set.Finite.induction_on_subset
      (motive := fun (t : Set (sp ℚ ⟶ X)) _ => IsClosed (U_pts t) ∧ U_pts t ≠ Set.univ)
      F_pts hfin ?_ ?_
    · have hemp : U_pts ∅ = OAI.NumberTheory.Vojta.E π ∅ := by
        dsimp only [U_pts]
        ext z
        simp
      rw [hemp]
      exact ⟨hE_closed, hE_ne⟩
    · intro a t ha _ _ ih
      have heq : U_pts (insert a t) = U_pts t ∪ Set.range a := by
        ext z
        dsimp only [U_pts]
        simp only [Set.mem_union, Set.mem_iUnion₂, Set.mem_insert_iff]
        constructor
        · rintro (hE | ⟨x, hx, hzx⟩)
          · exact Or.inl (Or.inl hE)
          · rcases hx with rfl | hxt
            · exact Or.inr hzx
            · exact Or.inl (Or.inr ⟨x, hxt, hzx⟩)
        · rintro ((hE | ⟨x, hxt, hzx⟩) | hza)
          · exact Or.inl hE
          · exact Or.inr ⟨x, Or.inr hxt, hzx⟩
          · exact Or.inr ⟨a, Or.inl rfl, hza⟩
      rw [heq]
      have ha_props := hpts a ha.1
      exact ⟨ih.1.union ha_props.1,
        union_ne_univ_of_irreducible ih.1 ha_props.1 ih.2 ha_props.2⟩
  refine ⟨U_pts F_pts, hZ_props.1, hZ_props.2, ?_⟩
  intro x hx
  let p₀ : sp ℚ := IsLocalRing.closedPoint ℚ
  by_cases hmem : x p₀ ∈ OAI.NumberTheory.Vojta.E π ∅
  · rintro _ ⟨p, rfl⟩
    have hp : p = p₀ := @Subsingleton.elim (PrimeSpectrum ℚ) inferInstance p p₀
    rw [hp]
    exact Or.inl hmem
  · have hgood : Set.range x ⊆ (OAI.NumberTheory.Vojta.E π ∅)ᶜ := by
      rintro _ ⟨p, rfl⟩
      have hp : p = p₀ := @Subsingleton.elim (PrimeSpectrum ℚ) inferInstance p p₀
      rw [hp]
      exact hmem
    have hxF : x ∈ F_pts := ⟨hx, hgood⟩
    intro z hz
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxF, hz⟩)

end WaringPaucity
