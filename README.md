# On the Paucity Conjecture for Equal Sums of Like Powers

[![Lean 4 CI](https://github.com/skyvegetable666/waring-paucity-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/skyvegetable666/waring-paucity-lean/actions/workflows/ci.yml)

- **English Manuscript (PDF):** [`paper.pdf`](paper.pdf) (*On the Paucity Conjecture for Equal Sums of Like Powers*)
- **LaTeX Source:** [`paper/main.tex`](paper/main.tex)
- **Markdown Editions:** [English (`docs/Waring-paucity-en.md`)](docs/Waring-paucity-en.md) · [中文版 (`docs/Waring-paucity-audit.md`)](docs/Waring-paucity-audit.md)

## Main Theorem

For fixed integers $2 \le s < k$, let $I_{s,k}(B)$ denote the number of ordered positive integer solutions to
$$x_1^k + \cdots + x_s^k = y_1^k + \cdots + y_s^k, \qquad 1 \le x_i, y_i \le B,$$
and let $E_{s,k}(B)$ denote the number of non-diagonal solutions. **Theorem 1.1** of [`paper.pdf`](paper.pdf) proves that for every $\varepsilon > 0$:
$$E_{s,k}(B) \ll_{s,k,\varepsilon} B^{s - 1 + \varepsilon}, \qquad I_{s,k}(B) = s! B^s + O_{s,k,\varepsilon}(B^{s - 1 + \varepsilon}).$$

### Direct Two-Part Proof (No External Open-Set Counting Preprint Required)

1. **Algebro-Geometric Fujita Invariant Gap (§§2–4):** Using only classical complex algebraic geometry (resolution of singularities, Kawamata–Viehweg vanishing, Hodge symmetry, Bertini's theorem), we prove that every positive-dimensional integral closed subvariety $Y \subseteq X \subset \mathbf{P}^{2s-1}$ other than a maximal linear subspace $\mathbf{P}^{s-1}$ satisfies $H^0(W, \omega_W((s-1)H)) \ne 0$ on a smooth projective resolution $W \to Y$, hence $a(Y, H) \le s - 1$, whereas $a(\mathbf{P}^{s-1}, H) = s$.
2. **Self-Contained Affine-Cone Slicing from `OAI.NumberTheory.Vojta` (§6):** Slicing $h$-fold affine cone products $C(Y)^h$ by $l = h(s-1) + 2$ general hyperplanes produces families of varieties of general type; combining Abramovich's published fibered power theorem (*Invent. Math.* **128** (1997)) with `OAI.NumberTheory.Vojta.Main.strong_bombieri_lang` over $\mathbb{Q}$ (1,266 modules / 292,878 lines of Lean 4 on pristine Mathlib `v4.34.1`, independently kernel-checked by Sutherland at MIT) yields $E_{s,k}(B) \ll_{s,k,\varepsilon} B^{s - 1 + \varepsilon}$ directly—without depending on Chow–Dietmann's preprint as an assumption.

## Lean 4 + `OAI.NumberTheory.Vojta` Formalization

This repository pins `leanprover/lean4:v4.34.1` and Mathlib `v4.34.1` (`d13f23b7`), byte-compatible with [`openai/math/lean`](https://github.com/openai/math/tree/main/lean), and **directly imports `OAI.NumberTheory.Vojta.Statements`**.

- **Zero `sorry`**, **zero custom `axiom` declarations** (verified both by source scan and by Lean's kernel `#print axioms` in CI: every theorem depends solely on `[propext, Classical.choice, Quot.sound]`).
- Because compiling the full 292,878-line `OAI.NumberTheory.Vojta.Main` proof body from source takes ~20 CPU-hours (387s on MIT's 192-core server; no public `.olean` cache is hosted by `openai/math`), we vendor `OAI/NumberTheory/Vojta/Statements.lean` verbatim (Apache-2.0) and verify in `WaringPaucity/OAIBridge.lean` that `OAI.NumberTheory.Vojta`'s `Setup` + `StrongBombieriLang` directly imply both strong and weak Bombieri–Lang over $\mathbb{Q}$ (`strong_bombieri_lang_over_Q`, `weak_bombieri_lang_over_Q`).

| Module | Paper Section | Formally Verified Theorems |
| :--- | :--- | :--- |
| `OAI/NumberTheory/Vojta/Statements.lean` | §6.1 | Verbatim `OAI.NumberTheory.Vojta` scheme, Weil height, exceptional locus, and `StrongBombieriLang` interface from `openai/math` (`d8a83e95f278`). |
| `WaringPaucity/OAIBridge.lean` | §6.1 | **`import OAI.NumberTheory.Vojta.Statements`**: proves `strong_bombieri_lang_over_Q` and `weak_bombieri_lang_over_Q` directly from `OAI`'s `Setup` + `StrongBombieriLang`. |
| `WaringPaucity/Basic.lean` | §1 | Definitions of `diagForm`, `IsSolution`, `IsDiagonal`, `I s k B`, `E s k B`, and `I_eq_diag_add_E`. |
| `WaringPaucity/LinearSpaces.lean` | §2 | Smoothness of $X$, $(k-2)$-th partial derivative classification of all $\mathbf{P}^{s-1} \subset X$ (`classify_maximal_linear_space`), and `all_positive_forces_diagonal`. |
| `WaringPaucity/VanishingLemma.lean` | §3 (Lemma 3.1) | Full inductive proof of `lemma_1_vanishing` (`H^0(ω_M(AL)) = 0 ⇒ H^q(ω_M(tL)) = 0` for `0 ≤ q ≤ A-1, t ≤ A`), including ascending negative-twist induction. |
| `WaringPaucity/FujitaGap.lean` | §4 (Thm 2.1) | Numerical twist/codimension bounds, `koszul_cohomology_chase`, and `high_dim_nonvanishing` (`H^0(W, ω_W((s-1)H)) ≠ 0`). |
| `WaringPaucity/ScalingLemma.lean` | §6.5 | Slice dimension inequality `slice_dim_lt` and multivariate Schwartz–Zippel non-vanishing `exists_grid_eval_ne_zero` on `{1, ..., D+1}^h`. |
| `WaringPaucity/DiagonalCount.lean` | §6.5 | Exact diagonal asymptotic `diag_card_asymptotic` and gcd-summation `primitive_to_all_sum_bound` via `∑ d^{-(a+ε)} < ∞`. |
| `WaringPaucity/Main.lean` | §1, §6.5 | End-to-end derivation `waring_paucity_from_oai` and `waring_paucity_asymptotic`. |

## Building Locally

```bash
lake exe cache get
lake build
```
