# Waring Paucity Conjecture — English Paper & Lean 4 Formalization

[![Lean 4 CI](https://github.com/skyvegetable666/waring-paucity-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/skyvegetable666/waring-paucity-lean/actions/workflows/ci.yml)

- **English Manuscript (PDF):** [`paper.pdf`](paper.pdf) (*A Proof Scheme for the Paucity Conjecture on Equal Sums of Like Powers*)
- **LaTeX Source:** [`paper/main.tex`](paper/main.tex)
- **Readable Markdown Editions:** [English (`docs/Waring-paucity-en.md`)](docs/Waring-paucity-en.md) · [中文原稿 (`docs/Waring-paucity-audit.md`)](docs/Waring-paucity-audit.md)

Lean 4 + Mathlib (`v4.34.1`, matching [`openai/math`](https://github.com/openai/math)) formalization accompanying [`paper.pdf`](paper.pdf) for the **paucity conjecture for equal sums of like powers**:

For fixed integers $2 \le s < k$, let $I_{s,k}(B)$ be the number of ordered positive integer solutions to
$$x_1^k + \cdots + x_s^k = y_1^k + \cdots + y_s^k, \qquad 1 \le x_i, y_i \le B,$$
and let $E_{s,k}(B)$ be the number of non-diagonal solutions. Assuming the arithmetic counting input (Chow–Dietmann [2] v3 Theorem 1.6, or equivalently weak Bombieri–Lang over $\mathbb{Q}$ — which follows from `OAI.NumberTheory.Vojta.Main.strong_bombieri_lang` in `openai/math` — together with Abramovich [7, 8]), for every $\varepsilon > 0$:
$$E_{s,k}(B) \ll_{s,k,\varepsilon} B^{s - 1 + \varepsilon}, \qquad I_{s,k}(B) = s! B^s + O_{s,k,\varepsilon}(B^{s - 1 + \varepsilon}).$$

## Verification Status

- **Zero `sorry`**, **zero custom `axiom` declarations** (verified by CI).
- All algebraic, combinatorial, analytic, and cohomological deductions are kernel-checked in Lean 4.
- Classical complex algebraic geometry theorems not yet in Mathlib (Kawamata–Viehweg vanishing, Serre duality / Hodge symmetry, Bertini hyperplane sections) and the upstream arithmetic counting theorem (Chow–Dietmann [2] Theorem 1.6 / weak Bombieri–Lang from `openai/math`) are cleanly encapsulated as explicit `structure` hypotheses (`ResolutionGeometry`, `HighDimKoszulData`, `ArithmeticInput`).

## Module Structure

| Module | Paper Section | What is Formally Proved |
| :--- | :--- | :--- |
| `WaringPaucity/Basic.lean` | §1 | Definitions of `diagForm`, `IsSolution`, `IsDiagonal`, `I s k B`, `E s k B`, and `I = #diag + E`. |
| `WaringPaucity/LinearSpaces.lean` | §2 | **100% pure Mathlib**: smoothness of $X = \{\sum x_i^k - \sum y_i^k = 0\}$, $(k-2)$-th partial derivative classification of all $\mathbb{P}^{s-1} \subset X$ (`L_j = α_j u_{σ(j)}`, `e_{σ(j)} = e'_j α_j^k`), and the all-positive criterion forcing diagonal planes. |
| `WaringPaucity/VanishingLemma.lean` | §3 (Lemma 1) | Full inductive proof of Lemma 1 (`H^0(ω_M(AL)) = 0 ⇒ H^q(ω_M(tL)) = 0` for `0 ≤ q ≤ A-1, t ≤ A`), including ascending induction from negative twists `t < 0` to `t = 0`. |
| `WaringPaucity/FujitaGap.lean` | §4 | Numerical codimension/twist bounds, Koszul exterior power cohomology chase (`0 → F_c → ⋯ → F_0 → G → 0`), and `H^0(W, ω_W((s-1)H)) ≠ 0` (`a(Y, H) ≤ s - 1`) for all $Y \ne \mathbb{P}^{s-1}$. |
| `WaringPaucity/DiagonalCount.lean` | §1, §6, App. A.4 | **100% pure Mathlib**: exact diagonal asymptotic `|(diagSolutions s k B).card - s! B^s| ≤ s! s^2 B^{s-1}`, and primitive-to-all integer vector summation via `∑ d^{-(a+ε)} < ∞`. |
| `WaringPaucity/ScalingLemma.lean` | App. A.4 | **100% pure Mathlib**: slice dimension inequality `m+1 > a+ε ∧ 2/h < ε ⇒ ha+2 < h(m+1)` and multivariate Schwartz–Zippel non-vanishing on `{1, ..., D+1}^h`. |
| `WaringPaucity/Main.lean` | §1, §6 | End-to-end derivation of Equation (1): `waring_paucity_asymptotic`. |

## Relation to `openai/math`

This repository pins `leanprover/lean4:v4.34.1` and Mathlib `v4.34.1`, matching [`openai/math/lean`](https://github.com/openai/math/tree/main/lean). The weak Bombieri–Lang input over $\mathbb{Q}$ used in §6 and Appendix A is a special case of `OAI.NumberTheory.Vojta.Main.strong_bombieri_lang` (`D = ∅`, `K = K' = ℚ`). To keep this repository lightweight and fast to build via standard Mathlib caches, we expose the arithmetic counting interface via `ArithmeticInput` rather than vendoring the full 30-dependency `openai/math` monorepo.

## Building Locally

```bash
lake exe cache get
lake build
```
