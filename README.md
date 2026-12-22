# Fujita Invariant Gaps on Smooth Hypersurfaces, the Paucity Conjecture, and Erdős Problems #323 and #325

[![Lean 4 CI](https://github.com/skyvegetable666/waring-paucity-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/skyvegetable666/waring-paucity-lean/actions/workflows/ci.yml)

- **English Manuscript (PDF):** [`paper.pdf`](paper.pdf) (*Fujita Invariant Gaps on Smooth Hypersurfaces, the Paucity Conjecture, and Erdős Problems #323 and #325*)
- **LaTeX Source:** [`paper/main.tex`](paper/main.tex)
- **Markdown Editions:** [English (`docs/Waring-paucity-en.md`)](docs/Waring-paucity-en.md) · [中文版 (`docs/Waring-paucity-audit.md`)](docs/Waring-paucity-audit.md)

## Main Results

1. **Universal Fujita Invariant Gap & General Smooth Hypersurface Point Bound (Theorems 2.1 & 1.1):**  
   Let $2 \le s < k$, and let $X \subset \mathbf{P}^{2s-1}$ be **any** smooth projective hypersurface of degree $k$ (without assuming that $X$ is diagonal or general). Every positive-dimensional integral closed subvariety $Y \subseteq X$ other than a maximal linear subspace $\mathbf{P}^{s-1} \subset X$ satisfies $H^0(W, \omega_W((s-1)H)) \ne 0$ on any smooth projective resolution $W \to Y$, and hence $a(Y, H) \le s - 1 < s = a(\mathbf{P}^{s-1}, H)$ (extending beyond the $d \le n/2$ and general-hypersurface regimes of Davidson–Wooley [`hexagon:2612.02186v2`](https://hexagonmath.org/2612.02186v2), without using the minimal model program). Consequently, whenever $X \subset \mathbf{P}^{2s-1}_{\mathbb{Q}}$ is not swept out by $(s-1)$-planes (in particular whenever $X_{\overline{\mathbb{Q}}}$ contains only finitely many $\mathbf{P}^{s-1}$'s, or none at all), integer solutions on $U_X = X \setminus \mathcal{L}(X)$ satisfy:
   $$\#\{v \in \mathbb{Z}^{2s} : 0 < \|v\|_\infty \le B,\ [v] \in U_X\} \ll_{X,\varepsilon} B^{s - 1 + \varepsilon}.$$

2. **Paucity Conjecture for Equal Sums of Like Powers (Theorem 1.2):**  
   Specializing Theorem 1.1 to $\sum_{i=1}^s x_i^k = \sum_{i=1}^s y_i^k$ across the full range $2 \le s < k$ yields, for every $\varepsilon > 0$ (without invoking Chow–Dietmann's preprint or Salberger's dimension growth theorem):
   $$E_{s,k}(B) \ll_{s,k,\varepsilon} B^{s - 1 + \varepsilon}, \qquad I_{s,k}(B) = s! B^s + O_{s,k,\varepsilon}(B^{s - 1 + \varepsilon}).$$

3. **Resolution of Erdős Problem #325 for all $k \ge 4$ (Closing $4 \le k \le 32$) + Weaker Form for all $k \ge 3$, and Erdős Problem #323 (Corollary 1.3):**  
   Let $f_{k,m}(x) = \#\{0 \le n \le x : n = v_1^k + \cdots + v_m^k,\ v_i \in \mathbb{Z}_{\ge 0}\}$.
   - **Strong Erdős Problem #325 across $k \ge 4$:** For all $1 \le m < k$, $f_{k,m}(x) = \frac{\Gamma(1+1/k)^m}{m!\,\Gamma(1+m/k)} x^{m/k} + O_{k,m,\varepsilon}(x^{(m-1+\varepsilon)/k})$. Setting $m = 3$ establishes $f_{k,3}(x) \gg_k x^{3/k}$ (and its exact Gamma asymptotic) for **every $k \ge 4$**, closing the entire previously open range **$4 \le k \le 32$** below Browning–Heath-Brown's $k \ge 33$ bound ([`erdosproblems.ai/problems/325`](https://erdosproblems.ai/problems/325)).
   - **Weaker Erdős Problem #325 across all $k \ge 3$ & Erdős Problem #323:** Combining $k \ge 4$ with $f_{k,k}(x) \gg_{k,\varepsilon} x^{1-\varepsilon}$ at $k = 3$ establishes $f_{k,3}(x) \gg_{k,\varepsilon} x^{3/k - \varepsilon}$ for **all $k \ge 3$** (resolving `Erdos325.erdos_325.variants.weaker` in Google DeepMind's `formal-conjectures`, leaving only the $\varepsilon$-free cubic question $f_{3,3}(x) \gg x$ open), and gives an independent proof of Erdős Problem #323 (see §1 of [`paper.pdf`](paper.pdf) for a detailed comparison with Liu's concurrent diagonal-block + Salberger note on #323).

## Lean 4 + `OAI.NumberTheory.Vojta` Formalization

This repository pins `leanprover/lean4:v4.34.1` and Mathlib `v4.34.1` (`d13f23b7`), byte-compatible with [`openai/math/lean`](https://github.com/openai/math/tree/main/lean), and **directly imports `OAI.NumberTheory.Vojta.Statements`**.

- **Zero `sorry`**, **zero custom `axiom` declarations** (verified both by source scan and by Lean's kernel `#print axioms` in CI: every theorem depends solely on `[propext, Classical.choice, Quot.sound]`).
- Because compiling the full 292,878-line `OAI.NumberTheory.Vojta.Main` proof body from source takes ~20 CPU-hours (387s on MIT's 192-core server; no public `.olean` cache is hosted by `openai/math`), we vendor `OAI/NumberTheory/Vojta/Statements.lean` verbatim (Apache-2.0) and verify in `WaringPaucity/OAIBridge.lean` that `OAI.NumberTheory.Vojta`'s `Setup` + `StrongBombieriLang` directly imply both strong and weak Bombieri–Lang over $\mathbb{Q}$ (`strong_bombieri_lang_over_Q`, `weak_bombieri_lang_over_Q`).

| Module | Paper Section | Formally Verified Theorems |
| :--- | :--- | :--- |
| `OAI/NumberTheory/Vojta/Statements.lean` | §6.1 | Verbatim `OAI.NumberTheory.Vojta` scheme, Weil height, exceptional locus, and `StrongBombieriLang` interface from `openai/math` (`d8a83e95f278`). |
| `WaringPaucity/OAIBridge.lean` | §6.1 | **`import OAI.NumberTheory.Vojta.Statements`**: proves `strong_bombieri_lang_over_Q` and `weak_bombieri_lang_over_Q` directly from `OAI`'s `Setup` + `StrongBombieriLang`. |
| `WaringPaucity/Basic.lean` | §1 | Definitions of `diagForm`, `IsSolution`, `IsDiagonal`, `I s k B`, `E s k B`, and `I_eq_diag_add_E`. |
| `WaringPaucity/LinearSpaces.lean` | §2 | Smoothness of $X_{\mathrm{diag}}$, $(k-2)$-th partial derivative classification of all $\mathbf{P}^{s-1} \subset X_{\mathrm{diag}}$ (`classify_maximal_linear_space`), and `all_positive_forces_diagonal`. |
| `WaringPaucity/VanishingLemma.lean` | §3 (Lemma 3.1) | Full inductive proof of `lemma_1_vanishing` (`H^0(ω_M(AL)) = 0 ⇒ H^q(ω_M(tL)) = 0` for `0 ≤ q ≤ A-1, t ≤ A`), including ascending negative-twist induction. |
| `WaringPaucity/FujitaGap.lean` | §4 (Thm 2.1) | Numerical twist/codimension bounds, `koszul_cohomology_chase`, and `high_dim_nonvanishing` (`H^0(W, ω_W((s-1)H)) ≠ 0` on arbitrary smooth hypersurfaces). |
| `WaringPaucity/ScalingLemma.lean` | §6.4 | Slice dimension inequality `slice_dim_lt` and multivariate Schwartz–Zippel non-vanishing `exists_grid_eval_ne_zero` on `{1, ..., D+1}^h`. |
| `WaringPaucity/DiagonalCount.lean` | §6.4 | Exact diagonal asymptotic `diag_card_asymptotic` and gcd-summation `primitive_to_all_sum_bound` via `∑ d^{-(a+ε)} < ∞`. |
| `WaringPaucity/Main.lean` | §1, §6.4 | End-to-end derivation `waring_paucity_from_oai` and `waring_paucity_asymptotic`. |
| `WaringPaucity/Erdos323_325.lean` | §1, §6.5 (Cor 1.3) | **`cauchy_schwarz_distinct_sums`**, **`erdos_323_subcritical`**, **`erdos_323_critical`**, **`erdos_325_ge_four`** (strong Erdős #325 for all $k \ge 4$, closing $4 \le k \le 32$), and **`erdos_325_weaker`** (weaker Erdős #325 across all $k \ge 3$). |

## Building Locally

```bash
lake exe cache get
lake build
```
