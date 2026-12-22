# On the Paucity Conjecture for Equal Sums of Like Powers

**Full-Parameter Manuscript · December 22, 2026**  
**Author:** Haotian Zhou (Tsinghua University) · [PDF Manuscript (`paper.pdf`)](../paper.pdf) · [LaTeX Source (`paper/main.tex`)](../paper/main.tex)

## 1. Introduction and Main Result

For fixed integers $2 \le s < k$, let $I_{s,k}(B)$ denote the number of ordered positive integer solutions to

$$
x_1^k + \cdots + x_s^k = y_1^k + \cdots + y_s^k, \qquad 1 \le x_i, y_i \le B.
$$

Solutions for which the multisets $\{x_1, \ldots, x_s\}$ and $\{y_1, \ldots, y_s\}$ coincide are called *diagonal solutions*; the number of remaining (non-diagonal) solutions is denoted by $E_{s,k}(B)$. The paucity conjecture, as recorded in Pierce [1, eq. (5.4)], asserts that $I_{s,k}(B) = s! B^s + o(B^s)$.

**Theorem 1.1.** For fixed integers $2 \le s < k$ and every $\epsilon > 0$, one has

$$
\boxed{E_{s,k}(B) \ll_{s,k,\epsilon} B^{s-1+\epsilon}, \qquad
I_{s,k}(B) = s! B^s + O_{s,k,\epsilon}(B^{s-1+\epsilon}).}
\tag{1}
$$

Taking $0 < \epsilon < 1$ establishes the paucity conjecture across the full range $2 \le s < k$ (the boundary case $s = k$ lies outside the conjecture). Below, "critical equality" refers to subvarieties achieving the maximal Fujita invariant $a(Y, H) = s$.

**Architecture of the proof.**
1. *Fujita invariant gap (Sections 2–5).* Using only classical complex algebraic geometry (resolution of singularities, Kawamata–Viehweg vanishing, Hodge symmetry, Bertini's theorem), we prove that every positive-dimensional integral closed subvariety $Y \subseteq X$ other than a $\mathbf{P}^{s-1} \subset X$ satisfies $H^0(W, \omega_W((s-1)H)) \ne 0$ on a smooth projective resolution $W \to Y$, hence $a(Y, H) \le s - 1$, whereas $a(\mathbf{P}^{s-1}, H) = s$.
2. *Self-contained point count from strong Bombieri–Lang (Section 6 of [`paper.pdf`](../paper.pdf)).* Slicing $h$-fold affine cone products $C(Y)^h$ by $l = h(s-1) + 2$ general hyperplanes produces families of varieties of general type; combining Abramovich's fibered power theorem [7, 8] with strong Bombieri–Lang over $\mathbf{Q}$ (`OAI.NumberTheory.Vojta.Main.strong_bombieri_lang` [3], verified across 1,266 Lean 4 modules / 292,878 lines by Sutherland [10]) yields $E_{s,k}(B) \ll_{s,k,\epsilon} B^{s-1+\epsilon}$ directly, without requiring Chow–Dietmann [2] as an assumption. Our companion Lean 4 repository [11] imports `OAI.NumberTheory.Vojta.Statements` directly and verifies the specialization to $\mathbf{Q}$ along with all core algebraic, combinatorial, and cohomological steps.

**Literature boundaries.** A check of arXiv, public GitHub repositories, and Hexagon preprints (searching *paucity conjecture*, *equal sums of like powers*, *non-diagonal solutions*, *Weyl moments*, *Hypothesis K\**, *Fujita invariant*, and *weak Manin*) did not locate an existing derivation of (1) across the full range $2 \le s < k$. Three distinctions affect this comparison:

- Davidson–Wooley [4, Theorem 1.2] establishes $I_{s,k}(B) = O(B^{s+\epsilon})$ for a single equation with $s < k$, explicitly noting on p. 3 that paucity of non-diagonal solutions remains to be addressed. A total bound of $O(B^{s+\epsilon})$ alone cannot isolate the main term.
- Chow–Dietmann [2, Theorem 1.1] for general affine equations requires more variables for a single equation than are available here; we instead use their open-set counting result, Theorem 1.6 of the same paper.
- Our differential-form construction is inspired by Davidson–Wooley [6, Lemma 4.1]. Under the relevant parameters, Remark 4.3 of [6] only implies that certain subvarieties contain large linear spaces, which does not show that the subvarieties themselves are linear spaces. Proving a vanishing lemma directly on a smooth resolution below circumvents this difficulty.

## 2. The Geometric Theorem and Maximal Linear Subspaces

Let $V = \mathbf{C}^{2s}$, with $\mathbf{P}(V)$ parameterizing lines in $V$. Set

$$
X = \{F = 0\} \subset \mathbf{P}^{2s-1}, \qquad
F = \sum_{i=1}^s x_i^k - \sum_{i=1}^s y_i^k.
$$

The equation is defined over $\mathbf{Q}$. Its partial derivatives have no common projective zero, so $X$ is smooth. Distinct positive-degree hypersurface components in $\mathbf{P}^{2s-1}$ ($2s - 1 \ge 3$) must intersect, and multiple components violate smoothness, so $X$ is geometrically integral. Put $n = \dim X = 2s - 2$ and $\iota = 2s - k$, so $K_X = -\iota H$ where $H$ is the hyperplane class. Set

$$
a_0 = s - 1, \qquad
\mathcal{L} = \bigcup_{\Lambda \simeq \mathbf{P}^{s-1},\ \Lambda \subset X} \Lambda, \qquad
U = X \setminus \mathcal{L}.
$$

For any positive-dimensional integral closed subvariety $Y \subseteq X$, choose a smooth projective resolution $W \to Y$, write $f \colon W \to X$ for the composite morphism, and continue to denote by $H$ the pullback of the hyperplane class. Recall

$$
a(Y, H) = \inf\{t \in \mathbf{R} : K_W + t H \text{ is pseudoeffective}\},
$$

where pseudoeffective means belonging numerically to the closure of the effective divisor cone. We prove the sharper effective statement:

$$
Y \text{ is not a }\mathbf{P}^{s-1}\text{ in }X
\quad\Longrightarrow\quad
H^0(W, \omega_W(a_0 H)) \ne 0.
\tag{2}
$$

Hence $a(Y, H) \le s - 1$, whereas $K_{\mathbf{P}^{s-1}} = -s H$ gives $a(\mathbf{P}^{s-1}, H) = s$. This includes $Y = X$ and applies equally to singular or non-normal $Y$.

**Classification of linear subspaces.** If $\mathbf{P}^d \subset X$, then in adapted linear coordinates all tangential partial derivatives along $\mathbf{P}^d$ vanish identically. The remaining $2s - 1 - d$ normal partial derivatives are homogeneous of degree $k - 1 > 0$ with no common zero on $\mathbf{P}^d$, forcing $2s - 1 - d > d$, i.e., $d \le s - 1$.

On any $\mathbf{P}^{s-1} \subset X$, choose $s$ linearly independent coordinate restrictions $u_1, \ldots, u_s$ and write the remaining $s$ coordinate restrictions as linear forms $L_1(u), \ldots, L_s(u)$. Moving the latter to the right-hand side gives

$$
\sum_{i=1}^s e_i u_i^k = \sum_{j=1}^s e'_j L_j(u)^k, \qquad e_i, e'_j \in \{1, -1\}.
$$

Applying $\partial^{k-2}/\partial u_i^{k-2}$ ($k - 2 \ge 1$) for each $u_i$ separately yields $u_i^2 \in \operatorname{span}\{L_1^2, \ldots, L_s^2\}$. Since $u_1^2, \ldots, u_s^2$ are linearly independent, the two spans of squares coincide. Thus each $L_j^2$ has no cross terms, so $L_j$ is a scalar multiple of a single $u_{\sigma(j)}$, the correspondence $\sigma$ is a bijection, and each proportionality scalar satisfies $\alpha_j^k = \pm 1$. There are only finitely many such $\mathbf{P}^{s-1}$, all defined over $\overline{\mathbf{Q}}$, and their union $\mathcal{L}$ is preserved by $\operatorname{Gal}(\overline{\mathbf{Q}}/\mathbf{Q})$. Hence $U$ is an open subvariety defined over $\mathbf{Q}$.

If a $\mathbf{P}^{s-1} \subset X$ contains a real point represented by all-positive coordinates, every proportionality scalar $\alpha_j$ is a positive real $k$-th root of $\pm 1$, hence equals $1$. Paired coordinates therefore carry opposite signs in $F$—one $x$ and one $y$. Conversely, every diagonal plane given by permuting coordinates lies in $\mathcal{L}$. Thus an all-positive vector defines a projective point in $U$ if and only if it is a non-diagonal solution.

## 3. A Vanishing Lemma on Resolutions

The negative-twist regime of the lemma below is the key step. Write $\omega_M(tL) = \omega_M \otimes \mathcal{O}_M(tL)$.

**Lemma 3.1.** Let $M$ be a smooth complex integral projective variety of dimension $r \ge 1$, let $g \colon M \to \mathbf{P}^N$ be immersive at a general point, and set $L = g^*\mathcal{O}(1)$. Let $1 \le A \le r$ be an integer. If

$$
H^0(M, \omega_M(AL)) = 0,
$$

then for all integers $0 \le q \le A - 1$ and $t \le A$,

$$
H^q(M, \omega_M(tL)) = 0.
\tag{3}
$$

**Proof.** Since $\dim g(M) = r$, $L$ is basepoint-free, big, and nef. For $q = 0$, multiplying by the $(A - t)$-th power of any nonzero section of $L$ injects $H^0(M, \omega_M(tL))$ into $H^0(M, \omega_M(AL)) = 0$, proving (3) for $q = 0$ and settling the base case $A = 1$.

Assume now $A \ge 2$ and $1 \le q \le A - 1$. For $t > 0$, (3) follows immediately from Kawamata–Viehweg vanishing.

For $t = 0$, if $H^q(M, \omega_M) \ne 0$, Serre duality and Hodge symmetry give

$$
0 \ne H^{r-q}(M, \mathcal{O}_M), \qquad
0 \ne \alpha \in H^0(M, \Omega_M^{r-q}).
$$

Taking exterior powers of the Euler exact sequence expresses $\Omega_{\mathbf{P}^N}^q(q+1)$ as a quotient of $\bigwedge^{q+1}(\mathbf{C}^{N+1})^\vee \otimes \mathcal{O}_{\mathbf{P}^N}$, so it is globally generated. Pick a point $p \in M$ where $\alpha(p) \ne 0$ and $dg_p$ is injective. Pullbacks of ambient twisted $q$-forms span the fiber $\Omega_M^q((q+1)L)_p$. By nondegeneracy of the exterior product pairing, some global section $\lambda$ satisfies $(\alpha \wedge g^*\lambda)(p) \ne 0$, producing a nonzero section of $\omega_M((q+1)L)$ and contradicting $q + 1 \le A$ together with $q = 0$ vanishing.

For $t < 0$, we induct on $A$. Take a general hyperplane pullback $D \in |L|$. By Bertini's theorem, $D$ is smooth and irreducible because $\dim g(M) \ge 2$ and $|L|$ is basepoint-free, and $g|_D$ remains generically immersive. From the adjunction exact sequence

$$
0 \longrightarrow \omega_M((A-1)L) \longrightarrow \omega_M(AL) \longrightarrow \omega_D((A-1)L|_D) \longrightarrow 0
$$

and $H^1(M, \omega_M((A-1)L)) = 0$ ($A - 1 \ge 1$), we obtain $H^0(D, \omega_D((A-1)L|_D)) = 0$. Applying the induction hypothesis to $(D, L|_D, A - 1)$ gives

$$
H^{q-1}(D, \omega_D(tL|_D)) = 0 \qquad (0 \le q - 1 \le A - 2,\ t < 0).
$$

Using the twisted adjunction exact sequence

$$
0 \longrightarrow \omega_M(tL) \longrightarrow \omega_M((t+1)L) \longrightarrow \omega_D(tL|_D) \longrightarrow 0,
$$

the long exact sequence injects $H^q(M, \omega_M(tL))$ into $H^q(M, \omega_M((t+1)L))$. Iterating upward to the known vanishing at $t = 0$ yields (3). $\square$

## 4. Application Across All Subvariety Dimensions

Write $r = \dim Y = \dim W$. Since $W \to \mathbf{P}(V)$ is generically immersive, Lemma 3.1 applies.

### 4.1. Low dimension: $r < s$

If $Y$ is a linear subspace not equal to any $\mathbf{P}^{s-1}$, then $r \le s - 2$; on $Y$, $K_Y + a_0 H = (s - 2 - r)H$ has a nonzero global section, which pulls back and multiplies with the Jacobian section of $W \to Y$ to give (2).

If $Y$ is nonlinear, $\deg Y \ge 2$. Successive general hyperplane sections produce smooth irreducible $W = W_r \supset \cdots \supset W_1 = C$ with $\dim W_j = j$ and $H$ big and nef on each layer. For $j \ge 2$, the exact sequence

$$
0 \to \omega_{W_j}((j-1)H) \to \omega_{W_j}(jH) \to \omega_{W_{j-1}}((j-1)H) \to 0
$$

and $H^1$ vanishing give surjective restrictions on $H^0$. On $C$, $\deg(H|_C) = H^r = \deg Y \ge 2 > 0$, so $h^1(C, \omega_C(H)) = h^0(C, \mathcal{O}_C(-H)) = 0$ by Serre duality, and Riemann–Roch yields

$$
h^0(W, \omega_W(rH)) \ge h^0(C, \omega_C(H)) = g(C) - 1 + \deg Y > 0.
$$

Multiplying by the $(a_0 - r)$-th power of a nonzero section of $H$ gives (2).

### 4.2. High dimension: $r \ge s$

Set $c = \operatorname{codim}_X Y = 2s - 2 - r$. Then

$$
0 \le c \le s - 2 = a_0 - 1, \qquad \iota = 2s - k \le s - 1 = a_0.
\tag{4}
$$

Suppose for contradiction that $H^0(W, \omega_W(a_0 H)) = 0$. By Lemma 3.1,

$$
H^q(W, \omega_W(tH)) = 0 \qquad (0 \le q \le c,\ t \le a_0).
\tag{5}
$$

**Step 1: Constructing a nonzero section.** Because $X$ is smooth, $f^*\Omega_X^r \to \omega_W$ is generically nonzero. Using $\dim X = r + c$, $K_X = -\iota H$, and $(\Omega_X^r)^\vee \simeq \Omega_X^c \otimes \omega_X^{-1}$, we obtain a nonzero global section

$$
0 \ne \beta \in H^0\!\left(W,\, \omega_W((\iota - c)H) \otimes \bigwedge^c f^*(\Omega_X^1(1))\right).
\tag{6}
$$

**Step 2: Embedding into a quotient bundle.** From the twisted conormal and Euler exact sequences on $X$, the nowhere-vanishing gradient embeds $\mathcal{O}_X(1-k)$ as a subbundle of $V^\vee \otimes \mathcal{O}_X$. Forming the quotient and pulling back to $W$ defines a vector bundle $Q$ fitting into

$$
\begin{aligned}
0 &\to L_0 \to V^\vee \otimes \mathcal{O}_W \to Q \to 0, \qquad L_0 = \mathcal{O}_W((1-k)H), \\
0 &\to f^*(\Omega_X^1(1)) \to Q \to \mathcal{O}_W(H) \to 0.
\end{aligned}
$$

Taking the $c$-th exterior power of the second sequence injects $\bigwedge^c f^*(\Omega_X^1(1)) \hookrightarrow \bigwedge^c Q$, so (6) gives

$$
0 \ne \beta' \in H^0(W, \mathcal{G}), \qquad \mathcal{G} = \omega_W((\iota - c)H) \otimes \bigwedge^c Q.
\tag{7}
$$

**Step 3: Proving $H^0(W, \mathcal{G}) = 0$.** Taking the exterior-power Koszul resolution of $Q$ from the first sequence and tensoring with $\omega_W((\iota - c)H)$ yields an exact complex

$$
0 \to \mathcal{F}_c \to \cdots \to \mathcal{F}_1 \to \mathcal{F}_0 \to \mathcal{G} \to 0, \qquad
\mathcal{F}_j = \bigwedge^{c-j} V^\vee \otimes \omega_W\big((\iota - c - j(k-1))H\big).
\tag{8}
$$

By (4), every $0 \le j \le c$ satisfies $j \le a_0 - 1$ and $\iota - c - j(k-1) \le a_0$, so $H^j(W, \mathcal{F}_j) = 0$ by (5). Setting $\mathcal{K}_0 = \mathcal{G}$ and $\mathcal{K}_{j+1} = \ker(\mathcal{F}_j \to \mathcal{K}_j)$ ($\mathcal{K}_c \simeq \mathcal{F}_c$), the long exact sequences inject

$$
H^0(W, \mathcal{G}) \hookrightarrow H^1(W, \mathcal{K}_1) \hookrightarrow \cdots \hookrightarrow H^c(W, \mathcal{F}_c) = 0,
$$

contradicting (7). Hence (2) holds for $r \ge s$ as well. $\square$

## 5. Critical Equality and Boundary Regimes

Equation (2) establishes a discrete gap of $1$: among all positive-dimensional integral closed subvarieties of $X$, those with $a(Y, H) = s$ are precisely the finitely many $\mathbf{P}^{s-1} \subset X$.

| Regime | Verification detail |
| :--- | :--- |
| $r = s$ | $c = s - 2 = a_0 - 1$: the last vanishing group remains inside (3); at $t = 0$, $q + 1 \le a_0$; negative-twist induction stops at $A = 1, q = 0$. |
| $r = s - 1$ | $c = s - 1$ exceeds (3); Section 4.1 handles this via curve sections, isolating degree-$1$ planes $\mathbf{P}^{s-1}$. |
| $k = s + 1$ | $\iota = a_0$: even at $c = 0$, the $j = 0$ twist $\iota = a_0$ stays within $t \le a_0$. |
| $s = 2$ | High dimension reduces to $r = 2, c = 0$; nonlinear curves have $\deg Y \ge 2$; exponent $1 + \epsilon > 1$ ensures $\gcd$-sum convergence. |
| Non-normal $Y$ | Differential bundles are used only on smooth $W$ and smooth ambient $X$, never adjunction/duality on $Y$. |

*(See Section 5 of [`paper.pdf`](../paper.pdf) for the audit notes on the alternative $K_W + sH$ minimal model program argument, which the present proof avoids entirely.)*

## 6. From the Fujita Gap to Non-Diagonal Point Bounds

By Theorem C(i) of OpenAI [3] (`OAI.NumberTheory.Vojta.Main.strong_bombieri_lang`, kernel-checked in Lean 4 [10] and specialized to $\mathbf{Q}$ in `WaringPaucity/OAIBridge.lean` [11]), rational points on any positive-dimensional projective geometrically integral variety over $\mathbf{Q}$ of general type are not Zariski dense. Slicing $h$-fold affine cone products $C(Y)^h$ ($2/h < \epsilon$) by $l = h(s-1) + 2 < h(m+1)$ general hyperplanes with a fixed integer matrix $M$ produces families of varieties of general type; applying Abramovich's fibered power theorem [7, 8] and multi-homogeneous scaling on $\{1, \ldots, D+1\}^h$, and summing over $d = \gcd(v_1, \ldots, v_{2s})$ (convergent since $(s-1) + \epsilon \ge 1 + \epsilon > 1$), yields

$$
E_{s,k}(B) \le \#\{v \in \mathbf{Z}^{2s} : 0 < \|v\|_\infty \le B,\ [v] \in U\} \ll_{s,k,\epsilon} B^{s-1+\epsilon}
\tag{9}
$$

directly (see Section 6 of [`paper.pdf`](../paper.pdf) for the complete self-contained proof; alternatively, (9) also follows from Chow–Dietmann [2, v3, §1.5, Theorem 1.6]). With $M = \lfloor B \rfloor$, counting $M(M-1)\cdots(M-s+1)$ distinct $s$-tuples (each with $s!$ permutations) and $O_s(M^{s-1})$ tuples with repeated entries gives $I_{s,k}(B) - E_{s,k}(B) = s! B^s + O_s(B^{s-1})$, completing (1).

## References

1. L. B. Pierce, *On discrete fractional integral operators and mean values of Weyl sums*, Bull. Lond. Math. Soc. **43** (2011), no. 3, 597–612 ([arXiv:1005.4052](https://arxiv.org/abs/1005.4052)), §5.1, eqs. (5.3)–(5.4).
2. S. Chow and R. Dietmann, [*Birch's theorem in fewer variables*](https://hexagonmath.org/2612.01280v3), Hexagon preprint `hexagon:2612.01280v3` (December 2026; v3 revised Dec 21, 2026), p. 2, §1.5 Theorem 1.6, Appendices A–B.
3. OpenAI, [*Vojta's conjecture and strong Bombieri–Lang*](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026) (Dec 11, 2026), Theorem A, Theorem C(i).
4. M. Davidson and T. D. Wooley, [*Bombieri–Lang and the main conjecture for systems of diagonal equations*](https://hexagonmath.org/2612.01303v1), Hexagon preprint `hexagon:2612.01303v1` (Dec 12, 2026), Theorem 1.2 and p. 3.
5. M. Davidson and T. D. Wooley, [*Bombieri–Lang, Hypothesis $K^*$, and Waring's problem*](https://hexagonmath.org/2612.01182v2), Hexagon preprint `hexagon:2612.01182v2` (Dec 11, 2026), §2, Proposition 2.1, Lemmas 2.2–2.3.
6. M. Davidson and T. D. Wooley, [*Fujita invariants of subvarieties of hypersurfaces*](https://hexagonmath.org/2612.02186v2), Hexagon preprint `hexagon:2612.02186v2` (Dec 15, 2026), Lemma 2.1, Proposition 3.1, Lemmas 4.1–4.2, Remark 4.3.
7. D. Abramovich, [*A high fibered power of a family of varieties of general type dominates a variety of general type*](https://arxiv.org/abs/alg-geom/9604024), Invent. Math. **128** (1997), no. 3, 481–494 (`arXiv:alg-geom/9604024`), Theorem 0.1.
8. D. Abramovich, [*Lang maps and Harris's conjecture — a note in search for content*](https://arxiv.org/abs/alg-geom/9512015), preprint (1995), `arXiv:alg-geom/9512015`, Theorem 1.1.
9. A. K. Sengupta, [*Manin's conjecture and the Fujita invariant of finite covers*](https://arxiv.org/abs/1712.07780), Algebra Number Theory **15** (2021), no. 8, 2071–2087 (`arXiv:1712.07780`, Proposition 2.7 in arXiv version).
10. A. V. Sutherland, [*Vojta's conjecture and strong Bombieri–Lang: verification status*](https://math.mit.edu/~drew/vojta/) (Dec 15, 2026).
11. H. Zhou, [*Companion Lean 4 + Mathlib formalization for the Waring paucity conjecture*](https://github.com/skyvegetable666/waring-paucity-lean) (2026).
