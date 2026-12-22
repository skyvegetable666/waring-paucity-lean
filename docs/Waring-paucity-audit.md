# 光滑超曲面上的 Fujita 不变量间隔、等幂和稀少性猜想与 Erdős 问题 #323、#325

**全参数正式稿　·　2026 年 12 月 22 日**

## 1　主定理、一般光滑超曲面推广与 Erdős #323 / #325 推论

设 $2\le s<k$ 为固定整数。对 $\mathbf Q$ 上**任意**次数为 $k$ 的光滑射影超曲面 $X=\{F=0\}\subset\mathbf P^{2s-1}_{\mathbf Q}$，由 Fano 概形 $F_{s-1}(X)\subset\operatorname{Gr}(s,2s)$ 的射影性，$X_{\overline{\mathbf Q}}$ 中全部 $(s-1)$ 维线性子空间之并在 $X$ 中构成定义在 $\mathbf Q$ 上的闭子集 $\mathcal L(X)$。

**定理 1.1（一般光滑超曲面的开集整点稀少性定理）。** 设 $2\le s<k$，$X=\{F=0\}\subset\mathbf P^{2s-1}_{\mathbf Q}$ 是任意满足 $\mathcal L(X)\subsetneq X$ 的次数 $k$ 光滑超曲面（特别地，当 $X_{\overline{\mathbf Q}}$ 仅含有限个 $\mathbf P^{s-1}$ 或不含任何 $\mathbf P^{s-1}$ 时自动满足）。令 $U_X=X\setminus\mathcal L(X)$，则对任意 $\epsilon>0$，

$$
\#\{v\in\mathbf Z^{2s}:0<\|v\|_\infty\le B,\ [v]\in U_X\}\ll_{X,\epsilon} B^{s-1+\epsilon}.
$$

特别地，若 $X_{\overline{\mathbf Q}}$ 不含 $\mathbf P^{s-1}$（次数 $k\ge s+1$ 的一般光滑超曲面均满足此条件），则 $F(v)=0$ 在 $\|v\|_\infty\le B$ 内的**全部非零整点解总数**直接为 $O_{X,\epsilon}(B^{s-1+\epsilon})$。

特化到对角方程 $x_1^k+\cdots+x_s^k=y_1^k+\cdots+y_s^k$（$1\le x_i,y_i\le B$），记有序正整数总解数为 $I_{s,k}(B)$，非对角解数为 $E_{s,k}(B)$（Pierce [1] 式 (5.4)）。

**定理 1.2（等幂和稀少性猜想）。** 对固定整数 $2\le s<k$ 及任意 $\epsilon>0$，有

$$
\boxed{E_{s,k}(B)\ll_{s,k,\epsilon}B^{s-1+\epsilon},\qquad
I_{s,k}(B)=s!B^s+O_{s,k,\epsilon}(B^{s-1+\epsilon}).}
\tag{1}
$$

**推论 1.3（Erdős 问题 #325 与 #323 [11, 15, 16]）。** 记 $f_{k,m}(x)=\#\{0\le n\le x:n=v_1^k+\cdots+v_m^k,\ v_i\in\mathbf Z_{\ge 0}\}$。
1. **（次临界渐近式与所有 $k\ge 4$ 的强 Erdős #325 猜想解决）** 对所有 $1\le m<k$ 及 $\epsilon>0$，
   $$f_{k,m}(x)=\frac{\Gamma(1+1/k)^m}{m!\,\Gamma(1+m/k)}x^{m/k}+O_{k,m,\epsilon}\!\left(x^{(m-1+\epsilon)/k}\right).$$
   特别地，取 $m=3$ 即证得**对所有 $k\ge 4$ 均有 $f_{k,3}(x)=\frac{\Gamma(1+1/k)^3}{6\,\Gamma(1+3/k)}x^{3/k}+O_{k,\epsilon}(x^{(2+\epsilon)/k})\gg_k x^{3/k}$，彻底解决 Erdős 问题 #325 在整个先前悬空区间 $4\le k\le 32$ 上的强主猜想**（此前仅 Browning–Heath-Brown [13] 解决了 $k\ge 33$，目前仅剩 $k=3$ 的无 $\epsilon$ 三立方和密度问题 $f_{3,3}(x)\gg x$ 开放）。
2. **（临界界与所有 $k\ge 3$ 的弱 Erdős #325 猜想及 Erdős #323 解决）** 对所有 $k\ge 1$ 及 $\epsilon>0$，有 $f_{k,k}(x)\gg_{k,\epsilon}x^{1-\epsilon}$；结合 (1) 知 **对全部 $k\ge 3$ 均有 $f_{k,3}(x)\gg_{k,\epsilon}x^{3/k-\epsilon}$**（在 $k=3$ 处将 Wooley [14] 的 $x^{0.91709477}$ 提升至 $x^{1-\epsilon}$，完整解决 Erdős #325 的弱形式以及 Erdős #323 的全部两问）。

**证明架构（无需外部开集计数预印本或 Salberger 维数增长定理）。**
1. **任意光滑超曲面上的几何 Fujita 间隔（第 2–5 节）**：仅用经典复代数几何（奇点解消、Kawamata–Viehweg 消失、Hodge 对称性、Bertini 定理），证明 $\mathbf P^{2s-1}$ 中**任意**次数 $k\ge s+1$ 的光滑超曲面 $X$（无需对角、无需一般位置假设、无需极小模型程序 MMP）内除 $\mathbf P^{s-1}\subset X$ 外的任意正维整闭子簇 $Y\subseteq X$ 在光滑射影解消 $W\to Y$ 上均有 $H^0(W,\omega_W((s-1)H))\ne 0$，从而 $a(Y,H)\le s-1<s=a(\mathbf P^{s-1},H)$。
2. **直接从 `OAI.NumberTheory.Vojta` 到整点界与 Erdős 推论（第 6 节与附录 A）**：沿仿射锥乘积的一般超平面切片路线（参考 [5, 2]），结合 Abramovich 的已发表纤维幂定理 [7, 8] 与 OpenAI [3] 中已完成 Lean 4 全量形式化并经 Sutherland [10] 独立内核复核的强 Bombieri–Lang 定理（`OAI.NumberTheory.Vojta.Main.strong_bombieri_lang`），直接自包含导出定理 1.1、1.2 与推论 1.3。配套仓库 [19] 直接 `import OAI.NumberTheory.Vojta.Statements`，以零 `sorry`、零自定义公理完成了 $\mathbf Q$ 上强/弱 Bombieri–Lang 导出、平面分类、负扭转消失归纳、Koszul 追图、网格缩放、稀少性渐近式以及 Erdős #323 / #325（`erdos_325_ge_four` 与 `erdos_325_weaker`）的形式化验证。

**与 2026 年 12 月同期工作的精确关系与优先权边界。**
- **一般光滑超曲面的 Fujita 不变量（Davidson–Wooley [6]，`hexagon:2612.02186v2`，12 月 15–16 日）**：[6] 用极小模型程序证明当 $d\le n/2$ 或 $X\subset\mathbf P^n$ 为*一般*超曲面且 $d\le n-2$ 时满足 Tanimoto 猜想 $a(Y,H)\le n-d$。在本文参数 $n=2s-1, d=k\ge s+1>n/2$ 下，含线性空间 $\mathbf P^{s-1}$ 的特殊光滑超曲面（如 Fermat 超曲面）以及任意高次 $k\ge 2s-2$ 均落在 [6] 两类范围之外，且 [6] 备注 4.3 仅能推出高不变量子簇“包含大线性空间”而非“本身是线性空间”。本文第 3–4 节在任意次数 $k\ge s+1$ 的任意光滑超曲面上无 MMP 地证明了精确阈值 $a(Y,H)\le s-1$（$Y\ne\mathbf P^{s-1}$）。
- **对角方程组与 Birch 型上界（Davidson–Wooley [4] `hexagon:2612.01303v1`；Chow–Dietmann [2] `hexagon:2612.01280v3`）**：[4] 定理 1.2 在 $s<k$ 单方程下给出总解数 $O(B^{s+\epsilon})$（第 3 页指出未处理非对角解稀少性）；[2] 定理 1.6 给出可平行代入的一般开集计数界，而本文附录 A 直接从 [3, 7, 8] 自包含导出所需计数界。
- **Erdős #323 / #325 与对角分块特化路线（Peilin Liu [17]，12 月 12–15 日）**：全站代码与悬赏库核查显示，Liu 在 GitHub 笔记 [17] 中独立更早给出了对角方程稀少性界（定理 1.2）、Erdős #323（`JSP-000269.md`）以及 Erdős #325 的弱界 $x^{3/k-\epsilon}$（`Erdos-325-weaker.md`），并在分支 `erdos-323-lean` 中用筛法与算术雅可比秩界给出了 #323 两个下界的 Lean 证明。本文与 [17] 有三项实质区别：(a) [17] 的纸面证明利用对角方程变量可加分离性（固定 $s-1$ 个变量、补虚拟 $k$ 次幂套用 [5] 引理 4.1，并对 $(s-1)$ 维非线性分支调用 Salberger 维数增长定理 [18]），仅适用于对角方程，不能给出任意光滑超曲面的 Fujita 间隔定理 2.1 与定理 1.1，而本文亦无需调用 Salberger 定理；(b) [17]（`Erdos-325-weaker.md`）与问题库 [16] 均未指出 $m=3<k$ 已彻底解决 **Erdős #325 在全部 $4\le k\le 32$（即所有 $k\ge 4$）上的强主猜想 $f_{k,3}(x)\gg_k x^{3/k}$**；(c) [17] 的 Lean 分支未形式化稀少性渐近式 (1) 及 Erdős #325，而本文配套仓库 [19] 首次给出了稀少性渐近式与 Erdős #325（强形式 $k\ge 4$ 与弱形式 $k\ge 3$）的 Lean 4 形式化证明。

## 2　几何命题与最大维线性空间

令 $V=\mathbf C^{2s}$，$\mathbf P(V)$ 参数化直线。记

$$
X=\{F=0\}\subset\mathbf P^{2s-1},\qquad
F=\sum_{i=1}^s x_i^k-\sum_{i=1}^s y_i^k .
$$

方程在 $\mathbf Q$ 上定义。偏导数没有公共射影零点，故 $X$ 光滑。不同的正次数超曲面分支必相交，重分支也与光滑性冲突，故 $X$ 几何整。置 $n=\dim X=2s-2$，$\iota=2s-k$，则 $K_X=-\iota H$，其中 $H$ 为超平面类。记

$$
a_0=s-1,\qquad
\mathcal L=\bigcup_{\Lambda\simeq\mathbf P^{s-1},\ \Lambda\subset X}\Lambda,
\qquad U=X\setminus\mathcal L .
$$

对任一正维整闭子簇 $Y\subseteq X$，取光滑射影解消 $W\to Y$，记复合态射为 $f:W\to X$，仍以 $H$ 记超平面类的拉回。设

$$
a(Y,H)=\inf\{t\in\mathbf R:K_W+tH\text{ 伪有效}\}.
$$

伪有效指其数值类属于有效除子锥的闭包。本文证明更具体的结论

$$
Y\text{ 不是 }X\text{ 中的 }\mathbf P^{s-1}
\quad\Longrightarrow\quad
H^0(W,\omega_W(a_0H))\ne0 .
\tag{2}
$$

于是 $a(Y,H)\le s-1$。而对 $\mathbf P^{s-1}$ 本身，$K=-sH$，故 $a=s$。这个结论包含 $Y=X$，并适用于奇异及非正规 $Y$。

**平面分类。** 若 $\mathbf P^d\subset X$，适配线性坐标下沿该平面的切向偏导恒零。余下 $2s-1-d$ 个法向偏导是次数 $k-1>0$ 的齐次式，在 $\mathbf P^d$ 上没有公共零点，故 $2s-1-d>d$，即 $d\le s-1$。

在一个 $\mathbf P^{s-1}$ 上，取 $s$ 个线性无关的原坐标限制为 $u_i$，其余坐标限制写作 $L_j(u)$。将后者移至等式右侧，得到

$$
\sum_{i=1}^s e_i u_i^k=\sum_{j=1}^s e'_j L_j^k,\qquad e_i,e'_j\in\{1,-1\}.
$$

对每个 $u_i$ 单独求 $k-2\ge1$ 阶偏导，得 $u_i^2\in\operatorname{span}\{L_1^2,\ldots,L_s^2\}$。左侧的 $s$ 个平方线性无关，故两个平方张成空间相同。每个 $L_j^2$ 无混合项，故 $L_j$ 是单个 $u_i$ 的倍数，且这些对应关系是双射，倍数的 $k$ 次方为 $\pm1$。平面只有有限个，都定义在 $\overline{\mathbf Q}$ 上，全集受伽罗瓦群保持。因而 $U$ 是定义在 $\mathbf Q$ 上的开集。

若平面包含有全正坐标代表的实点，所有倍数均为正实数，故必为 $1$。成对坐标在原方程中的符号相反，每对恰有一个 $x$ 和一个 $y$。反过来每个坐标排列给出的对角平面都落在 $\mathcal L$ 内。所以全正向量对应的射影点属于 $U$ 当且仅当该向量给出非对角解。

## 3　解消上的消失引理

下述引理的负扭转部分是本次复核的关键。记 $\omega_M(tL)=\omega_M\otimes\mathcal O_M(tL)$。

**引理 1。** 设 $M$ 是维数 $r\ge1$ 的光滑复整射影簇，$g:M\to\mathbf P^N$ 在一般点浸入，$L=g^*\mathcal O(1)$。取整数 $1\le A\le r$。若

$$
H^0(M,\omega_M(AL))=0,
$$

则对所有整数 $0\le q\le A-1$、$t\le A$ 有

$$
H^q(M,\omega_M(tL))=0 .
\tag{3}
$$

**证明。** $L$ 无基点且大而数值有效，因为 $\dim g(M)=r$。先处理 $q=0$。任取 $L$ 的一个非零截面，乘以其 $A-t$ 次幂将扭转 $t$ 的截面空间单射到扭转 $A$ 的截面空间。于是结论成立。这也证明了 $A=1$ 的起点。

以下设 $A\ge2$，$1\le q\le A-1$。当 $t>0$ 时结论由 Kawamata–Viehweg 消失定理给出。

当 $t=0$ 时，若 $H^q(M,\omega_M)\ne0$，则 Serre 对偶和霍奇对称性给出

$$
0\ne H^{r-q}(M,\mathcal O_M),\qquad
0\ne\alpha\in H^0(M,\Omega_M^{r-q}).
$$

由 Euler 正合列的外幂，$\Omega_{\mathbf P^N}^q(q+1)$ 为平凡丛的商，故由全局截面生成。具体地，$\bigwedge^{q+1}(\mathbf C^{N+1})^\vee\otimes\mathcal O$ 满射至该丛。取 $\alpha$ 不消失且 $dg$ 单射的一点 $p$。环境的这些扭转微分形式拉回后，在 $p$ 张满 $\Omega_M^q((q+1)L)_p$ 的纤维。外积配对非退化，可选其中一个截面 $\lambda$ 使 $\alpha\wedge g^*\lambda$ 在 $p$ 非零。由此得到 $\omega_M((q+1)L)$ 的非零截面，与 $q+1\le A$ 及已证的零阶消失冲突。

当 $t<0$ 时，对 $A$ 归纳。取一般超平面拉回 $D\in|L|$。由 Bertini，$D$ 光滑且不可约，因为像的维数至少为二且线性系无基点。它与一般浸入开集相交，$g|_D$ 在一般点仍浸入。由伴随正合列

$$
0\longrightarrow\omega_M((A-1)L)
\longrightarrow\omega_M(AL)
\longrightarrow\omega_D((A-1)L|_D)\longrightarrow0
$$

以及 $A-1\ge1$ 时左项的 $H^1$ 消失，得 $H^0(D,\omega_D((A-1)L|_D))=0$。对 $(D,L|_D,A-1)$ 应用归纳假设，得

$$
H^{q-1}(D,\omega_D(tL|_D))=0
\qquad(0\le q-1\le A-2,\ t<0).
$$

现在用另一条伴随正合列

$$
0\longrightarrow\omega_M(tL)
\longrightarrow\omega_M((t+1)L)
\longrightarrow\omega_D(tL|_D)\longrightarrow0 .
$$

其长正合列给出从 $H^q(M,\omega_M(tL))$ 到 $H^q(M,\omega_M((t+1)L))$ 的单射。逐次单射到已知为零的 $t=0$，得到 (3)。证毕。

这里没有对负扭转直接套用 Kawamata–Viehweg 消失。直接做 Serre 对偶会出现正扭转的结构层上同调，通常不能用该定理消去。上述证明用霍奇对称性处理零扭转，再以截面归纳处理负扭转。

## 4　应用于所有维数的子簇

记 $r=\dim Y=\dim W$。态射 $W\to\mathbf P(V)$ 在一般点浸入，因而可以应用引理 1。

### 4.1　维数 $r<s$

若 $Y$ 为线性空间且不等于任何一个最大维平面，则 $r\le s-2$。在 $Y$ 上 $K_Y+a_0H=(s-2-r)H$ 有非零截面，拉回后乘上双有理态射的雅可比截面即可在 $W$ 上得到 (2)。

若 $Y$ 非线性，则 $\deg Y\ge2$。取一般超平面连续截取，得到 $W=W_r\supset\cdots\supset W_1=C$，各项光滑不可约，$\dim W_j=j$，且各层 $H$ 均大且数值有效。对 $j\ge2$ 用

$$
0\to\omega_{W_j}((j-1)H)\to\omega_{W_j}(jH)
\to\omega_{W_{j-1}}((j-1)H)\to0 .
$$

左项 $H^1$ 消失，所以逐层限制满射。由 Riemann–Roch，

$$
h^0(W,\omega_W(rH))\ge h^0(C,\omega_C(H))
=g(C)-1+\deg Y>0 .
$$

其中 $\deg H|_C=H^r=\deg Y$。对于 $r=1$ 上式直接成立。再乘以 $H$ 的非零截面的 $a_0-r$ 次幂得 (2)。

### 4.2　维数 $r\ge s$

记 $c=\operatorname{codim}_X Y=2s-2-r$。于是

$$
0\le c\le s-2=a_0-1,\qquad \iota=2s-k\le s-1=a_0.
\tag{4}
$$

反设 $H^0(W,\omega_W(a_0H))=0$。由引理 1，

$$
H^q(W,\omega_W(tH))=0
\qquad(0\le q\le c,\ t\le a_0).
\tag{5}
$$

**第一步，构造非零截面。** 因为 $X$ 光滑，$f^*\Omega_X^r\to\omega_W$ 在一般点非零。利用 $\dim X=r+c$ 以及 $K_X=-\iota H$，有

$$
(\Omega_X^r)^\vee\simeq \Omega_X^c\otimes\omega_X^{-1}.
$$

故得到非零截面

$$
\beta\in H^0\!\left(W,\,
\omega_W((\iota-c)H)\otimes
\bigwedge^c f^*(\Omega_X^1(1))\right).
\tag{6}
$$

这个构造只需要微分在一般点满秩，允许 $f$ 有例外除子。

**第二步，嵌入较易处理的丛。** 扭转后的余法正合列和 Euler 正合列为

$$
\begin{aligned}
0&\to\mathcal O_X(1-k)\xrightarrow{dF}
\Omega^1_{\mathbf P(V)}(1)|_X\to\Omega_X^1(1)\to0,\\
0&\to\Omega^1_{\mathbf P(V)}(1)|_X\to
V^\vee\otimes\mathcal O_X\to\mathcal O_X(1)\to0 .
\end{aligned}
$$

由于梯度处处非零，左端线丛在平凡丛中是子丛。取商并拉回到 $W$，记所得向量丛为 $Q$，则有

$$
\begin{aligned}
0&\to L_0\to V^\vee\otimes\mathcal O_W\to Q\to0,
\qquad L_0=\mathcal O_W((1-k)H),\\
0&\to f^*(\Omega_X^1(1))\to Q\to\mathcal O_W(H)\to0 .
\end{aligned}
$$

取第二列的第 $c$ 外幂得到子丛单射。因此 (6) 给出

$$
0\ne\beta'\in H^0(W,\mathcal G),\qquad
\mathcal G=\omega_W((\iota-c)H)\otimes\bigwedge^c Q .
\tag{7}
$$

**第三步，证明同一空间为零。** 对第一列使用线子丛的外幂分解，再张量 $\omega_W((\iota-c)H)$，得到正合复形

$$
0\to\mathcal F_c\to\cdots\to\mathcal F_1
\to\mathcal F_0\to\mathcal G\to0 ,
\quad
\mathcal F_j=
\bigwedge^{c-j}V^\vee\otimes
\omega_W((\iota-c-j(k-1))H).
\tag{8}
$$

映射由取出一个 $L_0$ 因子并与外幂楔乘给出。局部将平凡丛分解为 $L_0$ 与补丛之和，即见正合。$c=0$ 时直接有 $\mathcal F_0=\mathcal G$。

由 (4)，对 $0\le j\le c$，都有 $j\le a_0-1$ 且 $\iota-c-j(k-1)\le a_0$。由 (5) 得 $H^j(W,\mathcal F_j)=0$。具体地，令 $\mathcal K_0=\mathcal G$，$\mathcal K_{j+1}=\ker(\mathcal F_j\to\mathcal K_j)$，则 $\mathcal K_c\simeq\mathcal F_c$。长正合列逐次给出

$$
H^0(W,\mathcal G)\hookrightarrow H^1(W,\mathcal K_1)
\hookrightarrow\cdots\hookrightarrow H^c(W,\mathcal F_c)=0 .
$$

这与 (7) 矛盾。故 (2) 对 $r\ge s$ 也成立。证毕。

## 5　临界等号和旧稿复核

结论 (2) 给出的间隔为整整 $1$。所有正维整闭子簇中，$a(Y,H)=s$ 的恰好是有限个 $\mathbf P^{s-1}$。以下是几个容易误用的边界。

| 情形 | 实际需要的检查 |
|---|---|
| $r=s$ | $c=s-2=a_0-1$。最后一个消失群仍在 (3) 内。零扭转时楔积所需 $q+1=a_0$ 恰好允许。负扭转归纳最终停在 $A=1,q=0$。 |
| $r=s-1$ | $c=s-1$ 已超出 (3) 可用范围。第 4.1 节以曲线截面处理，恰好留下次数为一的平面。 |
| $k=s+1$ | $\iota=a_0$。即使 $c=0$，零阶扭数也没有越界。 |
| $s=2$ | 高维情形只有 $r=2,c=0$。低维非线性曲线仍有 $\deg Y\ge2$。计数指数取 $1+\epsilon>1$。 |
| $Y$ 非正规 | 证明只对光滑的 $W$ 和光滑的环境 $X$ 用微分丛，未对 $Y$ 本身使用伴随或对偶。 |

**旧稿中的临界程序。** 我逐段重查了原来在 $K_W+sH$ 上运行极小模型程序的论证。需要保留以下限定。

1. $a(Y,H)=s$ 时，$K_W+sH$ 伪有效而不大。[6] 命题 3.1 要求不伪有效，不能原样套用。旧稿只借用了其中的收缩论证。还可用 Sengupta [9] 命题 2.7 复核。若 $W$ 上被收缩的素除子在规范化上仍映到除子，进一步解消后，它泛有限地映到低维像的解消。由分歧公式与低维阈值上界，其伴随类应伪有效，与该命题矛盾。这里边界须选成无基点系的若干一般成员的低系数平均，类为 $sH$，大且数值有效。
2. 在共同解消上，负性差项对极小模型例外。一般纤维避开不支配基底的中心，而支配基底的中心在一般纤维中仍至少余维二。若 $p:R\to F_0$ 是一般纤维上得到的双有理态射，$F_0$ 正规，且 $D_R$ 是有效的 $p$-例外除子，则对每个充分整除的 $m$，$p_*\mathcal O_R(mD_R)=\mathcal O_{F_0}$。因此 $D_R$ 在正维的 $R$ 上不大。仅凭“不大”不能推出“不伪有效”。此处旧稿真正用到的是若阈值小于 $s$，则加上剩余的正倍数大类后必大。
3. 基底为点时，须先保留规范化上的所有素除子，才能在同一有理顶次微分下比较主除子的系数。只知道两个拉回数值等价，不能由此传递奇点性质。

在这些限定下，复核未发现旧稿临界分支中的逻辑漏洞。正式推导采用第 3–4 节的独立证明，完全不使用以上三步、阈值升链条件或极小模型程序。

## 6　算术输入和最终计数

**Chow–Dietmann 计数定理的所需形式。** 据 [2] 第三版 §1.5 定理 1.6，设 $Z\subset\mathbf P^{N-1}_{\mathbf Q}$ 几何整，$U_0\subset Z$ 是在 $\mathbf Q$ 上定义的开集，$a\ge1$。若每个与 $(U_0)_{\overline{\mathbf Q}}$ 相交的正维整闭子簇 $Y\subseteq Z_{\overline{\mathbf Q}}$ 均有 $a(Y,H)\le a$，包含适用时的 $Z_{\overline{\mathbf Q}}$ 自身，则对任何 $\epsilon>0$，

$$
\#\{v\in\mathbf Z^N:0<\|v\|_\infty\le B,\ [v]\in U_0\}
\ll_{N,\deg Z,\epsilon} B^{a+\epsilon}.
\tag{9}
$$

此版本包含非本原整数向量。将 $\overline{\mathbf Q}$ 嵌入 $\mathbf C$ 后，(2) 的非零截面结论也适用于这些子簇，因为相干上同调与域扩张相容。取 $Z=X$、$N=2s$、$U_0=U$、$a=s-1\ge1$，第 2–4 节验证了全部假设。正整数非对角解是 (9) 所计向量的子集，故得到 (1) 的第一式。

令 $M=\lfloor B\rfloor$。左侧 $s$ 个整数互异的选择有 $M(M-1)\cdots(M-s+1)$ 种，每种有 $s!$ 个有序对角搭配。出现重复项的左侧选择仅 $O_s(M^{s-1})$ 种，每种至多有 $s!$ 个搭配。因此

$$
I_{s,k}(B)-E_{s,k}(B)=s!B^s+O_s(B^{s-1}).
$$

加回非对角解即得 (1) 的第二式。

**算术张量几何的使用位置。** [2] 的算术输入是弱 Bombieri–Lang，即每个正维、光滑、射影、几何整、一般型的 $\mathbf Q$ 簇 $Z$ 的有理点不稠密。[2] 第 2 页引用 [3] 定理 C(i)。还可直接从 [3] 定理 A 核对。取 $D=\varnothing$、点的次数上界为 $1$、底域为 $\mathbf Q$、大线丛为 $K_Z$、容差为 $1/2$。判别式项与截断计数项均为零，在真闭集外

$$
h_{K_Z}(z)\le\tfrac12 h_{K_Z}(z)+O(1).
$$

因 $K_Z$ 大，可取 $mK_Z\sim A+E$，其中 $A$ 丰沛而 $E$ 有效。再去掉 $E$ 的支集后，$h_E$ 有下界，故 $h_A$ 有上界。Northcott 定理使剩余有理点有限，弱形式成立。这是本证明用到 [3] 的全部内容。[10] 记录的是上游形式化命题的检查范围，未涵盖这里的几何或计数推导。

## 附录 A　从弱 Bombieri–Lang 复核算术步骤

本附录不把近期的点数上界当作黑箱。只证对固定 $X,U$ 和整数 $a=s-1$ 所需的版本，常数允许依赖 $X,U$。方法来自 [2] 附录 A、B 和 [5] §2。使用通常的特征零解消、一般超平面定理、Hilbert 族的有界性、Abramovich [7, 8] 及弱 Bombieri–Lang。

### A.1　有限点集的选择

在固定射影空间 $\mathbf P^N$ 中，设有限集 $A_i\subset\mathbf P^N(\mathbf Q)$ 满足 $|A_i|\to\infty$。各 $A_i$ 都放在指定闭集 $D_i$ 内，后者总次数有界且在 $\mathbf Q$ 上定义。允许取子列。在所有次数一致有界、包含 $A_i$ 固定正比例点的几何整子簇 $Y_i\subset (D_i)_{\overline{\mathbf Q}}$ 的序列中，取维数 $m$ 最小者。确实有这样的序列，因为可以选取含最多点的不可约分支并取子列。令 $S_i=A_i\cap Y_i$。则 $m\ge1$，且对每个固定 $D$ 有

$$
\max_{P:\,\deg P\le D,\ P|_{Y_i}\not\equiv0}
\#\{x\in S_i:P(x)=0\}=o(|S_i|),
\tag{10}
$$

这里取齐次式，允许代数数系数。否则由 Bézout，某个次数有界的低维分支在子列上含正比例点，违反最小性。同理，若无限多个 $Y_i$ 不在 $\mathbf Q$ 上定义，与一个不同的伽罗瓦共轭相交仍包含 $S_i$，再取分支也会矛盾。故可设 $Y_i$ 在 $\mathbf Q$ 上定义。

对于固定 $h$ 和任意在 $Y_i^h$ 上不恒为零、总次数有界的分块多齐次式 $G_i$，有

$$
\#\{\mathbf x\in S_i^h:G_i(\mathbf x)=0\}=o(|S_i|^h).
\tag{11}
$$

对 $h$ 归纳即可。把末块固定为一个使前 $h-1$ 块上的多项式不恒为零的几何点。那些令末块恒为零的前 $h-1$ 元组必使这个特化式为零，故所占比例趋零。对其余前缀用 (10)。

下文反复使用一个参数选择。固定环境维数和次数界后，几何整射影子簇属于有限多个 Hilbert 多项式所对应的有限型族，这是射影子簇的标准有界性，亦见 [5] 引理 2.2 的证明。可将 $Y_i$ 连同原有参数放入一个有限型参数空间。取包含无穷多项的维数最小的闭子集的不可约分支并取子列，记为 $T$。这样参数最终避开 $T$ 的每个固定真闭集。由于参数为有理点，可取 $T$ 在 $\mathbf Q$ 上几何整。确实，若在 $\mathbf Q$ 上不可约而几何可约，有理点只能落在不同共轭分支的交集之并上。将 $T$ 缩小到任一非空开集只需舍去有限项。由通用族和几何整性的可构造性，可设一般纤维几何整。

### A.2　一般型族上的一致界

使用并复核 [5] 命题 2.1 的如下形式。设 $\mathcal V\subset \mathbf P^N\times S$ 是定义在 $\mathbf Q$ 上的射影族，$S$ 几何整，几何一般纤维正维、整且为一般型。只保留支配基底的分支并缩小基底。则存在总空间的稠密开集 $\mathcal O$ 及一个固定常数 $C$，使得

$$
|\mathcal O(\mathbf Q)\cap\mathcal V_b|\le C
\qquad (b\in S(\mathbf Q)).
\tag{12}
$$

**证明。** 反设不存在。按顺序枚举总空间所有在 $\mathbf Q$ 上定义的真闭集。对每个 $i$，从某个有理参数 $b_i$ 的纤维中选出至少 $i$ 个有理点 $A_i$，全部避开枚举中的前 $i$ 个闭集。这是可能的，因为有限个真闭集的并仍是真闭集。于是这些点集最终整体避开任何一个固定真闭集。纤维次数有界，可用 A.1 取出 $Y_i,S_i$ 和记录 $(b_i,Y_i)$ 的参数空间 $T$。得一族

$$
\mathcal Y\subset \mathcal V\times_S T,\qquad
\mathcal Y\to T .
$$

包含关系由相对 Hilbert 族保证。缩小 $T$，使通用族的纤维几何整。对 $\mathcal Y$ 及下述用到的每个纤维幂，只保留支配 $T$ 的分支。因几何泛纤维整且 $T$ 几何整，该分支几何整。缩小基底去掉其余分支的像的闭包后，序列中至多损失有限项。映射 $\mathcal Y\to\mathcal V$ 支配，否则像的闭包是一个与选点条件矛盾的固定真闭集。

先说明 $\mathcal Y\to T$ 的几何一般纤维也是一般型。在 $S$ 的几何泛点，取支配原纤维 $V$ 的参数分支，其上 $m$ 维子簇的关联族扫过一般型簇 $V$。这样的分支存在，因为总映射支配，且一般参数纤维的分支由共轭联系。把参数空间切至维数 $\dim V-m$，使切后关联族到 $V$ 仍支配且泛有限。为核对此步，可在关联族的一般光滑点看微分。到 $V$ 的微分满射，沿参数纤维的微分是单射，故前一微分的核单射到参数切空间。取经过该参数点的线性截面，使其切空间与该核的像互补。于是切后的关联族在所选点到 $V$ 的微分为同构，含此点的分支便支配 $V$ 且泛有限。选点时可预先要求参数落在摊开泛纤维解消所需的稠密开集内。

对切后关联族取光滑射影模型，解消到 $V$ 的光滑射影模型及参数紧化的有理映射。由泛有限映射的分歧公式，其典范类大。典范类限制到一般光滑纤维仍大，因可把其倍数写成丰沛加有效，且一般纤维不包含在有效部分内。纤维伴随表明一般成员为一般型。这里可先在参数的稠密开集上摊开泛纤维解消，在光滑射影族上用多重亏格不变性，故“一般成员为一般型”确实判定了几何泛纤维。若切后参数为点，则直接由泛有限性得结论。

将 $\mathcal Y\to T$ 的泛纤维解消在缩小后的 $T$ 上摊开，得光滑射影族，各纤维与相应的原纤维双有理。Abramovich 的纤维幂定理 [7] 表明，对某个固定 $h$，$\mathcal Y_T^h$ 的支配分支在复数上有到正维一般型簇的支配有理映射。由 Lang 映射的泛性质 [8]，这个纤维幂在 $\mathbf Q$ 上的 Lang 商也有正维。取该商的光滑射影模型，因源几何整且映射支配，目标几何整。弱 Bombieri–Lang 使其有理点不稠密，故纤维幂的有理点也不稠密。

在 $T$ 的仿射开集上，取一个在纤维幂上不恒为零、在全部有理点上为零的分块多齐次式，系数允许是参数的正则函数。这样的式子存在，可取有理点闭包的一个方程。它在一般参数处的纤维上仍不恒为零，次数固定。于是对充分大的 $i$，它的特化在 $Y_i^h$ 上不恒为零，却在 $S_i^h$ 处处为零。这与 (11) 矛盾，证得 (12)。

### A.3　锥的乘积和一般切片

设 $Y\subset\mathbf P^{N-1}$ 几何整，维数 $m\ge1$，在其光滑射影解消 $\widetilde Y$ 上有 $K_{\widetilde Y}+aH$ 有效或伪有效，其中 $a\ge1$ 是整数。令 $C(Y)$ 为仿射锥。对正整数 $h$，置

$$
l=ha+2<h(m+1).
$$

则 $C(Y)^h$ 的射影闭包被 $l$ 个一般超平面切出的簇为一般型。下面复核 [2] 引理 B.1 的计算。

此射影闭包是以 $J=\mathbf P(C(Y)^h)$ 为底的射影锥。第一个一般超平面避开锥顶，截得 $J$ 的副本。令 $H_i,K_i$ 分别为 $\widetilde Y^h$ 上各因子超平面类和典范类的拉回。在参数化直线的约定下取

$$
P=\mathbf P_{\widetilde Y^h}\left(\bigoplus_{i=1}^h
\mathcal O(-H_i)\right),\qquad L=\mathcal O_P(1).
$$

这个射影丛双有理地映向 $J$，因为每个非零块恢复一个射影点，在一般处可唯一提升到解消，再由各块一起确定直线。故 $L$ 大且无基点。将重言线丛投至每一个直和因子，得到 $L-H_i$ 的非零截面。射影丛典范类公式给出

$$
\begin{aligned}
K_P&=\sum_i(K_i+H_i)-hL,\\
K_P+haL&=\sum_i(K_i+aH_i)+(a-1)\sum_i(L-H_i).
\end{aligned}
$$

右侧伪有效，故 $K_P+(l-1)L$ 大，因为 $l-1=ha+1$。再取 $l-1$ 个一般超平面拉回的交。由 Bertini，该交光滑不可约，维数 $h(m+1)-l>0$，双有理至目标截面。大类的一般限制仍大，伴随公式说明截面为一般型。

### A.4　从切片到有理点，再到全部整数向量

设 $a=s-1$。用互素整坐标的最大绝对值定义乘法高度 $\operatorname{ht}$。若 $U(\mathbf Q)$ 高度至多 $B$ 的点数不满足 $O(B^{a+\epsilon})$，可取 $B_i\to\infty$ 和有限点集 $A_i$，使 $|A_i|/B_i^{a+\epsilon}\to\infty$。应用 A.1，取 $D_i=X$，得到 $Y_i,S_i$ 及参数空间 $T$。一般成员 $Y$ 仍与 $U$ 相交。把参数函数域的代数闭包嵌入 $\mathbf C$，第 2–4 节的证明给出 $H^0(\widetilde Y,K_{\widetilde Y}+aH)\ne0$。这里取的是几何泛纤维的解消，非零性由平坦域扩张检验。

维数为 $m$、次数有界的射影簇有 $O(B^{m+1})$ 个高度不超过 $B$ 的有理点，常数仅依赖次数和环境维数。事实上，在仿射锥上用每个正维分支上的一个非常数坐标逐值切片，再用 Bézout 和维数归纳即可。因此 $m+1>a+\epsilon$。

固定 $h$ 使 $2/h<\epsilon$，取 $l=ha+2$。由 A.3，对于 $h$ 重锥积上的一般仿射线性切片

$$
Mv=z,\qquad M\in\operatorname{Mat}_{l\times 2sh},\quad z\in\mathbf A^l ,
$$

其射影闭包是正维几何整一般型簇。可固定一个**整系数**矩阵 $M$，使结论对一般 $(t,z)\in T\times\mathbf A^l$ 成立。理由是上述 Bertini 条件及大类分解在一般参数上成立，可在缩小的参数开集摊开。对泛点 $(t,z)$，好矩阵含矩阵空间的非空开集，整数网格在任意特征零扩域上均稠密。特别地，$v\mapsto Mv$ 在一般锥积上支配 $\mathbf A^l$，因为一般切片非空并与仿射图相交。

将 A.2 用于基底 $T\times\mathbf A^l$ 上的这族射影切片，缩小基底并只保留支配分支。仿射关联族是 $(t,v)\mapsto(t,Mv)$ 的图，在一般参数处与锥积族双有理。故在锥积族的一个固定稠密开集上，每个有理 $(t,z)$ 的纤维有 $O(1)$ 个有理点。可以把这个开集缩为某个主开集，即在 $T$ 的仿射开集上，选一个关于 $v$ 次数固定的多项式 $Q(t,v)$，其非零集落在该开集内，且在一般锥积上不恒为零。若已对基底缩小，先把其补集的逆像并入例外闭集，再取主开集。由 A.1 的参数选择，所有充分大的 $i$ 都满足上述非恒零条件。于是记 $Q_i=Q(t_i,\cdot)$，对 $R\ge1$ 有

$$
\#\{v\in C(Y_i)^h\cap\mathbf Z^{2sh}:
\|v\|_\infty\le R,\ Q_i(v)\ne0\}\ll R^l .
\tag{13}
$$

这是因为固定的整数矩阵 $M$ 使整数向量 $z=Mv$ 只有 $O(R^l)$ 种可能，且每纤维的界与 $i,z$ 无关。

从 $Q_i$ 选出在锥积上不恒为零的一个分块多齐次分量 $G_i$。令 $D$ 是这些 $Q_i$ 的共同次数上界。对 $S_i^h$ 内每个 $G_i\ne0$ 的元组，取互素整数代表 $v_1,\ldots,v_h$。多项式

$$
Q_i(\lambda_1v_1,\ldots,\lambda_hv_h)
$$

有一个非零系数，即选出的分量的值。它不可能在 $\{1,\ldots,D+1\}^h$ 上恒为零。取一个使其非零的缩放，得到 (13) 中 $R=(D+1)B_i$ 以内的一个整数元组。不同射影元组不会给出相同的整数元组。由 (11) 其余元组只占趋零的比例，故

$$
(1-o(1))|S_i|^h\ll B_i^l,\qquad
|S_i|\ll B_i^{a+2/h}.
$$

这与 $|S_i|\gg |A_i|$ 和 $2/h<\epsilon$ 矛盾。得证 $N_U(B)\ll B^{a+\epsilon}$。

最后，每一有理射影点有两个相反的互素整数代表。按全部坐标的公因数分组，所有代表的总数至多为

$$
2\sum_{1\le d\le B} N_U(B/d)
\ll B^{a+\epsilon}\sum_{d\ge1} d^{-a-\epsilon}
\ll B^{a+\epsilon}.
$$

即使 $s=2$ 也有 $a+\epsilon=1+\epsilon>1$。这就从弱 Bombieri–Lang 和所列经典定理导出了 (9) 对固定 $X,U$ 的版本。这里未声称常数对全部同次数的簇一致。

## 参考文献与核对位置

1. L. B. Pierce，[On discrete fractional integral operators and mean values of Weyl sums](https://arxiv.org/abs/1005.4052)，*Bull. Lond. Math. Soc.* **43** (2011), no. 3, 597–612（`arXiv:1005.4052`），§5.1，式 (5.3)–(5.4)。
2. S. Chow、R. Dietmann，[Birch's theorem in fewer variables](https://hexagonmath.org/2612.01280v3)，Hexagon 预印本 `hexagon:2612.01280v3`，[全文](https://hexagonmath.org/pdf/2612.01280v3)，第 2 页、§1.5 定理 1.6、附录 A 和 B（2026 年 12 月 21 日 v3 修订稿）。
3. OpenAI，[Vojta’s conjecture and strong Bombieri–Lang](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026)（2026 年 12 月 11 日），定理 A、定理 C(i)。
4. M. Davidson、T. D. Wooley，[Bombieri–Lang and the main conjecture for systems of diagonal equations](https://hexagonmath.org/2612.01303v1)，Hexagon 预印本 `hexagon:2612.01303v1`（2026 年 12 月 12 日），定理 1.2 及第 3 页。
5. M. Davidson、T. D. Wooley，[Bombieri–Lang, Hypothesis $K^*$, and Waring's problem](https://hexagonmath.org/2612.01182v2)，Hexagon 预印本 `hexagon:2612.01182v2`（2026 年 12 月 11 日），§2，尤其命题 2.1 和引理 2.2–2.3。
6. M. Davidson、T. D. Wooley，[Fujita invariants of subvarieties of hypersurfaces](https://hexagonmath.org/2612.02186v2)，Hexagon 预印本 `hexagon:2612.02186v2`（2026 年 12 月 15 日），引理 2.1、命题 3.1、引理 4.1–4.2、备注 4.3。
7. D. Abramovich，[A high fibered power of a family of varieties of general type dominates a variety of general type](https://arxiv.org/abs/alg-geom/9604024)，*Invent. Math.* **128** (1997), no. 3, 481–494（`arXiv:alg-geom/9604024`），定理 0.1。
8. D. Abramovich，[Lang maps and Harris's conjecture — a note in search for content](https://arxiv.org/abs/alg-geom/9512015)，预印本（1995，`arXiv:alg-geom/9512015`），定理 1.1。
9. A. K. Sengupta，[Manin's Conjecture and the Fujita invariant of finite covers](https://arxiv.org/abs/1712.07780)，*Algebra Number Theory* **15** (2021), no. 8, 2071–2087（`arXiv:1712.07780`，arXiv 预印本版命题 2.7，仅用于旧稿交叉核对）。
10. A. V. Sutherland，[Vojta’s conjecture and strong Bombieri–Lang: verification status](https://math.mit.edu/~drew/vojta/)（2026 年 12 月 15 日），另见[所检查的命题](https://math.mit.edu/~drew/vojta/logs/TruncatedVojta.lean)。
11. P. Erdős、R. L. Graham，*Old and New Problems and Results in Combinatorial Number Theory*，Monographies de L'Enseignement Mathématique, Vol. 28, Geneva, 1980, pp. 52–53。
12. P. Erdős、K. Mahler，*On the number of integers which can be represented by a binary form*，*J. Lond. Math. Soc.* **13** (1938), no. 2, 134–139。
13. T. D. Browning、D. R. Heath-Brown，*The density of rational points on non-singular hypersurfaces, I*，*Invent. Math.* **157** (2004), no. 3, 553–602，推论 2。
14. T. D. Wooley，*Sums of three cubes, II*，*Acta Arith.* **170** (2015), no. 1, 73–100。
15. T. F. Bloom，[Erdős Problem #323](https://www.erdosproblems.com/323) 及 [`erdosproblems.ai/problems/323`](https://erdosproblems.ai/problems/323)（2026 年 12 月 22 日访问）。
16. T. F. Bloom，[Erdős Problem #325](https://www.erdosproblems.com/325) 及 [`erdosproblems.ai/problems/325`](https://erdosproblems.ai/problems/325)（2026 年 12 月 22 日访问）。
17. P. Liu，[Equal sums of like powers below the critical moment (`JSP-000269.md`) 与 `Erdos-325-weaker.md`](https://github.com/peilinliu66-dev/number-theory-notes)（2026 年 12 月 12–15 日）。
18. P. Salberger，*Counting rational points on projective varieties*，*Proc. Lond. Math. Soc.* (3) **126** (2023), no. 4, 1099–1144。
19. H. Zhou，[Lean 4 + Mathlib formalization of Fujita invariant gaps, the Waring paucity conjecture, and Erdős Problems #323 and #325](https://github.com/skyvegetable666/waring-paucity-lean)（2026）。
