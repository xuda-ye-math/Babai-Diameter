# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[252-page manuscript](Paper/main.pdf) · [Lean formalization](#lean-formalization)

## English

**30 December 2026.** How many letters from a generating set $S$ and its inverses suffice to express every element of a finite group $G$? The least such bound is the undirected Cayley diameter $\Delta(G,S)$. Write $\Delta(G)$ for its maximum over generating sets. All logarithms are natural.

**[Proposition 1](Paper/main.pdf#page=11) (Thomas and Eberhard).** There is an absolute constant $c$ such that $\Delta(A_n)\le n^c$ for every $n\ge5$.

**[Theorem 1](Paper/main.pdf#page=11).** Let $G$ be a nonabelian finite simple group and $S$ any generating set of $G$. Put $X=\lceil\log |G|\rceil$. Then

$$
\Delta(G,S)\le\Delta(G)\le X^{O(\log\log X)}.
$$

Equivalently, there is an absolute constant $C$ such that

$$
\log\Delta(G,S)\le C\log X\log\log X.
$$

The [proof of Theorem 1](Paper/main.pdf#page=239) uses Proposition 1 and the classification of finite simple groups. Replacing the factor $\log\log X$ in the second inequality by $1$ would give $\Delta(G,S)\le X^C$, the bound [conjectured by Babai](https://www.sciencedirect.com/science/article/pii/0097316588900337).

### Diameter bounds

| Result for all nonabelian finite simple groups | Diameter bound |
| --- | --- |
| [Eberhard, 29 December 2026](https://github.com/seaneberhard/finitary-gromov-lean/blob/611c4f294055034aa5809372280baa459969198e/powergap/PowerGap/UniformIndex.lean#L32-L58) | $\exp(X^{1/4+o(1)})$ |
| [Lean proof assuming CFSG](Lean/BabaiDiameter/Main.lean#L13-L18) | $X^{O(\log X)}$ |
| [**Theorem 1, unconditional**](Paper/main.pdf#page=239) | $X^{O(\log\log X)}$ |
| Babai’s conjecture | $X^{O(1)}$ |

For instance, consider the invertible $n\times n$ matrices over the field of two elements, with $n\ge3$. Gaussian elimination takes $O(n^2)$ elementary row additions. With **arbitrary generators**, Theorem 1 gives $n^{O(\log\log n)}$ since $X=\Theta(n^2)$. Babai’s conjecture would give $n^{O(1)}$.

### Lean formalization

**Lean 4.36.0 proves $X^{O(\log X)}$ assuming CFSG.** [`BabaiDiameter.diameter`](Lean/BabaiDiameter/Main.lean#L13-L18) gives $\log\Delta(G,S)\le C(\log X)^2$ uniformly in $G$ and $S$. [`BabaiDiameter.words`](Lean/BabaiDiameter/Main.lean#L24-L28) gives the corresponding word-length bound. The [classification of finite simple groups (CFSG)](Lean/BabaiDiameter/Classification/Statement.lean#L16-L18) is the only external mathematical hypothesis.

The formalization [derives the alternating group bound](Lean/BabaiDiameter/Alternating.lean#L20-L38) from the [Thomas–Eberhard estimate](Lean/External/diameter/Improved/Main.lean#L101-L106) $C_0n^{18}$. The sharper $X^{O(\log\log X)}$ bound in Theorem 1 remains to be formalized.

[Formal verification note](Paper/main.pdf#page=243) · [References](Pseudo-Proofs/references.md) · [Lean dependencies](Lean/External/DEPENDENCIES.md) · [Axiom audit](Lean/Verification/GlobalAudit.lean) · [Build log](Lean/Build.log#L7303-L7318)

### Reading the proof

[Sections 1.3–1.4](Paper/main.pdf#page=12) explain how to find a short representative of a coset in the original generators. The difficulty is that passing to a subgroup and then a quotient can shrink the generating set. The proof uses two random products in a single local unitary model to bound the cumulative loss. [Appendix A](Paper/main.pdf#page=240) tracks how this bound affects the radius throughout the iteration.

| Question | Manuscript | Proof outline |
| --- | --- | --- |
| How does the alternating group estimate give Proposition 1? | [Section 6.1](Paper/main.pdf#page=55) | [The polynomial bound](Pseudo-Proofs/5_diameter/1_bounds.md#5_diameter/1_bounds::prop::alternating) |
| What do we keep when passing to a quotient? | [Definition 13.1](Paper/main.pdf#page=102) | [The iteration data](Pseudo-Proofs/12_states/1_state.md#12_states/1_state::def::state) |
| How can one model control many centralizers? | [Proposition 14.18](Paper/main.pdf#page=119) | [Families of powers](Pseudo-Proofs/13_charges/3_powers.md#13_charges/3_powers::prop::powers) |
| What can change in one step? | [Definition 25.1](Paper/main.pdf#page=235) | [Six transitions](Pseudo-Proofs/22_diameter/1_steps.md#22_diameter/1_steps::def::steps) |
| How much can the generating sets shrink in total? | [Proposition 25.8](Paper/main.pdf#page=237) | [Loss at strict steps](Pseudo-Proofs/22_diameter/2_totals.md#22_diameter/2_totals::prop::totals) |
| Where does $\log\log X$ enter? | [Lemma 25.10](Paper/main.pdf#page=238) | [The potential function](Pseudo-Proofs/22_diameter/3_prefix.md#22_diameter/3_prefix::lem::balance) |
| Why must the iteration stop? | [Lemma 25.12](Paper/main.pdf#page=239) | [A bound on the number of steps](Pseudo-Proofs/22_diameter/4_termination.md#22_diameter/4_termination::lem::finite) |
| How do the remaining families enter? | [Section 25.5](Paper/main.pdf#page=239) | [The uniform bound](Pseudo-Proofs/22_diameter/5_uniform.md#22_diameter/5_uniform::thm::main) |

The [proof reader](Pseudo-Proofs/dependencies.html) includes the [92 proof modules](Pseudo-Proofs/README.md), page search and an interactive dependency graph. Open `Pseudo-Proofs/dependencies.html` locally with `Paper/` and `Pseudo-Proofs/` side by side. Theorem 1 links to its statement on PDF page 11 and its proof on PDF page 239.

## 中文

**有限单群的拟多项式直径界**

**2026 年 12 月 30 日更新。** 给定有限群 $G$ 和生成集 $S$，至少允许用多少个来自 $S\cup S^{-1}$ 的字母，才能写出群中的任意元素？这个数就是无向 Cayley 图的直径 $\Delta(G,S)$。记 $\Delta(G)$ 为它在所有生成集上的最大值。下文均取自然对数。

**[命题 1](Paper/main.pdf#page=11)（Thomas 和 Eberhard）。** 存在绝对常数 $c$，使得对每个 $n\ge5$，都有 $\Delta(A_n)\le n^c$。

**[定理 1](Paper/main.pdf#page=11)。** 设 $G$ 为非阿贝尔有限单群，$S$ 为其任意生成集，令 $X=\lceil\log |G|\rceil$。则

$$
\Delta(G,S)\le\Delta(G)\le X^{O(\log\log X)}.
$$

等价地，存在绝对常数 $C$，使得

$$
\log\Delta(G,S)\le C\log X\log\log X.
$$

[定理 1 的证明](Paper/main.pdf#page=239)用到命题 1 和有限单群分类定理。若能把第二个不等式中的因子 $\log\log X$ 换成 $1$，就得到 $\Delta(G,S)\le X^C$，即 [Babai 猜想](https://www.sciencedirect.com/science/article/pii/0097316588900337)的目标。

### 直径上界

| 适用于所有非阿贝尔有限单群的结果 | 直径上界 |
| --- | --- |
| [Eberhard，2026 年 12 月 29 日](https://github.com/seaneberhard/finitary-gromov-lean/blob/611c4f294055034aa5809372280baa459969198e/powergap/PowerGap/UniformIndex.lean#L32-L58) | $\exp(X^{1/4+o(1)})$ |
| [以 CFSG 为前提的 Lean 证明](Lean/BabaiDiameter/Main.lean#L13-L18) | $X^{O(\log X)}$ |
| [**定理 1，无条件**](Paper/main.pdf#page=239) | $X^{O(\log\log X)}$ |
| Babai 猜想 | $X^{O(1)}$ |

以二元域上的 $n$ 阶可逆矩阵群为例，其中 $n\ge3$。若允许把一行加到另一行，高斯消元只需 $O(n^2)$ 步。换成**任意生成集**后，由于 $X=\Theta(n^2)$，定理 1 给出 $n^{O(\log\log n)}$ 的上界。Babai 猜想要求把它进一步降至 $n^{O(1)}$。

### Lean 形式化

**Lean 4.36.0 已在 CFSG 前提下验证 $X^{O(\log X)}$ 的界。** [`BabaiDiameter.diameter`](Lean/BabaiDiameter/Main.lean#L13-L18) 证明了对 $G,S$ 一致成立的 $\log\Delta(G,S)\le C(\log X)^2$。[`BabaiDiameter.words`](Lean/BabaiDiameter/Main.lean#L24-L28) 给出相应的词长界。唯一的外部数学前提是[有限单群分类定理（CFSG）](Lean/BabaiDiameter/Classification/Statement.lean#L16-L18)。

交错群的多项式界已在 Lean 中由 [Thomas 和 Eberhard 的估计](Lean/External/diameter/Improved/Main.lean#L101-L106) $C_0n^{18}$ [推出](Lean/BabaiDiameter/Alternating.lean#L20-L38)。定理 1 中更强的 $X^{O(\log\log X)}$ 界已有论文证明，尚未形式化。

[形式化说明](Paper/main.pdf#page=243) · [参考文献](Pseudo-Proofs/references.md) · [Lean 依赖](Lean/External/DEPENDENCIES.md) · [公理审计](Lean/Verification/GlobalAudit.lean) · [构建日志](Lean/Build.log#L7303-L7318)

### 阅读路线

[第 1.3–1.4 节](Paper/main.pdf#page=12)解释如何用原生成集为陪集找到短代表元。困难在于，每次取子群再取商群，生成集都可能缩小。证明在同一个局部酉模型中考察两个随机乘积，用熵增量控制这些步骤的累计损失。[附录 A](Paper/main.pdf#page=240)说明这一估计如何控制整个迭代中的半径。

| 问题 | 论文 | 分节证明 |
| --- | --- | --- |
| 如何从交错群的已知估计推出命题 1？ | [第 6.1 节](Paper/main.pdf#page=55) | [交错群的多项式界](Pseudo-Proofs/5_diameter/1_bounds.md#5_diameter/1_bounds::prop::alternating) |
| 换到商群后保留哪些数据？ | [定义 13.1](Paper/main.pdf#page=102) | [迭代状态](Pseudo-Proofs/12_states/1_state.md#12_states/1_state::def::state) |
| 如何用同一个模型控制多个中心化子？ | [命题 14.18](Paper/main.pdf#page=119) | [幂族的总大小](Pseudo-Proofs/13_charges/3_powers.md#13_charges/3_powers::prop::powers) |
| 每一步有哪些选择？ | [定义 25.1](Paper/main.pdf#page=235) | [六类转移](Pseudo-Proofs/22_diameter/1_steps.md#22_diameter/1_steps::def::steps) |
| 生成集缩小造成的总损失有多大？ | [命题 25.8](Paper/main.pdf#page=237) | [严格步骤的损失](Pseudo-Proofs/22_diameter/2_totals.md#22_diameter/2_totals::prop::totals) |
| 因子 $\log\log X$ 从何而来？ | [引理 25.10](Paper/main.pdf#page=238) | [势函数的变化](Pseudo-Proofs/22_diameter/3_prefix.md#22_diameter/3_prefix::lem::balance) |
| 为什么迭代必须终止？ | [引理 25.12](Paper/main.pdf#page=239) | [步数上界](Pseudo-Proofs/22_diameter/4_termination.md#22_diameter/4_termination::lem::finite) |
| 如何处理其余单群族？ | [第 25.5 节](Paper/main.pdf#page=239) | [一致直径界](Pseudo-Proofs/22_diameter/5_uniform.md#22_diameter/5_uniform::thm::main) |

[证明阅读器](Pseudo-Proofs/dependencies.html)收录了 [92 个证明模块](Pseudo-Proofs/README.md)，支持按页码搜索和查看交互式依赖图。在本地打开 `Pseudo-Proofs/dependencies.html`，保持 `Paper/` 和 `Pseudo-Proofs/` 两个目录并列，即可从定理 1 分别跳转到 PDF 第 11 页的陈述和第 239 页的证明。

Questions and corrections · 问题与建议请联系 [ye481@purdue.edu](mailto:ye481@purdue.edu)。
