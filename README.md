# A Quasipolynomial Diameter Bound for Finite Simple Groups

[![Hexagon](https://img.shields.io/badge/Hexagon-2612.10296-006f73.svg)](https://hexagonmath.org/2612.10296v3)

**Xuda Ye** · Department of Mathematics, Purdue University

[247-page manuscript](Paper/main.pdf) · [Lean formalization](#lean-formalization)

## English

**30 December 2026.** How many letters from a generating set $S$ and its inverses suffice to express every element of a finite group $G$? The least such bound is the undirected Cayley diameter $\Delta(G,S)$. Write $\Delta(G)$ for its maximum over generating sets. All logarithms are natural.

**[Proposition 1](Paper/main.pdf#page=11) (Thomas and Eberhard).** There is an absolute constant $c$ such that $\Delta(A_n)\le n^c$ for every $n\ge5$.

**[Theorem 1](Paper/main.pdf#page=11).** There is an absolute constant $C>0$ such that for every nonabelian finite simple group $G$ and every generating set $S$ of $G$, with $X=\lceil\log |G|\rceil$,

$$
\Delta(G,S)\le\Delta(G)\le X^{C\log\log X}.
$$

Equivalently, the same constant $C$ works for all such $G$ and $S$ in the bound

$$
\log\Delta(G,S)\le C\log X\log\log X.
$$

The [proof of Theorem 1](Paper/main.pdf#page=234) uses Proposition 1 and the classification of finite simple groups. Replacing the factor $\log\log X$ in the second inequality by $1$ would give $\Delta(G,S)\le X^C$, the bound [conjectured by Babai](https://www.sciencedirect.com/science/article/pii/0097316588900337).

### Diameter bounds

| Result for all nonabelian finite simple groups | Diameter bound |
| --- | --- |
| [Eberhard, 29 December 2026](https://github.com/seaneberhard/finitary-gromov-lean/blob/611c4f294055034aa5809372280baa459969198e/powergap/PowerGap/UniformIndex.lean#L32-L58) | $\exp(X^{1/4+o(1)})$ |
| [**Theorem 1, unconditional**](Paper/main.pdf#page=234) · [Lean proof assuming CFSG](Lean/BabaiDiameter/Main.lean#L35-L48) | $X^{O(\log\log X)}$ |
| Babai’s conjecture | $X^{O(1)}$ |

For instance, consider the invertible $n\times n$ matrices over the field of two elements, with $n\ge3$. Gaussian elimination takes $O(n^2)$ elementary row additions. With **arbitrary generators**, Theorem 1 gives $n^{O(\log\log n)}$ since $X=\Theta(n^2)$. Babai’s conjecture would give $n^{O(1)}$.

### Lean formalization

**The full Lean 4.36.0 build and global audit passed. Theorem 1 has one external mathematical hypothesis, the classification of finite simple groups (CFSG).** [`BabaiDiameter.LogLog.theorem_one`](Lean/BabaiDiameter/Main.lean#L35-L48) gives one constant $C>0$ for all nonabelian finite simple groups and all their generating sets. The same $C$ bounds the maximum diameter and the length of a [word representing each element](Lean/BabaiDiameter/LogLog/Forms.lean#L45-L50) by $X^{C\log\log X}$. The [classification statement](Lean/External/tau-ceti/TauCeti/GroupTheory/SpecificGroups/CFSG/Classification.lean#L54-L56) is an explicit argument.

[Proposition 1](Lean/BabaiDiameter/Main.lean#L11-L18) requires no classification hypothesis. It follows from the [Thomas–Eberhard bound](Lean/External/diameter/Improved/Main.lean#L101-L106) $C_0n^{18}$ by [absorbing the constant into the exponent](Lean/BabaiDiameter/Alternating.lean#L14-L34).

The [clean build](Lean/Build.log#L8327-L8364) compiled all 7,998 modules from source, including 1,777 project modules, 6,220 dependency modules and the audit module. Only Mathlib itself used a compiled cache (8,713 modules). The [global audit](Lean/Verification/GlobalAudit.lean) checked the theorem statements, word witnesses and module coverage. All 40 audited theorems use only the [standard Lean axioms](Lean/Build.log#L8287-L8326) `propext`, `Classical.choice` and `Quot.sound`.

[Formal verification in the paper](Paper/main.pdf#page=238) · [Expanded statement](Lean/Verification/GlobalAudit.lean#L46-L69) · [Dependencies](Lean/External/DEPENDENCIES.md) · [Build log](Lean/Build.log#L8327-L8364) · [References](Pseudo-Proofs/references.md)

### Reading the proof

[Sections 1.3](Paper/main.pdf#page=12) and [1.4](Paper/main.pdf#page=13) explain how to find a short representative of a coset in the original generators. The difficulty is that passing to a subgroup and then a quotient can shrink the generating set. The proof uses two random products in a single local unitary model to bound the cumulative loss. [Appendix A](Paper/main.pdf#page=235) tracks how this bound affects the radius throughout the iteration.

The paper and proof outline use five transitions. Lean separates growth into three cases and uses the same cost estimate for the two strict transitions, the subgroup certificate and the centralizer step.

| Question | Manuscript | Proof outline | Lean |
| --- | --- | --- | --- |
| How does the alternating group estimate give Proposition 1? | [Section 6.1](Paper/main.pdf#page=55) | [The polynomial bound](Pseudo-Proofs/5_diameter/1_bounds.md#5_diameter/1_bounds::prop::alternating) | [`proposition_one`](Lean/BabaiDiameter/Main.lean#L11-L18) |
| What do we keep when passing to a quotient? | [Definition 13.1](Paper/main.pdf#page=100) | [The iteration data](Pseudo-Proofs/12_states/1_state.md#12_states/1_state::def::state) | [`Stage`](Lean/BabaiDiameter/LogLog/Stage.lean#L12-L21) |
| How can one model control many centralizers? | [Proposition 14.17](Paper/main.pdf#page=116) | [Families of powers](Pseudo-Proofs/13_charges/3_powers.md#13_charges/3_powers::prop::powers) | [`power_bound`](Lean/BabaiDiameter/LogLog/PowerBill.lean#L26-L35) |
| What can change in one step? | [Definition 25.1](Paper/main.pdf#page=230) | [Five transitions](Pseudo-Proofs/22_diameter/1_steps.md#22_diameter/1_steps::def::steps) | [`Action`](Lean/BabaiDiameter/LogLog/Steps.lean#L23-L33) |
| How much can the generating sets shrink in total? | [Proposition 25.8](Paper/main.pdf#page=232) | [Loss at strict steps](Pseudo-Proofs/22_diameter/2_totals.md#22_diameter/2_totals::prop::totals) | [`bound`](Lean/BabaiDiameter/LogLog/PowerBill.lean#L61) |
| Where does $\log\log X$ enter? | [Lemma 25.10](Paper/main.pdf#page=233) | [The potential function](Pseudo-Proofs/22_diameter/3_prefix.md#22_diameter/3_prefix::lem::balance) | [`balance`](Lean/BabaiDiameter/LogLog/Termination.lean#L58-L61) |
| Why must the iteration stop? | [Lemma 25.12](Paper/main.pdf#page=234) | [A bound on the number of steps](Pseudo-Proofs/22_diameter/4_termination.md#22_diameter/4_termination::lem::finite) | [`terminates`](Lean/BabaiDiameter/LogLog/Termination.lean#L104) |
| How do the remaining families enter? | [Section 25.5](Paper/main.pdf#page=234) | [The uniform bound](Pseudo-Proofs/22_diameter/5_uniform.md#22_diameter/5_uniform::thm::main) | [`of_indexed`](Lean/BabaiDiameter/LogLog/Reduction.lean#L57) |

Open the [proof reader](Pseudo-Proofs/dependencies.html) locally with the `Paper/` and `Pseudo-Proofs/` directories side by side. You can search all [92 proof modules](Pseudo-Proofs/README.md), follow dependencies and jump from Theorem 1 to its [statement on PDF page 11](Paper/main.pdf#page=11) or its [proof on page 234](Paper/main.pdf#page=234).

## 中文

**有限单群的拟多项式直径界**

**2026 年 12 月 30 日更新。** 给定有限群 $G$ 和生成集 $S$，如果每个元素都要写成 $S\cup S^{-1}$ 中字母的乘积，所需的最小统一长度上界是多少？这个数就是无向 Cayley 图的直径 $\Delta(G,S)$。记 $\Delta(G)$ 为它在所有生成集上的最大值。下文均取自然对数。

**[命题 1](Paper/main.pdf#page=11)（Thomas 和 Eberhard）。** 存在绝对常数 $c$，使得对每个 $n\ge5$，都有 $\Delta(A_n)\le n^c$。

**[定理 1](Paper/main.pdf#page=11)。** 存在绝对常数 $C>0$，使得对任意非阿贝尔有限单群 $G$ 和任意生成集 $S$，令 $X=\lceil\log |G|\rceil$，都有

$$
\Delta(G,S)\le\Delta(G)\le X^{C\log\log X}.
$$

等价地，对所有这样的 $G$ 和 $S$，同一个常数 $C$ 满足

$$
\log\Delta(G,S)\le C\log X\log\log X.
$$

[定理 1 的证明](Paper/main.pdf#page=234)用到命题 1 和有限单群分类定理。若能把第二个不等式中的因子 $\log\log X$ 换成 $1$，就得到 $\Delta(G,S)\le X^C$，即 [Babai 猜想](https://www.sciencedirect.com/science/article/pii/0097316588900337)的目标。

### 直径上界

| 适用于所有非阿贝尔有限单群的结果 | 直径上界 |
| --- | --- |
| [Eberhard，2026 年 12 月 29 日](https://github.com/seaneberhard/finitary-gromov-lean/blob/611c4f294055034aa5809372280baa459969198e/powergap/PowerGap/UniformIndex.lean#L32-L58) | $\exp(X^{1/4+o(1)})$ |
| [**定理 1，无条件**](Paper/main.pdf#page=234) · [以 CFSG 为前提的 Lean 证明](Lean/BabaiDiameter/Main.lean#L35-L48) | $X^{O(\log\log X)}$ |
| Babai 猜想 | $X^{O(1)}$ |

以二元域上的 $n$ 阶可逆矩阵群为例，其中 $n\ge3$。若允许把一行加到另一行，高斯消元只需 $O(n^2)$ 步。换成**任意生成集**后，由于 $X=\Theta(n^2)$，定理 1 给出 $n^{O(\log\log n)}$ 的上界。Babai 猜想要求把它进一步降至 $n^{O(1)}$。

### Lean 形式化

**Lean 4.36.0 全量构建和全局审计均已通过。定理 1 唯一的外部数学前提是有限单群分类定理（CFSG）。** [`BabaiDiameter.LogLog.theorem_one`](Lean/BabaiDiameter/Main.lean#L35-L48) 给出对所有非阿贝尔有限单群及其任意生成集通用的常数 $C>0$。$X^{C\log\log X}$ 同时控制最大直径和[表示每个群元素所需的字长](Lean/BabaiDiameter/LogLog/Forms.lean#L45-L50)。[分类陈述](Lean/External/tau-ceti/TauCeti/GroupTheory/SpecificGroups/CFSG/Classification.lean#L54-L56)作为定理的显式参数传入。

[命题 1](Lean/BabaiDiameter/Main.lean#L11-L18) 不需要分类前提。从 [Thomas 和 Eberhard 的估计](Lean/External/diameter/Improved/Main.lean#L101-L106) $C_0n^{18}$，[把常数吸收到指数中](Lean/BabaiDiameter/Alternating.lean#L14-L34)即可得到。

[全量构建](Lean/Build.log#L8327-L8364)从源码编译了 7,998 个模块，包括 1,777 个项目模块、6,220 个依赖模块和 1 个审计模块。只有 Mathlib 自身的 8,713 个模块使用了编译缓存。[全局审计](Lean/Verification/GlobalAudit.lean)核对了定理陈述、逐元素的字见证和模块覆盖范围。审计的 40 个定理只使用 [Lean 的三项标准公理](Lean/Build.log#L8287-L8326) `propext`、`Classical.choice` 和 `Quot.sound`。

[论文中的形式化说明](Paper/main.pdf#page=238) · [展开陈述](Lean/Verification/GlobalAudit.lean#L46-L69) · [依赖清单](Lean/External/DEPENDENCIES.md) · [构建日志](Lean/Build.log#L8327-L8364) · [参考文献](Pseudo-Proofs/references.md)

### 阅读路线

[第 1.3 节](Paper/main.pdf#page=12)和[第 1.4 节](Paper/main.pdf#page=13)解释如何用原生成集为陪集找到短代表元。困难在于，每次取子群再取商群，生成集都可能缩小。证明在同一个局部酉模型中考察两个随机乘积，用熵增量控制这些步骤的累计损失。[附录 A](Paper/main.pdf#page=235)说明这一估计如何控制整个迭代中的半径。

论文和分节证明列出五类转移。Lean 将增长分成三种情形，对子群证书和中心化子这两类严格步骤使用同一个损失估计。

| 问题 | 论文 | 分节证明 | Lean |
| --- | --- | --- | --- |
| 如何从交错群的已知估计推出命题 1？ | [第 6.1 节](Paper/main.pdf#page=55) | [交错群的多项式界](Pseudo-Proofs/5_diameter/1_bounds.md#5_diameter/1_bounds::prop::alternating) | [`proposition_one`](Lean/BabaiDiameter/Main.lean#L11-L18) |
| 换到商群后保留哪些数据？ | [定义 13.1](Paper/main.pdf#page=100) | [迭代状态](Pseudo-Proofs/12_states/1_state.md#12_states/1_state::def::state) | [`Stage`](Lean/BabaiDiameter/LogLog/Stage.lean#L12-L21) |
| 如何用同一个模型控制多个中心化子？ | [命题 14.17](Paper/main.pdf#page=116) | [幂族的总大小](Pseudo-Proofs/13_charges/3_powers.md#13_charges/3_powers::prop::powers) | [`power_bound`](Lean/BabaiDiameter/LogLog/PowerBill.lean#L26-L35) |
| 每一步有哪些选择？ | [定义 25.1](Paper/main.pdf#page=230) | [五类转移](Pseudo-Proofs/22_diameter/1_steps.md#22_diameter/1_steps::def::steps) | [`Action`](Lean/BabaiDiameter/LogLog/Steps.lean#L23-L33) |
| 生成集缩小造成的总损失有多大？ | [命题 25.8](Paper/main.pdf#page=232) | [严格步骤的损失](Pseudo-Proofs/22_diameter/2_totals.md#22_diameter/2_totals::prop::totals) | [`bound`](Lean/BabaiDiameter/LogLog/PowerBill.lean#L61) |
| 因子 $\log\log X$ 从何而来？ | [引理 25.10](Paper/main.pdf#page=233) | [势函数的变化](Pseudo-Proofs/22_diameter/3_prefix.md#22_diameter/3_prefix::lem::balance) | [`balance`](Lean/BabaiDiameter/LogLog/Termination.lean#L58-L61) |
| 为什么迭代必须终止？ | [引理 25.12](Paper/main.pdf#page=234) | [步数上界](Pseudo-Proofs/22_diameter/4_termination.md#22_diameter/4_termination::lem::finite) | [`terminates`](Lean/BabaiDiameter/LogLog/Termination.lean#L104) |
| 如何处理其余单群族？ | [第 25.5 节](Paper/main.pdf#page=234) | [一致直径界](Pseudo-Proofs/22_diameter/5_uniform.md#22_diameter/5_uniform::thm::main) | [`of_indexed`](Lean/BabaiDiameter/LogLog/Reduction.lean#L57) |

在本地打开[证明阅读器](Pseudo-Proofs/dependencies.html)，保持 `Paper/` 和 `Pseudo-Proofs/` 两个目录并列，即可检索 [92 个证明模块](Pseudo-Proofs/README.md)、查看交互式依赖图，并从定理 1 跳转到 [PDF 第 11 页的陈述](Paper/main.pdf#page=11)或[第 234 页的证明](Paper/main.pdf#page=234)。

Questions and corrections · 问题与建议请联系 [ye481@purdue.edu](mailto:ye481@purdue.edu)。
