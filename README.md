# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[Manuscript](Paper/main.pdf) · [Reading guide](Paper/README.md) · [Proof outline](Pseudo-Proofs/README.md) · [Lean formalization](#lean-formalization) · [BibTeX](citation.bib) · [中文](#中文)

## English

How long a word in the generators and their inverses is needed to express an arbitrary element of a finite simple group? The difficulty in Babai’s conjecture is that the bound must hold for **every generating set**.

[**Theorem 1**](Paper/main.pdf#page=2) assumes that the undirected Cayley diameter of each alternating group $A_n$ with $n\ge 5$ is bounded by a fixed power of $n$, uniformly over generating sets. Under this assumption, for every nonabelian finite simple group $G$ and every generating set $S$, the proposed bound is

$$
\Delta(G,S)\le X^{O(\log X/\log\log X)},\qquad X=\lceil\log |G|\rceil.
$$

Here $\Delta(G,S)$ is the maximum, over all elements of $G$, of the shortest word length in $S\cup S^{-1}$. The implied constant is independent of $G$ and $S$.

### Comparison with earlier bounds

| Result | Upper bound for the diameter |
| --- | --- |
| [Eberhard, 26 December 2026](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/powergap/PowerGap/Main.lean#L19-L34) | $\exp(O(X^{2511/7511}))$ |
| [Proposition 7.1, verified in Lean assuming CFSG](Lean/BabaiDiameter/Main.lean#L13-L18) | $X^{O(\log X)}$ |
| [Theorem 1 under Assumption 1](Paper/main.pdf#page=2) | $X^{O(\log X/\log\log X)}$ |
| [Babai’s conjecture](https://www.sciencedirect.com/science/article/pii/0097316588900337) | $X^{O(1)}$ |

For example, take the invertible $n\times n$ matrices over the field of two elements, with $n\ge 3$. With elementary row additions as generators, Gaussian elimination takes $O(n^2)$ steps. With arbitrary generators, Theorem 1 gives $n^{O(\log n/\log\log n)}$ since $X=\Theta(n^2)$. Babai’s conjecture would give $n^{O(1)}$.

### Lean formalization

**Verified in Lean 4.36.0.** The formalization proves the bound in [Proposition 7.1](Paper/main.pdf#page=56). [`BabaiDiameter.diameter`](Lean/BabaiDiameter/Main.lean#L13-L18) gives a single constant $C>0$ such that $\Delta(G,S)\le\exp(C(\log X)^2)$ for every nonabelian finite simple group $G$ and every generating set $S$. [`BabaiDiameter.words`](Lean/BabaiDiameter/Main.lean#L24-L28) gives the equivalent word-length bound.

The only external mathematical hypothesis is the [classification of finite simple groups (CFSG)](Lean/BabaiDiameter/Classification/Statement.lean#L16-L18). The formalization [derives Assumption 1](Lean/BabaiDiameter/Alternating.lean#L20-L38) from the [Thomas–Eberhard bound for alternating groups](Lean/External/diameter/Improved/Main.lean#L101-L106).

**Gap to Theorem 1.** The 27 December 2026 draft improves the exponent from $O(\log X)$ to $O(\log X/\log\log X)$. The argument in [Sections 8–17](Paper/main.pdf#page=64), including the [descent through several simple factors](Paper/main.pdf#page=133), has not yet been formalized.

[References](Pseudo-Proofs/references.md) · [Lean dependencies](Lean/External/DEPENDENCIES.md) · [Axiom audit](Lean/Verification/GlobalAudit.lean) · [Build log](Lean/Build.log#L7303-L7318)

### Reading the proof

Start with the [outline on page 3](Paper/main.pdf#page=3). A counterexample would give a vector that the generators move very little. The elements that move the vector by at most a given distance form a displacement ball. Two local unitary models, built on balls of different radii, bound the number of elements in a ball that commute with a given element. This gives the [preliminary bound](Paper/main.pdf#page=56) $X^{O(\log X)}$.

To save the factor $\log\log X$ in the exponent, the proof tracks several simple factors at once. It bounds the ranks of short products as the subgroup changes. For small initial volume, the sum of the cubes of the natural dimensions falls below its lower bound. For large initial volume, a bound on support forces a drop in the sum of the logarithms of the factor orders.

| Question | Manuscript | Proof outline |
| --- | --- | --- |
| Where does the alternating group bound enter? | [Lemma 7.3](Paper/main.pdf#page=57) | [Products and transitive groups](Pseudo-Proofs/6_diameter/1_record.md#6_diameter/1_record::lem::small) |
| Why use two different radii? | [Lemma 7.5](Paper/main.pdf#page=58) | [The two models](Pseudo-Proofs/6_diameter/2_extremum.md#6_diameter/2_extremum::lem::models) |
| How does the first application of the moment bound sharpen the centralizer estimate? | [Lemmas 7.13–7.14](Paper/main.pdf#page=62) | [Centralizers](Pseudo-Proofs/6_diameter/4_centralizers.md) |
| Where does the factor $\log\log X$ enter? | [Section 15.2](Paper/main.pdf#page=128) | [Weighting the group order](Pseudo-Proofs/14_extremum/2_budget.md#14_extremum/2_budget::def::weight) |
| How does the rank bound improve? | [Lemma 16.12](Paper/main.pdf#page=139) | [One step of the descent](Pseudo-Proofs/15_descent/5_step.md#15_descent/5_step::lem::operation) |
| What rules out small initial volume? | [Proposition 16.15](Paper/main.pdf#page=142) | [Rescaling](Pseudo-Proofs/15_descent/6_rescaling.md#15_descent/6_rescaling::prop::small_range) |
| Why must the order decrease at large initial volume? | [Proposition 17.6](Paper/main.pdf#page=147) | [Nested sets of letters](Pseudo-Proofs/16_diameter/2_endpoint.md#16_diameter/2_endpoint::prop::impossible) |
| How do the cases combine? | [Proof of Theorem 1](Paper/main.pdf#page=147) | [The diameter bound](Pseudo-Proofs/16_diameter/3_diameter.md#16_diameter/3_diameter::thm::main) |

Open the [offline reader](Pseudo-Proofs/dependencies.html) locally to search by statement, tag or page and explore the [dependency graph](Pseudo-Proofs/dependencies.html?graph=1). Keep `Paper/` and `Pseudo-Proofs/` side by side for the PDF links.

## 中文

**有限单群的拟多项式直径界**

给定一个有限单群及其生成集，最坏情况下要用多少个生成元及其逆元，才能写出任意一个群元素？Babai 猜想的难点在于，同一个上界要对**所有生成集**成立。

[**定理 1**](Paper/main.pdf#page=2) 以交错群的多项式直径界为前提。具体地，假设对所有 $n\ge 5$ 和任意生成集，交错群 $A_n$ 的无向 Cayley 图直径均不超过 $n$ 的某个固定次幂。在这一假设下，本文给出对任意非阿贝尔有限单群 $G$ 和任意生成集 $S$ 都适用的候选上界

$$
\Delta(G,S)\le X^{O(\log X/\log\log X)},\qquad X=\lceil\log |G|\rceil.
$$

这里 $\Delta(G,S)$ 是用 $S\cup S^{-1}$ 表示各群元素所需的最短词长的最大值。隐含常数与 $G$ 和 $S$ 均无关。

### 与已有界的比较

| 结果 | 直径上界 |
| --- | --- |
| [Eberhard，2026 年 12 月 26 日版](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/powergap/PowerGap/Main.lean#L19-L34) | $\exp(O(X^{2511/7511}))$ |
| [命题 7.1（以 CFSG 为前提，Lean 已验证）](Lean/BabaiDiameter/Main.lean#L13-L18) | $X^{O(\log X)}$ |
| [假设 1 下的定理 1](Paper/main.pdf#page=2) | $X^{O(\log X/\log\log X)}$ |
| [Babai 猜想](https://www.sciencedirect.com/science/article/pii/0097316588900337) | $X^{O(1)}$ |

以二元域上的 $n$ 阶可逆矩阵群为例，其中 $n\ge 3$。若允许把一行加到另一行，高斯消元只需 $O(n^2)$ 步。换成任意生成集后，由于 $X=\Theta(n^2)$，定理 1 给出 $n^{O(\log n/\log\log n)}$ 的上界。Babai 猜想要求把它进一步降至 $n^{O(1)}$。

### Lean 形式化

**Lean 4.36.0 已验证[命题 7.1](Paper/main.pdf#page=56) 的初步界。** [`BabaiDiameter.diameter`](Lean/BabaiDiameter/Main.lean#L13-L18) 证明，存在统一常数 $C>0$，使任意非阿贝尔有限单群 $G$ 和任意生成集 $S$ 都满足 $\Delta(G,S)\le\exp(C(\log X)^2)$。[`BabaiDiameter.words`](Lean/BabaiDiameter/Main.lean#L24-L28) 给出等价的词长界。

唯一的外部数学前提是[有限单群分类定理（CFSG）](Lean/BabaiDiameter/Classification/Statement.lean#L16-L18)。[假设 1](Lean/BabaiDiameter/Alternating.lean#L20-L38) 已在 Lean 中由 [Thomas–Eberhard 的交错群直径界](Lean/External/diameter/Improved/Main.lean#L101-L106)推出。

**与论文主定理的差距。** 2026 年 12 月 27 日审阅稿的定理 1 将指数从 $O(\log X)$ 进一步降至 $O(\log X/\log\log X)$。[第 8–17 节](Paper/main.pdf#page=64)给出这一改进的证明，其中包括[同时跟踪多个单因子的下降论证](Paper/main.pdf#page=133)。这部分尚未形式化。

[参考文献](Pseudo-Proofs/references.md) · [Lean 依赖](Lean/External/DEPENDENCIES.md) · [公理审计](Lean/Verification/GlobalAudit.lean) · [构建日志](Lean/Build.log#L7303-L7318)

### 阅读路线

建议先读[第 3 页的证明思路](Paper/main.pdf#page=3)。如果存在反例，就能选出一个几乎不被生成元移动的向量。使这个向量的位移不超过给定半径的群元素构成一个位移球。证明在两个不同半径的位移球上构造局部酉模型，用来估计球内有多少个元素与某个给定元素交换。由此先得到[初步上界](Paper/main.pdf#page=56) $X^{O(\log X)}$。

为把指数再缩小一个 $\log\log X$ 因子，证明同时跟踪多个单因子，控制每次取子群后短词乘积的秩。初始体积较小时，各因子自然维数的立方和最终会低于其下界。初始体积较大时，短词乘积的支撑界迫使各因子的阶的对数之和逐步下降。

| 问题 | 论文 | 分节证明 |
| --- | --- | --- |
| 哪里用到了交错群的多项式界？ | [引理 7.3](Paper/main.pdf#page=57) | [直积与传递置换群](Pseudo-Proofs/6_diameter/1_record.md#6_diameter/1_record::lem::small) |
| 为什么要取两个不同的半径？ | [引理 7.5](Paper/main.pdf#page=58) | [两个局部模型](Pseudo-Proofs/6_diameter/2_extremum.md#6_diameter/2_extremum::lem::models) |
| 第一次应用矩估计如何改进中心化子界？ | [引理 7.13–7.14](Paper/main.pdf#page=62) | [中心化子估计](Pseudo-Proofs/6_diameter/4_centralizers.md) |
| $\log\log X$ 因子从何而来？ | [第 15.2 节](Paper/main.pdf#page=128) | [群阶的权重](Pseudo-Proofs/14_extremum/2_budget.md#14_extremum/2_budget::def::weight) |
| 每一步如何降低秩的上界？ | [引理 16.12](Paper/main.pdf#page=139) | [单步下降](Pseudo-Proofs/15_descent/5_step.md#15_descent/5_step::lem::operation) |
| 如何排除初始体积较小的情形？ | [命题 16.15](Paper/main.pdf#page=142) | [调整尺度](Pseudo-Proofs/15_descent/6_rescaling.md#15_descent/6_rescaling::prop::small_range) |
| 初始体积较大时，群阶为何必须下降？ | [命题 17.6](Paper/main.pdf#page=147) | [嵌套的生成元子集](Pseudo-Proofs/16_diameter/2_endpoint.md#16_diameter/2_endpoint::prop::impossible) |
| 如何合并两种情形？ | [定理 1 的证明](Paper/main.pdf#page=147) | [直径上界](Pseudo-Proofs/16_diameter/3_diameter.md#16_diameter/3_diameter::thm::main) |

在本地打开[离线阅读器](Pseudo-Proofs/dependencies.html?lang=zh)，可以按标题、标签或页码搜索，也可以在[交互式依赖图](Pseudo-Proofs/dependencies.html?lang=zh&graph=1)中追溯前提。请保持 `Paper/` 和 `Pseudo-Proofs/` 两个目录并列，以便跳转到论文对应页。

Questions and corrections · 问题与建议请联系 [ye481@purdue.edu](mailto:ye481@purdue.edu)。
