# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[446-page manuscript](Paper/main.pdf) · [Reading guide](Paper/README.md) · [Proof outline](Pseudo-Proofs/README.md) · [Section map](Paper/PROOF-MAP.md) · [Lean formalization](#lean-formalization) · [BibTeX](citation.bib) · [中文](#中文)

## English

**Main result · 27 December 2026.** How long a word in the generators and their inverses is needed to express an arbitrary element of a finite simple group? Babai’s conjecture asks for a polynomial bound in the logarithm of the group order for **every generating set** of every nonabelian finite simple group.

[Theorem 1](Paper/main.pdf#page=17) assumes a polynomial bound in $n$ for the undirected Cayley diameter of $A_n$, uniformly over all generating sets and all $n\ge 5$. Under this assumption, the manuscript gives the following bound for every nonabelian finite simple group $G$ and every generating set $S$.

$$
\Delta(G,S)\le X^{(\log X)^{1/2+o(1)}},\qquad X=\lceil\log |G|\rceil.
$$

Here $\Delta(G,S)$ is the maximum, over all elements of $G$, of the shortest word length in $S\cup S^{-1}$. The [proof in Section 37.4](Paper/main.pdf#page=434) gives the uniform estimate $\log\Delta(G,S)\le C_\varepsilon(\log X)^{3/2+\varepsilon}$ for every fixed $\varepsilon>0$, with $C_\varepsilon$ independent of $G$ and $S$. The endpoint $\varepsilon=0$ remains open.

### Comparison with earlier bounds

| Result | Upper bound for the diameter |
| --- | --- |
| [Eberhard, 26 December 2026](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/powergap/PowerGap/Main.lean#L19-L34) | $\exp(O(X^{2511/7511}))$ |
| [Proposition 7.1, verified in Lean assuming CFSG](Lean/BabaiDiameter/Main.lean#L13-L18) | $X^{O(\log X)}$ |
| [Proposition 1.1 under Assumption 1](Paper/main.pdf#page=153) | $X^{O(\log X/\log\log X)}$ |
| [**Theorem 1 under Assumption 1**](Paper/main.pdf#page=434) | $X^{(\log X)^{1/2+o(1)}}$ |
| [Babai’s conjecture](https://www.sciencedirect.com/science/article/pii/0097316588900337) | $X^{O(1)}$ |

For example, take the invertible $n\times n$ matrices over the field of two elements, with $n\ge 3$. With elementary row additions as generators, Gaussian elimination takes $O(n^2)$ steps. With arbitrary generators, Theorem 1 gives $n^{(\log n)^{1/2+o(1)}}$ since $X=\Theta(n^2)$. Babai’s conjecture would give $n^{O(1)}$.

### Lean formalization

**Verified in Lean 4.36.0.** The formalization proves the bound in [Proposition 7.1](Paper/main.pdf#page=69). [`BabaiDiameter.diameter`](Lean/BabaiDiameter/Main.lean#L13-L18) gives a single constant $C>0$ such that $\Delta(G,S)\le\exp(C(\log X)^2)$ for every nonabelian finite simple group $G$ and every generating set $S$. [`BabaiDiameter.words`](Lean/BabaiDiameter/Main.lean#L24-L28) gives the equivalent word-length bound.

The only external mathematical hypothesis is the [classification of finite simple groups (CFSG)](Lean/BabaiDiameter/Classification/Statement.lean#L16-L18). The formalization [derives Assumption 1](Lean/BabaiDiameter/Alternating.lean#L20-L38) from the [Thomas–Eberhard bound for alternating groups](Lean/External/diameter/Improved/Main.lean#L101-L106).

**Gap to Theorem 1.** The Lean proof establishes the preliminary bound $X^{O(\log X)}$. Both the [intermediate bound in Proposition 1.1](Paper/main.pdf#page=153) and the [new bound in Theorem 1](Paper/main.pdf#page=17) have manuscript proofs only. The [formal verification note](Paper/main.pdf#page=438) compares all three statements.

[References](Pseudo-Proofs/references.md) · [Lean dependencies](Lean/External/DEPENDENCIES.md) · [Axiom audit](Lean/Verification/GlobalAudit.lean) · [Build log](Lean/Build.log#L7303-L7318)

### Reading the proof

Start with [Sections 1.3–1.4](Paper/main.pdf#page=18). Two local unitary models on displacement balls of different radii give the preliminary bound. This yields a [polynomial bound for small sections](Paper/main.pdf#page=76). The proof of Theorem 1 uses this estimate directly. Readers following that proof can skip the separate argument for Proposition 1.1 in Chapters 15–17.

The main argument controls the ranks of short words as it passes to subgroups. It then lifts a nonidentity word back to the original group. The word must remain short enough for the local model to apply, yet its support is smaller than the model allows.

| Question | Manuscript | Proof outline |
| --- | --- | --- |
| Where does the alternating group bound enter? | [Lemma 7.3](Paper/main.pdf#page=69) | [Products and transitive groups](Pseudo-Proofs/6_diameter/1_record.md#6_diameter/1_record::lem::small) |
| What limits the number of restrictions at one rank level? | [Proposition 29.23](Paper/main.pdf#page=354) | [Sum of ranks](Pseudo-Proofs/26_ranks/6_charge.md#26_ranks/6_charge::prop::sum) |
| How can a word be lifted through a change of level? | [Proposition 30.10](Paper/main.pdf#page=363) | [Passage between levels](Pseudo-Proofs/27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) |
| How much can the word length grow? | [Proposition 37.5](Paper/main.pdf#page=432) | [Forward iteration](Pseudo-Proofs/34_diameter/2_forward.md#34_diameter/2_forward::prop::forward) |
| Why does the lifted word have too little support? | [Proposition 37.7](Paper/main.pdf#page=433) | [Reverse iteration](Pseudo-Proofs/34_diameter/3_reverse.md#34_diameter/3_reverse::prop::impossible) |
| Where does the exponent come from? | [Section 37.4](Paper/main.pdf#page=434) and [Appendix A](Paper/main.pdf#page=435) | [Uniform diameter bound](Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) |

Open the [offline reader](Pseudo-Proofs/dependencies.html) locally to search by statement, tag or page and explore the [dependency graph](Pseudo-Proofs/dependencies.html?graph=1). Keep `Paper/` and `Pseudo-Proofs/` side by side for the PDF links.

The [148-page manuscript](Paper/archive/148-pages/Paper/main.pdf) and its [offline reader](Paper/archive/148-pages/Pseudo-Proofs/dependencies.html) are archived together. Theorem 1 of that version is Proposition 1.1 of the current manuscript.

## 中文

**有限单群的拟多项式直径界**

**2026 年 12 月 27 日更新。** 给定一个有限单群及其生成集，最坏情况下要用多少个生成元及其逆元，才能写出任意一个群元素？Babai 猜想要求，对每个非阿贝尔有限单群的**任意生成集**，这个长度都不超过群阶对数的某个固定次幂。

[定理 1](Paper/main.pdf#page=17) 以交错群的多项式直径界为前提。假设对所有 $n\ge 5$ 和任意生成集，交错群 $A_n$ 的无向 Cayley 图直径均不超过 $n$ 的某个固定次幂。在这一假设下，本文对任意非阿贝尔有限单群 $G$ 和任意生成集 $S$ 给出以下上界。

$$
\Delta(G,S)\le X^{(\log X)^{1/2+o(1)}},\qquad X=\lceil\log |G|\rceil.
$$

这里 $\Delta(G,S)$ 是用 $S\cup S^{-1}$ 表示各群元素所需的最短词长的最大值。[第 37.4 节](Paper/main.pdf#page=434)证明，对每个固定的 $\varepsilon>0$，都有 $\log\Delta(G,S)\le C_\varepsilon(\log X)^{3/2+\varepsilon}$，其中 $C_\varepsilon$ 与 $G,S$ 无关。$\varepsilon=0$ 的端点情形仍未解决。

### 与已有界的比较

| 结果 | 直径上界 |
| --- | --- |
| [Eberhard，2026 年 12 月 26 日版](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/powergap/PowerGap/Main.lean#L19-L34) | $\exp(O(X^{2511/7511}))$ |
| [命题 7.1（以 CFSG 为前提，Lean 已验证）](Lean/BabaiDiameter/Main.lean#L13-L18) | $X^{O(\log X)}$ |
| [假设 1 下的命题 1.1](Paper/main.pdf#page=153) | $X^{O(\log X/\log\log X)}$ |
| [**假设 1 下的定理 1**](Paper/main.pdf#page=434) | $X^{(\log X)^{1/2+o(1)}}$ |
| [Babai 猜想](https://www.sciencedirect.com/science/article/pii/0097316588900337) | $X^{O(1)}$ |

以二元域上的 $n$ 阶可逆矩阵群为例，其中 $n\ge 3$。若允许把一行加到另一行，高斯消元只需 $O(n^2)$ 步。换成任意生成集后，由于 $X=\Theta(n^2)$，定理 1 给出 $n^{(\log n)^{1/2+o(1)}}$ 的上界。Babai 猜想要求把它进一步降至 $n^{O(1)}$。

### Lean 形式化

**Lean 4.36.0 已验证[命题 7.1](Paper/main.pdf#page=69) 的初步界。** [`BabaiDiameter.diameter`](Lean/BabaiDiameter/Main.lean#L13-L18) 证明，存在统一常数 $C>0$，使任意非阿贝尔有限单群 $G$ 和任意生成集 $S$ 都满足 $\Delta(G,S)\le\exp(C(\log X)^2)$。[`BabaiDiameter.words`](Lean/BabaiDiameter/Main.lean#L24-L28) 给出等价的词长界。

唯一的外部数学前提是[有限单群分类定理（CFSG）](Lean/BabaiDiameter/Classification/Statement.lean#L16-L18)。[假设 1](Lean/BabaiDiameter/Alternating.lean#L20-L38) 已在 Lean 中由 [Thomas–Eberhard 的交错群直径界](Lean/External/diameter/Improved/Main.lean#L101-L106)推出。

**与论文主定理的差距。** Lean 已证明初步界 $X^{O(\log X)}$。[命题 1.1 的中间界](Paper/main.pdf#page=153)和[定理 1 的新界](Paper/main.pdf#page=17)均已有论文证明，尚未形式化。三项结论的对照见[形式化说明](Paper/main.pdf#page=438)。

[参考文献](Pseudo-Proofs/references.md) · [Lean 依赖](Lean/External/DEPENDENCIES.md) · [公理审计](Lean/Verification/GlobalAudit.lean) · [构建日志](Lean/Build.log#L7303-L7318)

### 阅读路线

建议先读[第 1.3–1.4 节](Paper/main.pdf#page=18)。在两个不同半径的位移球上构造局部酉模型，先得到初步界，再推出[小截面的多项式界](Paper/main.pdf#page=76)。定理 1 直接使用这个估计。只读主定理时，可以跳过第 15–17 章对命题 1.1 的独立证明。

证明在逐次取子群时控制短词的秩，随后把一个非平凡元逐层提升回原群。提升后的词仍然足够短，可以应用局部模型给出的支撑下界，但它的支撑却小于这个下界，从而导出矛盾。

| 问题 | 论文 | 分节证明 |
| --- | --- | --- |
| 哪里用到了交错群的多项式界？ | [引理 7.3](Paper/main.pdf#page=69) | [直积与传递置换群](Pseudo-Proofs/6_diameter/1_record.md#6_diameter/1_record::lem::small) |
| 为什么在同一秩层上只能限制有限次？ | [命题 29.23](Paper/main.pdf#page=354) | [秩之和](Pseudo-Proofs/26_ranks/6_charge.md#26_ranks/6_charge::prop::sum) |
| 换层后怎样把词提升回来？ | [命题 30.10](Paper/main.pdf#page=363) | [秩层之间的转换](Pseudo-Proofs/27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) |
| 词长最多能增加多少？ | [命题 37.5](Paper/main.pdf#page=432) | [正向迭代](Pseudo-Proofs/34_diameter/2_forward.md#34_diameter/2_forward::prop::forward) |
| 为什么提升后的词支撑过小？ | [命题 37.7](Paper/main.pdf#page=433) | [反向提升](Pseudo-Proofs/34_diameter/3_reverse.md#34_diameter/3_reverse::prop::impossible) |
| 新指数从何而来？ | [第 37.4 节](Paper/main.pdf#page=434)和[附录 A](Paper/main.pdf#page=435) | [一致直径界](Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) |

在本地打开[离线阅读器](Pseudo-Proofs/dependencies.html?lang=zh)，可以按标题、标签或页码搜索，也可以在[交互式依赖图](Pseudo-Proofs/dependencies.html?lang=zh&graph=1)中追溯前提。请保持 `Paper/` 和 `Pseudo-Proofs/` 两个目录并列，以便跳转到论文对应页。

[148 页旧稿](Paper/archive/148-pages/Paper/main.pdf)及其[离线阅读器](Paper/archive/148-pages/Pseudo-Proofs/dependencies.html?lang=zh)已一同归档。旧稿的定理 1 对应现稿的命题 1.1。

Questions and corrections · 问题与建议请联系 [ye481@purdue.edu](mailto:ye481@purdue.edu)。
