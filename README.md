# A Quasipolynomial Diameter Bound for Finite Simple Groups

**Xuda Ye** · Department of Mathematics, Purdue University

[318-page manuscript](Paper/main.pdf) · [Reading guide](Paper/README.md) · [Proof outline](Pseudo-Proofs/README.md) · [Section map](Paper/PROOF-MAP.md) · [Lean formalization](#lean-formalization) · [BibTeX](citation.bib) · [中文](#中文)

## English

**28 December 2026.** How many letters from a generating set $S$ and its inverses suffice to express every element of a finite group $G$? The least such bound is the undirected Cayley diameter $\Delta(G,S)$. Write $\Delta(G)$ for its maximum over generating sets. All logarithms are natural.

**[Proposition 1](Paper/main.pdf#page=17) (Thomas and Eberhard).** There is an absolute constant $c$ such that $\Delta(A_n)\le n^c$ for every $n\ge5$.

**[Theorem 1](Paper/main.pdf#page=17).** Let $G$ be a nonabelian finite simple group and $S$ any generating set of $G$. Put $X=\lceil\log |G|\rceil$. Then

$$
\Delta(G,S)\le X^{O((\log X)^{1/2})}.
$$

Equivalently, there is an absolute constant $C$ such that

$$
\log\Delta(G,S)\le C(\log X)^{3/2}.
$$

The [proof](Paper/main.pdf#page=305) gives the fixed exponent $3/2$. It uses Proposition 1 and the classification of finite simple groups as known theorems. Replacing $3/2$ by $1$ would give $\Delta(G,S)\le X^C$, the still open [conjecture of Babai](https://www.sciencedirect.com/science/article/pii/0097316588900337).

### Comparison with earlier bounds

| Result for all nonabelian finite simple groups | Diameter bound |
| --- | --- |
| [Eberhard, 26 December 2026](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/powergap/PowerGap/Main.lean#L19-L34) | $\exp(O(X^{2511/7511}))$ |
| [Lean proof assuming CFSG](Lean/BabaiDiameter/Main.lean#L13-L18) | $X^{O(\log X)}$ |
| [446-page edition, assuming the alternating group bound](Paper/archive/446-pages/Paper/main.pdf#page=434) | $X^{O_\varepsilon((\log X)^{1/2+\varepsilon})}$ for each fixed $\varepsilon>0$ |
| [**Theorem 1, unconditional**](Paper/main.pdf#page=305) | $X^{O((\log X)^{1/2})}$ |
| Babai’s conjecture | $X^{O(1)}$ |

For instance, consider the invertible $n\times n$ matrices over the field of two elements, with $n\ge3$. Gaussian elimination takes $O(n^2)$ elementary row additions. With **arbitrary generators**, Theorem 1 gives $n^{O((\log n)^{1/2})}$ since $X=\Theta(n^2)$. Babai’s conjecture would give $n^{O(1)}$.

### Lean formalization

**Lean 4.36.0 proves the bound with exponent $2$.** [`BabaiDiameter.diameter`](Lean/BabaiDiameter/Main.lean#L13-L18) gives $\log\Delta(G,S)\le C(\log X)^2$ uniformly in $G$ and $S$. [`BabaiDiameter.words`](Lean/BabaiDiameter/Main.lean#L24-L28) gives the corresponding word-length bound. The [classification of finite simple groups (CFSG)](Lean/BabaiDiameter/Classification/Statement.lean#L16-L18) is the only external mathematical hypothesis.

The formalization [derives the alternating group bound](Lean/BabaiDiameter/Alternating.lean#L20-L38) from the [Thomas–Eberhard estimate](Lean/External/diameter/Improved/Main.lean#L101-L106) $C_0n^{18}$. The improvement from $2$ to $3/2$ in Theorem 1 has a manuscript proof and remains to be formalized.

[Formal verification note](Paper/main.pdf#page=309) · [References](Pseudo-Proofs/references.md) · [Lean dependencies](Lean/External/DEPENDENCIES.md) · [Axiom audit](Lean/Verification/GlobalAudit.lean) · [Build log](Lean/Build.log#L7303-L7318)

### Reading the proof

Start with [Sections 1.3–1.4](Paper/main.pdf#page=18). The proof compares generating sets, controls the ranks of short words under restriction and lifts a nonidentity element back to the original group. The lifted word is short enough for the local model to apply, but its support falls below the model’s lower bound.

| Question | Manuscript | Proof outline |
| --- | --- | --- |
| Where does the alternating group bound enter? | [Lemma 7.3](Paper/main.pdf#page=57) | [Products and transitive groups](Pseudo-Proofs/6_diameter/1_record.md#6_diameter/1_record::lem::small) |
| How do we compare generating sets? | [Definition 25.2](Paper/main.pdf#page=216) | [Choice of weight](Pseudo-Proofs/25_comparison/1_weight.md#25_comparison/1_weight::def::weight) |
| What limits restrictions at one rank level? | [Proposition 27.23](Paper/main.pdf#page=239) | [Sum of ranks](Pseudo-Proofs/26_ranks/6_charge.md#26_ranks/6_charge::prop::sum) |
| How can a word be lifted through a change of level? | [Proposition 28.10](Paper/main.pdf#page=248) | [Passage between levels](Pseudo-Proofs/27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) |
| How much can the word length grow? | [Lemma 36.6 and Proposition 36.7](Paper/main.pdf#page=303) | [Forward iteration](Pseudo-Proofs/34_diameter/2_forward.md#34_diameter/2_forward::prop::forward) |
| Why does the lifted word have too little support? | [Proposition 36.9](Paper/main.pdf#page=304) | [Reverse iteration](Pseudo-Proofs/34_diameter/3_reverse.md#34_diameter/3_reverse::prop::impossible) |
| Where does the exponent $3/2$ come from? | [Section 36.4](Paper/main.pdf#page=305) and [Appendix A](Paper/main.pdf#page=306) | [Uniform diameter bound](Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) |

Open the [offline reader](Pseudo-Proofs/dependencies.html) locally to search by statement, tag or page and explore the [dependency graph](Pseudo-Proofs/dependencies.html?graph=1). Keep `Paper/` and `Pseudo-Proofs/` side by side for the PDF links.

**Earlier editions** · [446-page PDF](Paper/archive/446-pages/Paper/main.pdf) and [reader](Paper/archive/446-pages/Pseudo-Proofs/dependencies.html) · [148-page PDF](Paper/archive/148-pages/Paper/main.pdf) and [reader](Paper/archive/148-pages/Pseudo-Proofs/dependencies.html)

## 中文

**有限单群的拟多项式直径界**

**2026 年 12 月 28 日更新。** 给定有限群 $G$ 和生成集 $S$，至少允许用多少个来自 $S\cup S^{-1}$ 的字母，才能写出群中的任意元素？这个数就是无向 Cayley 图的直径 $\Delta(G,S)$。记 $\Delta(G)$ 为它在所有生成集上的最大值。下文均取自然对数。

**[命题 1](Paper/main.pdf#page=17)（Thomas 和 Eberhard）。** 存在绝对常数 $c$，使得对每个 $n\ge5$，都有 $\Delta(A_n)\le n^c$。

**[定理 1](Paper/main.pdf#page=17)。** 设 $G$ 为非阿贝尔有限单群，$S$ 为其任意生成集，令 $X=\lceil\log |G|\rceil$。则

$$
\Delta(G,S)\le X^{O((\log X)^{1/2})}.
$$

等价地，存在绝对常数 $C$，使得

$$
\log\Delta(G,S)\le C(\log X)^{3/2}.
$$

[第 36.4 节的证明](Paper/main.pdf#page=305)给出了固定指数 $3/2$，用到的命题 1 和有限单群分类定理都是已知结果。若能把第二个不等式中的 $3/2$ 降到 $1$，就得到 $\Delta(G,S)\le X^C$，即尚未解决的 [Babai 猜想](https://www.sciencedirect.com/science/article/pii/0097316588900337)。

### 与已有界的比较

| 适用于所有非阿贝尔有限单群的结果 | 直径上界 |
| --- | --- |
| [Eberhard，2026 年 12 月 26 日版](https://github.com/seaneberhard/finitary-gromov-lean/blob/f707bada76d75802e905ea557ca57d7bdc76d298/powergap/PowerGap/Main.lean#L19-L34) | $\exp(O(X^{2511/7511}))$ |
| [以 CFSG 为前提的 Lean 证明](Lean/BabaiDiameter/Main.lean#L13-L18) | $X^{O(\log X)}$ |
| [446 页版，以交错群的多项式界为前提](Paper/archive/446-pages/Paper/main.pdf#page=434) | 对每个固定的 $\varepsilon>0$，有 $X^{O_\varepsilon((\log X)^{1/2+\varepsilon})}$ |
| [**定理 1，无条件**](Paper/main.pdf#page=305) | $X^{O((\log X)^{1/2})}$ |
| Babai 猜想 | $X^{O(1)}$ |

以二元域上的 $n$ 阶可逆矩阵群为例，其中 $n\ge3$。若允许把一行加到另一行，高斯消元只需 $O(n^2)$ 步。换成**任意生成集**后，由于 $X=\Theta(n^2)$，定理 1 给出 $n^{O((\log n)^{1/2})}$ 的上界。Babai 猜想要求把它进一步降至 $n^{O(1)}$。

### Lean 形式化

**Lean 4.36.0 已验证指数为 $2$ 的界。** [`BabaiDiameter.diameter`](Lean/BabaiDiameter/Main.lean#L13-L18) 证明了对 $G,S$ 一致成立的 $\log\Delta(G,S)\le C(\log X)^2$。[`BabaiDiameter.words`](Lean/BabaiDiameter/Main.lean#L24-L28) 给出相应的词长界。唯一的外部数学前提是[有限单群分类定理（CFSG）](Lean/BabaiDiameter/Classification/Statement.lean#L16-L18)。

交错群的多项式界已在 Lean 中由 [Thomas 和 Eberhard 的估计](Lean/External/diameter/Improved/Main.lean#L101-L106) $C_0n^{18}$ [推出](Lean/BabaiDiameter/Alternating.lean#L20-L38)。定理 1 将指数从 $2$ 降至 $3/2$ 的部分已有论文证明，尚未形式化。

[形式化说明](Paper/main.pdf#page=309) · [参考文献](Pseudo-Proofs/references.md) · [Lean 依赖](Lean/External/DEPENDENCIES.md) · [公理审计](Lean/Verification/GlobalAudit.lean) · [构建日志](Lean/Build.log#L7303-L7318)

### 阅读路线

建议先读[第 1.3–1.4 节](Paper/main.pdf#page=18)。证明先比较不同生成集，在逐次取子群时控制短词的秩，再把一个非平凡元逐层提升回原群。提升后的词仍然足够短，可以应用局部模型给出的支撑下界，但它的支撑却小于这个下界，从而导出矛盾。

| 问题 | 论文 | 分节证明 |
| --- | --- | --- |
| 哪里用到了交错群的多项式界？ | [引理 7.3](Paper/main.pdf#page=57) | [直积与传递置换群](Pseudo-Proofs/6_diameter/1_record.md#6_diameter/1_record::lem::small) |
| 怎样比较不同生成集？ | [定义 25.2](Paper/main.pdf#page=216) | [权重的选择](Pseudo-Proofs/25_comparison/1_weight.md#25_comparison/1_weight::def::weight) |
| 怎样控制同一秩层上的限制次数？ | [命题 27.23](Paper/main.pdf#page=239) | [秩之和](Pseudo-Proofs/26_ranks/6_charge.md#26_ranks/6_charge::prop::sum) |
| 换层后怎样把词提升回来？ | [命题 28.10](Paper/main.pdf#page=248) | [秩层之间的转换](Pseudo-Proofs/27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) |
| 词长最多能增加多少？ | [引理 36.6 和命题 36.7](Paper/main.pdf#page=303) | [正向迭代](Pseudo-Proofs/34_diameter/2_forward.md#34_diameter/2_forward::prop::forward) |
| 为什么提升后的词支撑过小？ | [命题 36.9](Paper/main.pdf#page=304) | [反向提升](Pseudo-Proofs/34_diameter/3_reverse.md#34_diameter/3_reverse::prop::impossible) |
| 固定指数 $3/2$ 从何而来？ | [第 36.4 节](Paper/main.pdf#page=305)和[附录 A](Paper/main.pdf#page=306) | [一致直径界](Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) |

在本地打开[离线阅读器](Pseudo-Proofs/dependencies.html?lang=zh)，可按标题、标签或页码搜索，也可在[交互式依赖图](Pseudo-Proofs/dependencies.html?lang=zh&graph=1)中追溯前提。请保持 `Paper/` 和 `Pseudo-Proofs/` 两个目录并列，以便跳转到论文对应页。

**历史版本** · [446 页旧稿](Paper/archive/446-pages/Paper/main.pdf)及其[阅读器](Paper/archive/446-pages/Pseudo-Proofs/dependencies.html?lang=zh) · [148 页旧稿](Paper/archive/148-pages/Paper/main.pdf)及其[阅读器](Paper/archive/148-pages/Pseudo-Proofs/dependencies.html?lang=zh)

Questions and corrections · 问题与建议请联系 [ye481@purdue.edu](mailto:ye481@purdue.edu)。
