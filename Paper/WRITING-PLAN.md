# 有限单群直径界的写作与审读记录

2026 年 12 月 28 日 · [正文](main.tex) · [总纲](overview.tex) · [逐节对照](PROOF-MAP.md) · [编译与独立预览](README.md#building-the-previews)

本版共 13 编、36 章。第 1 章陈述结果并解释证明思路。第 2–36 章的 143 节与[证明源](../Pseudo-Proofs/README.md)的 143 个编号文件逐一对应。正文有 390 个证明。交错群命题的推导在 [§7.1](chapters/07-diameter.tex)，主定理的证明在 [§36.4](chapters/36-diameter.tex)。

## 主结果

[§1.1](chapters/01-introduction.tex) 先定义无向词直径 $\Delta(G,S)$ 和所有生成集上的最大值 $\Delta(G)$，再依次给出命题与定理。交错群命题采用 Thomas 的论证和 Eberhard 的[形式化证明](https://github.com/seaneberhard/alternating-diameter-lean/blob/cbf53a612b7e1b69a4e7524b0772108b6903a3a3/diameter/Improved/Main.lean#L101-L106)。

**Proposition 1 (Thomas and Eberhard).** There is an absolute constant $c$ such that $\Delta(A_n)\le n^c$ for every $n\ge5$.

**Theorem 1.** Let $G$ be a nonabelian finite simple group and $S$ any generating set of $G$. Put $X=\lceil\log |G|\rceil$. Then

$$
                \Delta(G,S)\le X^{O((\log X)^{1/2})}.
$$

Equivalently, there is an absolute constant $C$ such that

$$
                \log\Delta(G,S)\le C(\log X)^{3/2}.
$$

Replacing the exponent $3/2$ in the second inequality by $1$ gives $\Delta(G,S)\le X^C$, the bound conjectured by Babai.

主定理对群和生成集无附加假设，常数一致。[附录 B](appendices/b-inputs.tex) 标出分类定理、交错群界和其他外部结果的使用位置。[形式化说明](verification.tex) 单独列出以分类定理为前提的 $\log\Delta\le C(\log X)^2$ 形式化结果。固定指数 $3/2$ 的证明见本稿及 [PP 34·4](../Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main)。

## 正文的证明路线

表中左列为论文章号，第二列为证明源编号。PP 1·4 在 §8.3 引入测量和信息量，先于中心化子链的证明。旧稿的两个中间直径界不再作为证明步骤。

| 正文 | PP | 主题 | 关键步骤 |
| --- | --- | --- | --- |
| [1](chapters/01-introduction.tex)–[8](chapters/08-traces.tex) | 1–7 | 词度量、位移、局部酉模型与单截面 | 从 [Proposition 1](../Pseudo-Proofs/6_diameter/1_record.md#6_diameter/1_record::prop::alternating) 和已有的一般界取得小因子直积及传递置换群的多项式界。说明[局部模型](../Pseudo-Proofs/2_models/7_compression.md#2_models/7_compression::thm::local_model)为何只需局部体积与正规子群条件。 |
| [9](chapters/09-soluble.tex)–[16](chapters/16-closures.tex) | 8–16 | 可解样本、支撑、矩估计与导长 | 将[中心化子链引理](../Pseudo-Proofs/7_local/3_chains.md#7_local/3_chains::lem::quotient_chain)用于[模中心的检测](../Pseudo-Proofs/8_soluble/2_short.md#8_soluble/2_short::lem::conjugate_tests)，列清[矩估计](../Pseudo-Proofs/13_moments/3_detection.md)的半径与误差。 |
| [17](chapters/17-extraction.tex)–[22](chapters/22-exclusion.tex) | 17–23 | 交换集、测量与返回 | 分开说明长模型和短模型的用途，再证明[两个尺度上的可解样本排除](../Pseudo-Proofs/23_soluble/3_exclusion.md)。 |
| [23](chapters/23-flags.tex)–[28](chapters/28-compression.tex) | 24–27 | 不变旗、相对密度与秩 | 固定[势函数](../Pseudo-Proofs/25_comparison/1_weight.md)，只按自然维数筛选大因子。用[秩和估计](../Pseudo-Proofs/26_ranks/6_charge.md)限制同层次数，并交代[换层时的回传](../Pseudo-Proofs/27_compression/5_transfer.md)。 |
| [29](chapters/29-orbit.tex)–[30](chapters/30-growth.tex) | 28 | 多项式半径内的起步 | 先独立证明[初始体积界](../Pseudo-Proofs/28_start/9_growth.md)，再用于极值对，得到 $k>K^{.524}$。 |
| [31](chapters/31-selection.tex)–[35](chapters/35-coordinate.tex) | 29–33 | 单个轨道上的模型和检测 | 排除大[可解陪集](../Pseudo-Proofs/30_models/9_cosets.md)，用[两次矩估计](../Pseudo-Proofs/31_screen/1_obstruction.md)证明体积检验通过后必有进展。小自然维数在此单独结束。 |
| [36](chapters/36-diameter.tex) | 34 | 两项体积检验、换层与反向提升 | 用[任意前缀的估计](../Pseudo-Proofs/34_diameter/2_forward.md#34_diameter/2_forward::lem::prefix)保证每一步都在模型范围内，再把[末层非平凡元](../Pseudo-Proofs/34_diameter/3_reverse.md)传回母群，导出支撑矛盾。 |

## 指数与长度

[附录 A](appendices/a-exponent.tex) 核对两次迭代的常数和指数。取 $Z=\lceil\log |G|\rceil$、$B_0=\log Z$、$\ell=1+\log(1+B_0)$，内部取 $K=\log\lceil\exp(B_0\ell)\rceil$。代入 $v=K^{.4999}$ 与 $L=K^{.5004}$ 后，

$$
            Kv\ell+K^2/L=K^{1.4999}\ell+K^{1.4996}
                          =O(B_0^{3/2}).
$$

最后把 $Z$ 写回定理中的 $X$。全文无需把指数从 $3/2+\varepsilon$ 取极限。

第 30 章从多项式半径内的初始体积得到 $k>K^{.524}$。第 36 章对每一段迭代前缀分别统计两种检验的失败次数。两项同时失败时，只计实际选择的更新。正向迭代中固定秩层内的限制次数由 §27.6 控制。反向迭代在每次换层时用一次 §28.5，最后得到 $o(nK^{-1.01})$ 的秩上界，与 §25.2 的支撑下界矛盾。

## 审读与版本

- 每一章写完后均由独立审查者对照证明源和上游引理审读，修订后再按章组复核。跨章复核另查位移与词长、两个模型的定义域、秩与体积估计的适用范围以及逆向提升。两份附录及三个索引分别核对。这些是稿件审读记录，不能代替机器核验。
- [逐节对照](PROOF-MAP.md) 从主定理反向追踪到全部 554 个数学条目。其中有 390 个带证明的结果、141 个定义和 23 项局部设定。局部设定在对应的引理或章节内使用。证明内的一处带编号不等式随其所属引理计入阅读器，12 个文献条目另列。
- 独立预览在 `build/preview-fixed/` 中。正文、总纲、前两编阅读本分别是 `manuscript.pdf`、`outline.pdf` 和 `preliminary.pdf`。同目录的 `reader.html` 以本版 `pages.json` 定位正文。
- [313 页正文](main.pdf)、[页码表](pages.json)和[离线阅读器](../Pseudo-Proofs/dependencies.html)使用同一套章号和页码。正文印刷页码加 16 即为 PDF 页序。
- [446 页旧稿](archive/446-pages/Paper/main.pdf)、[旧页码表](archive/446-pages/Paper/pages.json)和[原版阅读器](archive/446-pages/Pseudo-Proofs/dependencies.html)已配套归档，可用[当时的源码](https://github.com/xuda-ye-math/Babai-Diameter/tree/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab)重现。

## 历史版本

<details>
<summary>446 页版的编排记录（旧章号）</summary>


以下保留 [原版证明源](https://github.com/xuda-ye-math/Babai-Diameter/tree/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs) 的章节、参数及核对记录，供对照 [446 页版 PDF](archive/446-pages/Paper/main.pdf)。它们描述的是此前的 $3/2+\varepsilon$ 版本。

2026 年 12 月 27 日 · [正文入口](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/main.tex) · [全书总纲](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/overview.tex) · [逐节对照](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/PROOF-MAP.md) · [PP 主定理](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main)

**446 页版已完成第 18–37 章。** 该版主定理在 [§1.1](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/01-introduction.tex)，证明止于 [§37.4](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/37-diameter.tex)。新增的 20 章有 137 节、525 个数学条目和 366 个证明。以下按成稿说明依赖和复核路径。

**两条阅读路径。** 先读第 1–7 章，取得初步界和小截面的多项式代价。第 8–14 章提供两条路线共用的工具。要读中间界，接第 15–17 章。要读主定理，从共用工具直接进入第 18–37 章。

正文、总纲和计划共用一套章号。下文的 §30.5 指论文第 30 章第 5 节，PP 27·5 指证明源文件。论文第 1 章为导论。PP 1–21 的编号通常加一得到论文章号，PP 22 拆成三章，PP 23–34 则加三。总纲从同一批章文件读取标题，逐节对照从正文中的来源注释生成。

### 1. 446 页版的三个终点

设 $G$ 是非阿贝尔有限单群，$S$ 是任意生成集，$X=\lceil\log |G|\rceil$。直径按 $S\cup S^{-1}$ 的无向词度量计算。论文统一使用[交错群多项式界](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/6_diameter/1_record.md#6_diameter/1_record::as::alternating)，并在使用分类、表示论与置换群结果处给出文献和适用条件。

| 结论 | 论文位置 | 当前证据 |
| --- | --- | --- |
| $\log\Delta(G,S)=O((\log X)^2)$ | [命题 7.1 与 §7.5](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/07-diameter.tex) | PP 6·5，正文已有证明。[Lean 4.36.0](../Lean/BabaiDiameter/Main.lean) 已在显式 CFSG 前提下证明这个结论，并[导出交错群的多项式界](../Lean/BabaiDiameter/Alternating.lean)。 |
| $\log\Delta(G,S)=O((\log X)^2/\log\log X)$ | [命题 1.1](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/01-introduction.tex) 与 [§17.3](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/17-order.tex) | PP 16·3，正文已有证明。未作 Lean 验证。 |
| $\log\Delta(G,S)\le C_\varepsilon(\log X)^{3/2+\varepsilon}$ | [定理 1 与 §1.4](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/01-introduction.tex)、[§37.4](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/37-diameter.tex) | PP 34·4，正文已有证明。[附录 A](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/appendices/a-exponent.tex) 汇总指数和字长估计。未作 Lean 验证。 |

第三行是 446 页版的主定理。对每个固定的 $\varepsilon>0$，常数 $C_\varepsilon$ 同时适用于所有 $G,S$。§37.4 对同一 $X$ 下的群和生成集取最大值，给出只依赖 $X$ 的误差 $e_X\to0$，从而得到 $X^{(\log X)^{1/2+o(1)}}$。这里没有取 $\varepsilon=0$，也没有得到 Babai 猜想要求的多项式界。

### 2. 全书编排与篇幅

| 编 | 论文章 | PP | 这一编解决的问题 | 新主线所用数学条目 |
| --- | --- | --- | --- | ---: |
| I | [1](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/01-introduction.tex)–[4](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/04-support.tex) | 1–3 | 怎样从词长得到位移球、局部酉模型和支撑估计？ | 69 |
| II | [5](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/05-sections.tex)–[7](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/07-diameter.tex) | 4–6，14·1 首引理 | 怎样控制截面提升、中心化子和两次矩估计，进而支付小截面的代价？ | 73 |
| III | [8](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/08-traces.tex)–[10](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/10-commuting.tex) | 7–9 选用 | 从迹间隙和可解群中能抽取哪些短的交换元？ | 42 |
| IV | [11](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/11-rank.tex)–[14](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/14-tests.tex) | 10–13 选用 | 秩、支撑和允许例外差的矩估计怎样沿限制传递？ | 55 |
| V | [15](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/15-extremum.tex)–[17](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/17-order.tex) | 14·1 余部至 16·3 | 在旧的权函数下，如何通过多个单因子的阶下降完成中间界？ | 0 |
| VI | 18–20 | 17–19 | 怎样用短词和轨道上的信息控制导出长度？ | 110 |
| VII | 21–22 | 20–21 | 怎样同时修正多个作用，得到正规闭包可解的短非平凡元？ | 69 |
| VIII | 23–25 | 22 | 怎样在同一基下同时取得相位、列和中心化子检验？ | 89 |
| IX | 26–27 | 23–24 | 怎样排除过大的子群体积，并从旗的各层回到整个空间？ | 67 |
| X | 28–30 | 25–27 | 为什么一个秩层只能限制有限次，换层后怎样返回？ | 72 |
| XI | 31–32 | 28–29 | 小体积时怎样走一步？其余情形怎样统一选择谱投影？ | 42 |
| XII | 33–35 | 30–32 | 如何缩小模型，在单一坐标模可解根后控制中心化子？ | 56 |
| XIII | 36–37 | 33–34 | 如何完成增长检验、正向迭代、反向提升和指数换算？ | 20 |

计数按 [PP 34·4](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/34_diameter/4_diameter.md) 逐条回溯显式引用，局部不等式归入所属证明。新主线覆盖 195 个编号文件、764 个数学条目，另有 14 个文献条目。其中 58 个旧文件贡献 239 个数学条目，新增 137 个文件的 525 个条目全部可达。这些数字衡量依赖范围，不能当作已完成的证明比例。仅按条目计数会低估若干长证明的工作量。

**独立预览。** 全稿共 446 页，题页、序言和目录占 16 页。正文第 1–17 章占印刷页 1–137，第 18–37 章占印刷页 138–418。附录、形式化说明、文献和索引占印刷页 419–430。正文的 PDF 页序等于印刷页码加 16。改动版面后以独立阅读本的页码表为准。

### 3. 旧稿的取舍

- [§7.6](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/07-diameter.tex) 单独收录 [PP 14·1 的首引理](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections)。它把记录序列上的估计换成统一的 $Q=X^{C_0}$。须同时给出小因子直积与传递置换群的界。原 PP 同文件的自然维数估计留在 §15.1。
- 第 8–14 章保留旧证明需要的完整内容。只读新主线时，可以跳过 §10.4、§10.6–10.10 和 §13.3。§12.4 只需 [repair](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/11_support/4_descent.md#11_support/4_descent::lem::repair)。其余部分使用的文件见[逐节对照](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/PROOF-MAP.md)。
- [第 V 编](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/15-extremum.tex) 保留完整证明，适合作为独立阅读终点。其权函数、批次和终止对在本编局部使用。第 X 编重新定义极值问题，从初步界和 §7.6 开始。
- 引言先给出定理 1，再用同一个 $\mathrm{PSL}_n(2)$ 例子比较三个指数。§37.3–37.4 给出返回论证与最终的指数换算。附录 A 分别计算权函数三项的上界、正向字长代价和反向秩估计的余量。

### 4. 新增二十章的依赖与结论

下表只列对其他**新章**的直接依赖，数字均为论文章号。旧章的逐项引用在 [PP 阅读器](archive/446-pages/Pseudo-Proofs/dependencies.html) 中查。右列链接指向各章对应的 PP 终点，逐节对照中的链接可定位原文行号。

| 论文章与 TeX | PP | 直接前章 | 本章的结论与审读重点 |
| --- | --- | --- | --- |
| [18 有理移位与短代表](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/18-shifts.tex) | 17 | 无 | 由整投影和多线性检测得到[幂零导出子群的短代表](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/17_shifts/8_tail.md)。交代轨道大小、指数和词长的依赖。 |
| [19 共同幂](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/19-phases.tex) | 18 | 18 | 把各轴相位放到同一商点集上，证明[共同幂生成正规幂零子群](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/18_phases/9_hall.md)。写出取纤维前后的质量。 |
| [20 轨道与导出长度](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/20-nilpotent.tex) | 19 | 18 | 从相对下中心列的层数到[局部模的导出长度](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/19_nilpotent/9_axes.md)，再从[少量整张表](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/19_nilpotent/10_orbits.md)恢复全群的界。 |
| [21 矩形上的同步修正](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/21-rectangles.tex) | 20 | 无 | 谱截断和熵估计后，在多条轴上[同时选点和修正](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/20_rectangles/5_corrections.md)。写明每次排除的集合依赖哪些先前选择。 |
| [22 可解正规闭包](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/22-normal-closures.tex) | 21 | 18–21 | 从短证据构造[非平凡元](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/21_closures/10_return.md)，说明在哪个大群中取正规闭包，以及为何其幂零类至多为二。 |
| [23 交换族与中心化子](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/23-centralizer-tests.tex) | 22·1–7 | 18、21 | 在嵌套的半径范围内取得[可继续使用的生成字母与中心化子检验](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/22_caps/7_activity.md)。列出字母数量和损失。 |
| [24 共同抽样分布](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/24-sampling.tex) | 22·8–13 | 21、23 | 同一分布先服务于多个酉作用，再对标签取限制，保持[移位后的谱投影控制](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/22_caps/13_measurements.md)。 |
| [25 相位与列的联合恢复](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/25-phase-recovery.tex) | 22·14–20 | 21、23、24 | 从条件均值、解码和覆盖数推出[同一基下的联合数据](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/22_caps/20_phases.md)。分清独立抽样和给定前缀后的条件抽样。 |
| [26 子群体积上界](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/26-volume.tex) | 23 | 21–25 | 沿删列和重新选取标量的过程，证明[首次越过体积上界不可能](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/23_return/8_crossing.md)。两个取纤维步骤分别计算损失。 |
| [27 沿不变旗返回](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/27-flags.tex) | 24 | 22 | 对可解与非可解投影分别作修正，再给出[同时适用于整条旗的返回估计](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/24_flags/7_reversal.md)。输出一个词，控制所有原空间。 |
| [28 新极值问题](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/28-comparison.tex) | 25 | 22、27 | 分开群阶、维数和生成集大小的代价，建立母群与截面的模型半径、完美子群嵌套和[返回估计](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/25_comparison/7_flags.md)。 |
| [29 一个秩层的损失](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/29-rank-levels.tex) | 26 | 28 | 用[总秩不等式](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/26_ranks/6_charge.md)限制本层可计入的限制次数。最后的[核检验](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/26_ranks/7_trials.md)或者贡献足够大的秩，或者给出降阶数据。 |
| [30 换秩层](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/30-compression.tex) | 27 | 28、29 | 用[同一个样本](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/27_compression/5_transfer.md)同时构造下一层的输入和反向提升。两个轨道大小分支都要验证非平凡性。 |
| [31 小初始体积](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/31-small-volume.tex) | 28·0–5 | 28–30 | 从两种半径的可解子群界到内作用，再给出[小体积时的一步](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/28_small/5_step.md)。§31.1 对应 PP 28·0。 |
| [32 局部模型中的选择](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/32-selection.tex) | 29 | 21、23、24 | 证明[共同谱投影的选择定理](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/29_selection/10_selection.md)。任意集合的限制和交换族必须使用同一对投影。 |
| [33 两种半径的可解子集](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/33-soluble-subsets.tex) | 30 | 22、32 | 由熵增与正规闭包归纳得到[两种体积范围的估计](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/30_exclusion/8_windows.md)，标明何处只使用局部体积。 |
| [34 缩小模型](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/34-reduced-models.tex) | 31 | 28 | 在原坐标上缩短共轭元，再建模。给出[两种缩小参数的适用区间](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/31_models/3_reduced.md)，逐一检验半径和迹间隙。 |
| [35 单坐标](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/35-coordinate.tex) | 32 | 28–30、33、34 | 从短差重新生成群并重选坐标。[共同中心化子条件](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/32_coordinate/6_images.md)推出模可解根后像的对数大小至多为 $f/(4k^2)$。 |
| [36 增长与矩矛盾](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/36-growth.tex) | 33 | 23、26、28、29、31、33–35 | 增长检验作用于完整的标签群。单一坐标提供两个模型和矩矛盾，最后合并小体积分支，得到[每个适用范围的一步](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/33_tests/4_moments.md)。 |
| [37 一致直径界](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/37-diameter.tex) | 34 | 28–31、35、36 | 在平坦区间换层，证明[正向可持续](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/34_diameter/2_forward.md)，[反向带回非平凡元](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/34_diameter/3_reverse.md)，最后[恢复实际群阶](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/34_diameter/4_diameter.md)。 |

### 5. 交叉审读次序

从 [§37.4](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/37-diameter.tex) 倒读至 §37.1，先核对 §30.5 的双向估计和 §36.4 的量词。再按下表检查各处输入。正文中的证明仍然按正向依赖排列。

| 次序 | 章节 | 核对内容 |
| --- | --- | --- |
| 1 | 18、21，接 19、20、22 | 把 §19.9、§20.9–20.10 和 §21.5 用在 §22.6 的同一矩形上。核对各轴的作用、轨道、质量、幂次和字长范围。 |
| 2 | 23–25、27 | 检查共同分布、两次谱截断和换基后的误差。另查第 27 章对整条旗的结论如何使用第 22 章。 |
| 3 | 28–31 | 把极值问题、秩层、双向换层与小体积分支连起来。§30.5 给出的样本必须先于稳定子群的选择。 |
| 4 | 26、32–35 | 分别核对子群体积、共同谱投影和缩小模型。按第 6 节列出的四个范围代入。 |
| 5 | 36、37 | 检验成立时给出一步，失败时更换生成集。沿实际产生的子群链反推，核对同一个词的字长和支撑。 |
| 6 | 第 1 章、摘要和附录 | 确认定理、例子、比较表和证明的量词一致。446 页版在 §1.1 将交错群界列为假设 1，局部反设分别在 §36.4 和 §37.3 排除。新版改为已知的 Proposition 1，随后直接陈述无条件的 Theorem 1。 |

### 6. 关键估计

#### 两个尺度与三个代价

以 [PP 25·1](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/25_comparison/1_weight.md) 为准。在 §37.4 令 $Z_b$ 等于定理中的 $X$，并将局部参数改记为 $X_{\mathrm{int}}$。此前第 X–XIII 编局部使用

$$
X=\lceil Z_b^{1+\log(1+\log Z_b)}\rceil,\quad
K=\log X,\quad \delta=\tfrac12-500t,\quad w=K^\delta,\quad L=K^{\delta+2t}.
$$

先固定 $0<t\le\min(10^{-6},\varepsilon/1000)$，再选与 $t$ 有关的常数，最后才让 $Z_b$ 趋于无穷。对每个 $T,J$ 写 $b=\log|T|$、$u=\log|J|$。分别保留阶、维数和生成集大小的三项，证明

$$
\Phi(T,u)=100R\frac K w(K+\log b)
  +2^{40}RK\min\{\log n_T,10w\}
  +\frac K L(K-\log u)
  \ll_t K^{2-\delta}.
$$

极值法反设的是 $D_0(J)>\exp\Phi(T,u)$。先取违反者中群阶最小的群，再在这个群中最大化加权位移常数。这个反设和 [PP 33·1 的局部反设](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/33_tests/1_growth.md#33_tests/1_growth::as::flat) 分别由 §37.3 和 §36.4 排除。

#### 体积与检验

按母群的 $h=\log|S|$、$k=\log h$ 分情况。限制到当前的 $(\Gamma,Y)$ 后，标签集记作 $\Sigma$，$f=\log|\Sigma|$ 可以变化。用最初的 $k$ 选定区间，避免在迭代中换用 $\log f$。

| $k$ 的范围 | 模型与步骤 | 需核对的检验 |
| --- | --- | --- |
| $k\le K^{0.5+100t}$ | [§31.6](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/28_small/5_step.md) | 只用第一族检验。第一个不等式提供 $\log\lvert\Sigma^U\rvert\le 2f$。 |
| $K^{0.5+100t}<k\le K^{0.75+400t}$ | [§33.8](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/30_exclusion/8_windows.md)、[§34.3](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/31_models/3_reduced.md) | 使用缩小参数，检验两族不等式。 |
| $K^{0.75+400t}<k<K^{1-250t}$ | [§35.1](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/32_coordinate/1_windows.md) 与 [§36.1](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/33_tests/1_growth.md) | 以步长 $t$ 选有限多个 $\eta$，使 $K^\eta<k\le K^{\eta+t}$。两族检验共用固定常数。 |
| $k\ge K^{1-250t}$ | [§36.1–36.4](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/chapters/36-growth.tex) | $P_s=X$，第二族检验不适用。 |

全标签群上的第一族是 $\log|\Sigma^{U^i}|\le 2^i f$，第二族是 $\log|\Sigma^{P_s^{C_R}}|\le f e^{u_+}$。正文用 $u_+$ 表示 [PP 33·1](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/33_tests/1_growth.md) 的增长阈值，与 $\Phi$ 的体积自变量 $u$ 区分。单坐标用于导出矛盾，两族检验作用于完整的标签群。

#### 正向与反向须在同一条迭代上验证

1. [§29.6](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/26_ranks/6_charge.md) 把每层的秩损失限制到 $\sum_i\ell_i(x_i)\ll\rho(1+w+\log(2+mn/\rho))$。超过 $\sigma\rho$ 的限制次数为 $O(w/\sigma)$，其中 $\sigma=K^{-0.4t}$。先固定本层空间，再选旗，换层时才更换空间族。
2. [§30.5](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/27_compression/5_transfer.md) 保留量词次序。先选样本，再对它生成的群内每一个适用的稳定子群构造下一层输入。反向提升必须对满足字长界的每个非平凡商像有效。
3. [§37.2](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/34_diameter/2_forward.md) 在首次可能越界的那一步也要验证估计。将临时检验与实际更换生成集分开，累计的是后者。三个关键幂次为 $1-46t$、$1-21t$、$1-96t$。还要用 $\log Z_b=o(K)$，才有全部字长乘子之积 $X^{o(1)}$。同时维持 $f_{\mathrm{cur}}\ge h\exp(-K^{\delta+1.5t})$。
4. [§37.3](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/34_diameter/3_reverse.md) 从末层的交换子开始，每次返回均须保证模可解根后仍非平凡。已用的正向乘子各计一次，每层另付至多 $X^{30000}$。令 $J_*=\lceil24/t\rceil$，用 $r_j\ll r_{j+1}+nK^{-10}$ 得到 $r_0\ll_t nK^{-2.4}$。该词的长度至多 $DX^{-9R}$，落在 [§28.2](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/25_comparison/2_windows.md) 的 $DX^{-7R}$ 球内，与 $p(x)\ge nK^{-1.01}$ 矛盾。
5. [§37.4](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/34_diameter/4_diameter.md) 用 $\Delta\le 200XD_0$，再把 $K^{3/2+500t}$ 还原为实际群阶的估计。用余下的 $\varepsilon/2$ 吸收迭代对数。有限多个有界阶群统一增大常数，然后对同一 $Z_b$ 的所有群和生成集取上确界。

### 7. 审读与交稿

- **同步选择。** [PP 18·6](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/18_phases/6_window.md) 的移位展开要含交叉项。[PP 19·6](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/19_nilpotent/6_corrections.md) 中同一出现的各副本共用一张表和一次修正，逆词须反向取逆。
- **换基与抽样。** [PP 22·8](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/22_caps/8_subgaussian.md) 从两次近似给出的实际误差出发，核对 $16d^{3/2}b_*=o(1)$。在 §24.6、§25.3 和 §32.10 交叉检查投影的选择顺序。
- **群、商和提升。** [PP 25·3](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/25_comparison/3_records.md) 核对迹间隙，[PP 25·5](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/25_comparison/5_perfect.md) 区分短词上的标签检验与整个子群的中心化。[PP 32·4](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs/32_coordinate/4_restart.md) 每个标签乘积先选一个短提升，再同实际的短字比较。
- **章与节。** 新章中每个 PP 文件对应一节。正文的来源注释标明文件、条目和紧随其后的标签。三项直径界各保留陈述与证明两个位置。
- **预览检查。** 更新 [逐节对照](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/PROOF-MAP.md) 后，独立编译正文、总纲和初步界阅读本。核对文献、公式回引、索引和每个页面目的地。阅读器与独立页码表放在同一个输出目录中。
- **版本边界。** [446 页主稿](archive/446-pages/Paper/main.pdf)使用[该版阅读器](archive/446-pages/Pseudo-Proofs/dependencies.html)。[148 页旧稿](archive/148-pages/Paper/main.pdf)及其[旧阅读器](archive/148-pages/Pseudo-Proofs/dependencies.html)已另存，独立编译的命令见 [Paper 说明](https://github.com/xuda-ye-math/Babai-Diameter/blob/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Paper/README.md)。新主线的手稿进度、原稿的数学结论和 Lean 覆盖范围分别记录。只有相应的正式结果可支撑“已形式化”的表述。

</details>
