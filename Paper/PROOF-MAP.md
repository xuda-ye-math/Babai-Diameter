# PP 与论文逐节对照

[结构与审读计划](WRITING-PLAN.md) · [LaTeX 入口](main.tex) · [PP 阅读器](../Pseudo-Proofs/dependencies.html)

从 [PP 34·4](../Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) 回溯，215 个编号文件中用到 195 个，861 个数学条目中用到 764 个。文献与证明内的公式不单列。

| 结果 | 陈述位置 | 证明位置 | PP |
| --- | --- | --- | --- |
| 主定理 | [陈述](chapters/01-introduction.tex#L22) | [证明](chapters/37-diameter.tex#L172) | [34·4](../Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) |
| 中间界 | [陈述](chapters/01-introduction.tex#L41) | [证明](chapters/17-order.tex#L174) | [16·3](../Pseudo-Proofs/16_diameter/3_diameter.md#16_diameter/3_diameter::thm::main) |
| 初步界 | [陈述](chapters/07-diameter.tex#L6) | [证明](chapters/07-diameter.tex#L372) | [6·5](../Pseudo-Proofs/6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) |

下表按正文次序排列，三项直径界按证明所在节计。[第 1 章](chapters/01-introduction.tex)陈述主定理和中间界。新主定理的证明在 §37.4 结束。PP 14·1 分在 §7.6 和 §15.1。

章节链接定位 TeX。分数为主定理所用条目数与该节条目总数。末列列出这些条目直接引用的其他论文章号。只有部分条目被引用时，表后列出具体条目。

[第 1 编](#part-1) · [第 2 编](#part-2) · [第 3 编](#part-3) · [第 4 编](#part-4) · [第 5 编](#part-5) · [第 6 编](#part-6) · [第 7 编](#part-7) · [第 8 编](#part-8) · [第 9 编](#part-9) · [第 10 编](#part-10) · [第 11 编](#part-11) · [第 12 编](#part-12) · [第 13 编](#part-13)

<a id="part-1"></a>

## 1　Word length and local models

### [2　Word length and displacement](chapters/02-preliminaries.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [2.1　Word balls and local unitary models](chapters/02-preliminaries.tex#L3) | [1·1](../Pseudo-Proofs/1_foundations/1_notation.md) | 7 / 7 | – |
| [2.2　The extremal generating set](chapters/02-preliminaries.tex#L74) | [1·2](../Pseudo-Proofs/1_foundations/2_displacement.md) | 6 / 6 | – |
| [2.3　Support and representation degrees](chapters/02-preliminaries.tex#L171) | [1·3](../Pseudo-Proofs/1_foundations/3_classical.md) | 4 / 4 | – |

### [3　Local unitary models on displacement balls](chapters/03-models.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [3.1　Separating projections](chapters/03-models.tex#L6) | [2·1](../Pseudo-Proofs/2_models/1_window.md) | 7 / 7 | 2 |
| [3.2　Two consecutive commutators](chapters/03-models.tex#L128) | [2·2](../Pseudo-Proofs/2_models/2_selection.md) | 7 / 7 | – |
| [3.3　A symmetric walk with small drift](chapters/03-models.tex#L264) | [2·3](../Pseudo-Proofs/2_models/3_walk.md) | 8 / 8 | – |
| [3.4　Two averages of the second moment](chapters/03-models.tex#L401) | [2·4](../Pseudo-Proofs/2_models/4_smoothing.md) | 5 / 5 | 2 |
| [3.5　Projections along random paths](chapters/03-models.tex#L519) | [2·5](../Pseudo-Proofs/2_models/5_transfer.md) | 5 / 5 | 2 |
| [3.6　Radial concentration](chapters/03-models.tex#L663) | [2·6](../Pseudo-Proofs/2_models/6_radial.md) | 5 / 5 | 2 |
| [3.7　Compression to a unitary model](chapters/03-models.tex#L821) | [2·7](../Pseudo-Proofs/2_models/7_compression.md) | 2 / 2 | 2 |

### [4　Support in classical groups](chapters/04-support.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [4.1　Intersections of subspaces](chapters/04-support.tex#L6) | [3·1](../Pseudo-Proofs/3_support/1_subspaces.md) | 3 / 3 | 2 |
| [4.2　Recovering edge labels from vertex products](chapters/04-support.tex#L72) | [3·2](../Pseudo-Proofs/3_support/2_counting.md) | 6 / 6 | 2 |
| [4.3　Displacement in a local model](chapters/04-support.tex#L198) | [3·3](../Pseudo-Proofs/3_support/3_movement.md) | 4 / 4 | 2 |

<a id="part-2"></a>

## 2　Short lifts and the preliminary bound

### [5　Quotients with soluble kernel](chapters/05-sections.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [5.1　Short lifts](chapters/05-sections.tex#L3) | [4·1](../Pseudo-Proofs/4_sections/1_setup.md) | 5 / 5 | 2 |
| [5.2　Spectral blocks and commutators](chapters/05-sections.tex#L74) | [4·2](../Pseudo-Proofs/4_sections/2_blocks.md) | 6 / 6 | – |
| [5.3　Finite actions on columns](chapters/05-sections.tex#L191) | [4·3](../Pseudo-Proofs/4_sections/3_columns.md) | 4 / 4 | – |
| [5.4　Counting elements of soluble subgroups](chapters/05-sections.tex#L282) | [4·4](../Pseudo-Proofs/4_sections/4_soluble.md) | 5 / 5 | 2 |
| [5.5　Lifts through two finite actions](chapters/05-sections.tex#L384) | [4·5](../Pseudo-Proofs/4_sections/5_lifting.md) | 4 / 4 | 2 |
| [5.6　Simple quotients](chapters/05-sections.tex#L478) | [4·6](../Pseudo-Proofs/4_sections/6_simple.md) | 2 / 2 | 2 |
| [5.7　Dimensions of the factors](chapters/05-sections.tex#L511) | [4·7](../Pseudo-Proofs/4_sections/7_dimensions.md) | 5 / 5 | – |
| [5.8　Products of simple groups](chapters/05-sections.tex#L616) | [4·8](../Pseudo-Proofs/4_sections/8_products.md) | 1 / 1 | – |

### [6　Moments of matrix coefficients](chapters/06-moments.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [6.1　Two even moments and a spherical cap](chapters/06-moments.tex#L6) | [5·1](../Pseudo-Proofs/5_caps/1_moments.md) | 3 / 3 | – |
| [6.2　A common set of differences](chapters/06-moments.tex#L144) | [5·2](../Pseudo-Proofs/5_caps/2_conjugacy.md) | 5 / 5 | 2 |
| [6.3　Conditional moments of translates](chapters/06-moments.tex#L234) | [5·3](../Pseudo-Proofs/5_caps/3_posteriors.md) | 5 / 5 | 2 |
| [6.4　Averages over spherical caps](chapters/06-moments.tex#L352) | [5·4](../Pseudo-Proofs/5_caps/4_averaging.md) | 3 / 3 | – |
| [6.5　A commutator of two averages](chapters/06-moments.tex#L479) | [5·5](../Pseudo-Proofs/5_caps/5_obstruction.md) | 1 / 1 | 2 |

### [7　A preliminary diameter bound](chapters/07-diameter.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [7.1　Reduction to classical groups](chapters/07-diameter.tex#L16) | [6·1](../Pseudo-Proofs/6_diameter/1_record.md) | 4 / 4 | 2 |
| [7.2　An extremal group and two local models](chapters/07-diameter.tex#L72) | [6·2](../Pseudo-Proofs/6_diameter/2_extremum.md) | 4 / 4 | 2、3 |
| [7.3　Short words in the socle](chapters/07-diameter.tex#L146) | [6·3](../Pseudo-Proofs/6_diameter/3_socle.md) | 9 / 9 | 2 |
| [7.4　Centralizers in displacement balls](chapters/07-diameter.tex#L256) | [6·4](../Pseudo-Proofs/6_diameter/4_centralizers.md) | 3 / 3 | 2、4、5 |
| [7.5　Proof of the preliminary bound](chapters/07-diameter.tex#L332) | [6·5](../Pseudo-Proofs/6_diameter/5_diameter.md) | 3 / 3 | 2、6 |
| [7.6　Polynomial cost for small sections](chapters/07-diameter.tex#L401) | [14·1](../Pseudo-Proofs/14_extremum/1_dimension.md) | 1 / 1 | 2 |

<a id="part-3"></a>

## 3　Centralizers and commuting sets

### [8　Trace estimates and short centralizer chains](chapters/08-traces.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [8.1　Averages of conjugates](chapters/08-traces.tex#L6) | [7·1](../Pseudo-Proofs/7_local/1_averages.md) | 4 / 4 | 2 |
| [8.2　A trace gap on a subspace](chapters/08-traces.tex#L68) | [7·2](../Pseudo-Proofs/7_local/2_trace.md) | 5 / 5 | 2 |
| [8.3　Centralizers and quotients by the center](chapters/08-traces.tex#L190) | [7·3](../Pseudo-Proofs/7_local/3_chains.md) | 5 / 5 | 2、5 |
| [8.4　Models from the size of a word ball](chapters/08-traces.tex#L309) | [7·4](../Pseudo-Proofs/7_local/4_balls.md) | 8 / 11 | 2、3、7 |

### [9　Commuting elements in soluble subgroups](chapters/09-soluble.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [9.1　Restricting the derived length](chapters/09-soluble.tex#L6) | [8·1](../Pseudo-Proofs/8_soluble/1_extraction.md) | 5 / 5 | 2、5、8 |
| [9.2　Short tests for commutation](chapters/09-soluble.tex#L77) | [8·2](../Pseudo-Proofs/8_soluble/2_short.md) | 2 / 2 | 2、8 |
| [9.3　Extracting commuting elements](chapters/09-soluble.tex#L128) | [8·3](../Pseudo-Proofs/8_soluble/3_commuting.md) | 2 / 3 | 5 |
| [9.4　Simple factors with short lifts](chapters/09-soluble.tex#L228) | [8·4](../Pseudo-Proofs/8_soluble/4_visible.md) | 1 / 1 | 2、5、8 |

### [10　Commuting sets in a short ball](chapters/10-commuting.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [10.1　Diagonal approximation and packing](chapters/10-commuting.tex#L6) | [9·1](../Pseudo-Proofs/9_commuting/1_diagonal.md) | 2 / 3 | 2 |
| [10.2　Restricting a commuting set](chapters/10-commuting.tex#L49) | [9·2](../Pseudo-Proofs/9_commuting/2_stability.md) | 2 / 4 | 2 |
| [10.3　Information in noisy observations](chapters/10-commuting.tex#L112) | [9·3](../Pseudo-Proofs/9_commuting/3_information.md) | 3 / 6 | – |
| [10.4　Deleting columns at a common threshold](chapters/10-commuting.tex#L201) | [9·4](../Pseudo-Proofs/9_commuting/4_deletion.md) | 0 / 3 | – |
| [10.5　Fourth moments and recovery of factors](chapters/10-commuting.tex#L277) | [9·5](../Pseudo-Proofs/9_commuting/5_decoding.md) | 3 / 6 | 2 |
| [10.6　Products of phases](chapters/10-commuting.tex#L438) | [9·6](../Pseudo-Proofs/9_commuting/6_phases.md) | 0 / 5 | – |
| [10.7　Sparse columns in two bases](chapters/10-commuting.tex#L567) | [9·7](../Pseudo-Proofs/9_commuting/7_sparsity.md) | 0 / 3 | – |
| [10.8　The first and last column sets](chapters/10-commuting.tex#L647) | [9·8](../Pseudo-Proofs/9_commuting/8_samples.md) | 0 / 5 | – |
| [10.9　A short central element](chapters/10-commuting.tex#L733) | [9·9](../Pseudo-Proofs/9_commuting/9_reset.md) | 0 / 7 | – |
| [10.10　Bounds in an extension of a simple group](chapters/10-commuting.tex#L850) | [9·10](../Pseudo-Proofs/9_commuting/10_exclusion.md) | 0 / 4 | – |

<a id="part-4"></a>

## 4　Ranks, coordinates and moments

### [11　Compression of small ranks](chapters/11-rank.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [11.1　Slopes of a random subspace](chapters/11-rank.tex#L6) | [10·1](../Pseudo-Proofs/10_rank/1_slopes.md) | 8 / 8 | – |
| [11.2　Nearly invariant subspaces](chapters/11-rank.tex#L159) | [10·2](../Pseudo-Proofs/10_rank/2_middle.md) | 6 / 6 | – |
| [11.3　Products of conjugates](chapters/11-rank.tex#L268) | [10·3](../Pseudo-Proofs/10_rank/3_sampling.md) | 4 / 4 | – |
| [11.4　Successive quotients](chapters/11-rank.tex#L382) | [10·4](../Pseudo-Proofs/10_rank/4_iteration.md) | 3 / 3 | – |
| [11.5　Products with independent conjugators](chapters/11-rank.tex#L500) | [10·5](../Pseudo-Proofs/10_rank/5_compression.md) | 2 / 2 | – |

### [12　Short words of small support](chapters/12-small-support.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [12.1　Counting separated elements](chapters/12-small-support.tex#L6) | [11·1](../Pseudo-Proofs/11_support/1_counting.md) | 4 / 5 | 2、4 |
| [12.2　Minimum support at two radii](chapters/12-small-support.tex#L109) | [11·2](../Pseudo-Proofs/11_support/2_minimum.md) | 4 / 5 | 2、8 |
| [12.3　A common flag from a short list of tests](chapters/12-small-support.tex#L184) | [11·3](../Pseudo-Proofs/11_support/3_probes.md) | 5 / 6 | – |
| [12.4　A decrease in the group order](chapters/12-small-support.tex#L336) | [11·4](../Pseudo-Proofs/11_support/4_descent.md) | 1 / 4 | – |

### [13　Simple factors of subgroups](chapters/13-coordinates.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [13.1　Projective representations of small degree](chapters/13-coordinates.tex#L6) | [12·1](../Pseudo-Proofs/12_coordinates/1_modules.md) | 3 / 3 | 2、5、7 |
| [13.2　Selecting factors at a fixed threshold](chapters/13-coordinates.tex#L60) | [12·2](../Pseudo-Proofs/12_coordinates/2_sections.md) | 4 / 4 | 2、5、7 |
| [13.3　A sum of adjoint ranks](chapters/13-coordinates.tex#L127) | [12·3](../Pseudo-Proofs/12_coordinates/3_adjoint.md) | 0 / 6 | – |

### [14　Matrix coefficients with exceptional differences](chapters/14-tests.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [14.1　Conditional moments](chapters/14-tests.tex#L6) | [13·1](../Pseudo-Proofs/13_moments/1_tests.md) | 5 / 5 | 2、6 |
| [14.2　Two averages of a minimizing vector](chapters/14-tests.tex#L90) | [13·2](../Pseudo-Proofs/13_moments/2_mixture.md) | 4 / 4 | 6 |
| [14.3　Detecting a centralizer in one coordinate](chapters/14-tests.tex#L177) | [13·3](../Pseudo-Proofs/13_moments/3_detection.md) | 2 / 2 | 2 |

<a id="part-5"></a>

## 5　The intermediate diameter bound

### [15　The extremal group for the intermediate bound](chapters/15-extremum.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [15.1　A bound in terms of the natural dimension](chapters/15-extremum.tex#L6) | [14·1](../Pseudo-Proofs/14_extremum/1_dimension.md) | 0 / 1 | – |
| [15.2　Weighting the order and the size of the generating set](chapters/15-extremum.tex#L45) | [14·2](../Pseudo-Proofs/14_extremum/2_budget.md) | 0 / 4 | – |
| [15.3　Models at two scales](chapters/15-extremum.tex#L129) | [14·3](../Pseudo-Proofs/14_extremum/3_models.md) | 0 / 5 | – |
| [15.4　Fibers over coordinates of large diameter](chapters/15-extremum.tex#L205) | [14·4](../Pseudo-Proofs/14_extremum/4_records.md) | 0 / 4 | – |

### [16　Descent through the selected factors](chapters/16-descent.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [16.1　Passing to a subgroup](chapters/16-descent.tex#L6) | [15·1](../Pseudo-Proofs/15_descent/1_data.md) | 0 / 4 | – |
| [16.2　Soluble subgroups at large initial volume](chapters/16-descent.tex#L73) | [15·2](../Pseudo-Proofs/15_descent/2_fibers.md) | 0 / 2 | – |
| [16.3　Small initial volume](chapters/16-descent.tex#L129) | [15·3](../Pseudo-Proofs/15_descent/3_balls.md) | 0 / 5 | – |
| [16.4　Two tests for a large centralizer](chapters/16-descent.tex#L203) | [15·4](../Pseudo-Proofs/15_descent/4_tests.md) | 0 / 3 | – |
| [16.5　Reducing the rank bound](chapters/16-descent.tex#L275) | [15·5](../Pseudo-Proofs/15_descent/5_step.md) | 0 / 4 | – |
| [16.6　Changing the scale at small initial volume](chapters/16-descent.tex#L394) | [15·6](../Pseudo-Proofs/15_descent/6_rescaling.md) | 0 / 2 | – |
| [16.7　The terminal pair at large initial volume](chapters/16-descent.tex#L469) | [15·7](../Pseudo-Proofs/15_descent/7_powers.md) | 0 / 2 | – |

### [17　Descent in the group order](chapters/17-order.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [17.1　A decrease on one coordinate](chapters/17-order.tex#L6) | [16·1](../Pseudo-Proofs/16_diameter/1_reduction.md) | 0 / 4 | – |
| [17.2　The sum of the log orders](chapters/17-order.tex#L96) | [16·2](../Pseudo-Proofs/16_diameter/2_endpoint.md) | 0 / 4 | – |
| [17.3　Proof of the intermediate bound](chapters/17-order.tex#L171) | [16·3](../Pseudo-Proofs/16_diameter/3_diameter.md) | 0 / 1 | – |

<a id="part-6"></a>

## 6　Short words in soluble groups

### [18　Rational shifts and short representatives](chapters/18-shifts.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [18.1　Orders and exponents on orbits](chapters/18-shifts.tex#L8) | [17·1](../Pseudo-Proofs/17_shifts/1_soluble.md) | 3 / 3 | 5 |
| [18.2　Short sums and rational shifts](chapters/18-shifts.tex#L69) | [17·2](../Pseudo-Proofs/17_shifts/2_fourier.md) | 4 / 4 | – |
| [18.3　Frequencies of bounded rational shifts](chapters/18-shifts.tex#L148) | [17·3](../Pseudo-Proofs/17_shifts/3_frequencies.md) | 7 / 7 | – |
| [18.4　Integral projections and factorial differences](chapters/18-shifts.tex#L249) | [17·4](../Pseudo-Proofs/17_shifts/4_cyclotomic.md) | 4 / 4 | – |
| [18.5　Averages over a group of prime power order](chapters/18-shifts.tex#L388) | [17·5](../Pseudo-Proofs/17_shifts/5_sampling.md) | 3 / 3 | – |
| [18.6　Invariance in one variable of a multilinear map](chapters/18-shifts.tex#L449) | [17·6](../Pseudo-Proofs/17_shifts/6_projection.md) | 6 / 6 | – |
| [18.7　Detecting a derived quotient by multilinear maps](chapters/18-shifts.tex#L653) | [17·7](../Pseudo-Proofs/17_shifts/7_detection.md) | 3 / 3 | – |
| [18.8　Short words in a nilpotent derived subgroup](chapters/18-shifts.tex#L747) | [17·8](../Pseudo-Proofs/17_shifts/8_tail.md) | 2 / 2 | – |

### [19　Common powers in a permutation group](chapters/19-phases.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [19.1　Corrections on an abelian axis](chapters/19-phases.tex#L8) | [18·1](../Pseudo-Proofs/18_phases/1_data.md) | 3 / 3 | 2、8 |
| [19.2　Prime power averages on phase groups](chapters/19-phases.tex#L63) | [18·2](../Pseudo-Proofs/18_phases/2_sampling.md) | 3 / 3 | 18 |
| [19.3　Characters on translated abelian seeds](chapters/19-phases.tex#L120) | [18·3](../Pseudo-Proofs/18_phases/3_characters.md) | 4 / 4 | 18 |
| [19.4　The maximal joint character on one axis](chapters/19-phases.tex#L213) | [18·4](../Pseudo-Proofs/18_phases/4_peak.md) | 4 / 4 | 18 |
| [19.5　Symmetric forms on individual point orbits](chapters/19-phases.tex#L306) | [18·5](../Pseudo-Proofs/18_phases/5_forms.md) | 3 / 3 | 18 |
| [19.6　Counting in the abelian subgroup](chapters/19-phases.tex#L436) | [18·6](../Pseudo-Proofs/18_phases/6_window.md) | 3 / 3 | 18 |
| [19.7　A common phase group and a quotient of the points](chapters/19-phases.tex#L549) | [18·7](../Pseudo-Proofs/18_phases/7_module.md) | 6 / 6 | 18 |
| [19.8　Integral inversion in a cyclic group](chapters/19-phases.tex#L667) | [18·8](../Pseudo-Proofs/18_phases/8_powers.md) | 5 / 5 | 18 |
| [19.9　Common powers in a normal nilpotent subgroup](chapters/19-phases.tex#L816) | [18·9](../Pseudo-Proofs/18_phases/9_hall.md) | 4 / 4 | 18 |

### [20　Derived length from actions on orbits](chapters/20-nilpotent.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [20.1　Lower central series and point stabilizers](chapters/20-nilpotent.tex#L8) | [19·1](../Pseudo-Proofs/19_nilpotent/1_filtrations.md) | 8 / 8 | – |
| [20.2　A Lie ring for a relative central series](chapters/20-nilpotent.tex#L129) | [19·2](../Pseudo-Proofs/19_nilpotent/2_logarithms.md) | 7 / 7 | – |
| [20.3　Adjoint powers on the associated graded space](chapters/20-nilpotent.tex#L282) | [19·3](../Pseudo-Proofs/19_nilpotent/3_powers.md) | 5 / 5 | – |
| [20.4　Bracket trees with a large subtree](chapters/20-nilpotent.tex#L370) | [19·4](../Pseudo-Proofs/19_nilpotent/4_trees.md) | 5 / 5 | – |
| [20.5　Short representatives of bracket trees](chapters/20-nilpotent.tex#L450) | [19·5](../Pseudo-Proofs/19_nilpotent/5_words.md) | 3 / 3 | 18 |
| [20.6　Simultaneous corrections and layer counts](chapters/20-nilpotent.tex#L539) | [19·6](../Pseudo-Proofs/19_nilpotent/6_corrections.md) | 5 / 5 | 2 |
| [20.7　Factors outside the exceptional primes](chapters/20-nilpotent.tex#L641) | [19·7](../Pseudo-Proofs/19_nilpotent/7_relative.md) | 3 / 3 | 2 |
| [20.8　Layers of a nilpotent derived subgroup](chapters/20-nilpotent.tex#L728) | [19·8](../Pseudo-Proofs/19_nilpotent/8_nilpotent_tail.md) | 2 / 2 | 2 |
| [20.9　Derived length from local modules](chapters/20-nilpotent.tex#L765) | [19·9](../Pseudo-Proofs/19_nilpotent/9_axes.md) | 2 / 2 | 18 |
| [20.10　A small family of tables witnessing derived length](chapters/20-nilpotent.tex#L811) | [19·10](../Pseudo-Proofs/19_nilpotent/10_orbits.md) | 3 / 3 | 18 |

<a id="part-7"></a>

## 7　Rectangles and normal closures

### [21　Simultaneous corrections on rectangles](chapters/21-rectangles.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [21.1　Measurements and spectral truncation](chapters/21-rectangles.tex#L8) | [20·1](../Pseudo-Proofs/20_rectangles/1_spectral.md) | 5 / 5 | 2 |
| [21.2　Matrix tests and stable subtables](chapters/21-rectangles.tex#L115) | [20·2](../Pseudo-Proofs/20_rectangles/2_stability.md) | 3 / 3 | 2、5、8、9 |
| [21.3　An entropy functional on rectangles](chapters/21-rectangles.tex#L208) | [20·3](../Pseudo-Proofs/20_rectangles/3_potential.md) | 6 / 6 | 2 |
| [21.4　Permutations observed from a rectangle](chapters/21-rectangles.tex#L331) | [20·4](../Pseudo-Proofs/20_rectangles/4_axes.md) | 6 / 6 | – |
| [21.5　Short corrections at several points](chapters/21-rectangles.tex#L447) | [20·5](../Pseudo-Proofs/20_rectangles/5_corrections.md) | 5 / 5 | – |

### [22　Short words with soluble normal closure](chapters/22-normal-closures.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [22.1　Centralizer chains in successive quotients](chapters/22-normal-closures.tex#L8) | [21·1](../Pseudo-Proofs/21_closures/1_tower.md) | 4 / 4 | 2、8、21 |
| [22.2　Short conjugations for normal closures](chapters/22-normal-closures.tex#L132) | [21·2](../Pseudo-Proofs/21_closures/2_normal_words.md) | 3 / 3 | 2、8 |
| [22.3　Graphs of local actions and small orbits](chapters/22-normal-closures.tex#L193) | [21·3](../Pseudo-Proofs/21_closures/3_graph.md) | 5 / 5 | 2、5、8、9 |
| [22.4　Abelian witnesses of short word length](chapters/22-normal-closures.tex#L284) | [21·4](../Pseudo-Proofs/21_closures/4_witness.md) | 5 / 5 | 2、5 |
| [22.5　Column actions for the short witnesses](chapters/22-normal-closures.tex#L377) | [21·5](../Pseudo-Proofs/21_closures/5_columns.md) | 4 / 4 | 5 |
| [22.6　Derived length after restricting a rectangle](chapters/22-normal-closures.tex#L462) | [21·6](../Pseudo-Proofs/21_closures/6_axis_depth.md) | 6 / 6 | 2、5、8、9、18、19、20、21 |
| [22.7　Perfect subgroups and short soluble elements](chapters/22-normal-closures.tex#L636) | [21·7](../Pseudo-Proofs/21_closures/7_perfect.md) | 4 / 4 | 2、5、7、8、9、21 |
| [22.8　Short products testing conjugates](chapters/22-normal-closures.tex#L721) | [21·8](../Pseudo-Proofs/21_closures/8_sandwich.md) | 5 / 5 | 2、20 |
| [22.9　A commutator tree with few fixed shifts](chapters/22-normal-closures.tex#L819) | [21·9](../Pseudo-Proofs/21_closures/9_tree.md) | 5 / 5 | 2、21 |
| [22.10　A short element with soluble normal closure](chapters/22-normal-closures.tex#L949) | [21·10](../Pseudo-Proofs/21_closures/10_return.md) | 3 / 3 | 2、5、7、8、21 |

<a id="part-8"></a>

## 8　Centralizers, phases and columns

### [23　A commuting family and its centralizers](chapters/23-centralizer-tests.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [23.1　Two volume bounds on the same system of balls](chapters/23-centralizer-tests.tex#L8) | [22·1](../Pseudo-Proofs/22_caps/1_windows.md) | 6 / 6 | 2、8 |
| [23.2　Soluble subgroups in the short model](chapters/23-centralizer-tests.tex#L173) | [22·2](../Pseudo-Proofs/22_caps/2_local.md) | 7 / 7 | 5、8、9 |
| [23.3　Two-block tests and their cost](chapters/23-centralizer-tests.tex#L316) | [22·3](../Pseudo-Proofs/22_caps/3_pairs.md) | 7 / 7 | 5、8、21 |
| [23.4　Restricting the action on commutator columns](chapters/23-centralizer-tests.tex#L465) | [22·4](../Pseudo-Proofs/22_caps/4_automorphisms.md) | 5 / 5 | 2、5、18、21 |
| [23.5　Stability after compression to a subspace](chapters/23-centralizer-tests.tex#L636) | [22·5](../Pseudo-Proofs/22_caps/5_stability.md) | 2 / 2 | 2、21 |
| [23.6　Centralizer tests on a larger subspace](chapters/23-centralizer-tests.tex#L778) | [22·6](../Pseudo-Proofs/22_caps/6_refinement.md) | 3 / 3 | 5、9 |
| [23.7　The commuting family and the retained letters](chapters/23-centralizer-tests.tex#L885) | [22·7](../Pseudo-Proofs/22_caps/7_activity.md) | 4 / 4 | 2、21 |

### [24　One distribution for several unitary actions](chapters/24-sampling.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [24.1　Concentration for products of phases](chapters/24-sampling.tex#L8) | [22·8](../Pseudo-Proofs/22_caps/8_subgaussian.md) | 5 / 5 | 2、10 |
| [24.2　Phase ratios after further restrictions](chapters/24-sampling.tex#L157) | [22·9](../Pseudo-Proofs/22_caps/9_ratios.md) | 4 / 4 | 2、10 |
| [24.3　Simultaneous sampling of translates](chapters/24-sampling.tex#L266) | [22·10](../Pseudo-Proofs/22_caps/10_translates.md) | 5 / 5 | 2、10、23 |
| [24.4　A convex choice of the sampling matrices](chapters/24-sampling.tex#L463) | [22·11](../Pseudo-Proofs/22_caps/11_design.md) | 6 / 6 | 10 |
| [24.5　Derivatives of the trace powers](chapters/24-sampling.tex#L603) | [22·12](../Pseudo-Proofs/22_caps/12_derivative.md) | 4 / 4 | 21、23 |
| [24.6　Spectral projections under shifts](chapters/24-sampling.tex#L755) | [22·13](../Pseudo-Proofs/22_caps/13_measurements.md) | 5 / 5 | 10、23 |

### [25　Joint recovery of phases and columns](chapters/25-phase-recovery.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [25.1　Preparing the independent phase samples](chapters/25-phase-recovery.tex#L8) | [22·14](../Pseudo-Proofs/22_caps/14_phase_samples.md) | 3 / 3 | 23、24 |
| [25.2　One step of the matrix product](chapters/25-phase-recovery.tex#L78) | [22·15](../Pseudo-Proofs/22_caps/15_noise.md) | 4 / 4 | 24 |
| [25.3　Conditional means of prefixes](chapters/25-phase-recovery.tex#L221) | [22·16](../Pseudo-Proofs/22_caps/16_covariance.md) | 5 / 5 | 2、10、24 |
| [25.4　Decoding labels from a single product](chapters/25-phase-recovery.tex#L356) | [22·17](../Pseudo-Proofs/22_caps/17_decoding.md) | 4 / 4 | 10、23、24 |
| [25.5　Nets for columns of operators on matrix space](chapters/25-phase-recovery.tex#L534) | [22·18](../Pseudo-Proofs/22_caps/18_nets.md) | 3 / 3 | 2、24 |
| [25.6　Truncating derivatives and recording blocks](chapters/25-phase-recovery.tex#L626) | [22·19](../Pseudo-Proofs/22_caps/19_width.md) | 4 / 4 | 21、23、24 |
| [25.7　Combining the central tests in one basis](chapters/25-phase-recovery.tex#L776) | [22·20](../Pseudo-Proofs/22_caps/20_phases.md) | 3 / 3 | 5、23、24 |

<a id="part-9"></a>

## 9　Subgroup volume and invariant flags

### [26　A volume bound from centralizer tests](chapters/26-volume.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [26.1　Coordinate partitions and tensor columns](chapters/26-volume.tex#L8) | [23·1](../Pseudo-Proofs/23_return/1_columns.md) | 6 / 6 | 23、24、25 |
| [26.2　Restriction to unions of retained blocks](chapters/26-volume.tex#L182) | [23·2](../Pseudo-Proofs/23_return/2_blocks.md) | 5 / 5 | 23、24、25 |
| [26.3　Information from left multiplication](chapters/26-volume.tex#L321) | [23·3](../Pseudo-Proofs/23_return/3_energy.md) | 2 / 2 | 23、25 |
| [26.4　Returning at a fixed displacement](chapters/26-volume.tex#L421) | [23·4](../Pseudo-Proofs/23_return/4_return.md) | 3 / 3 | 23、25 |
| [26.5　The first increase in subgroup volume](chapters/26-volume.tex#L485) | [23·5](../Pseudo-Proofs/23_return/5_layers.md) | 5 / 5 | 7、8、21、23 |
| [26.6　Restoring scalar precision on one orbit](chapters/26-volume.tex#L571) | [23·6](../Pseudo-Proofs/23_return/6_reset.md) | 2 / 2 | 2、5、7、9、22、23 |
| [26.7　Centralizers after successive deletions](chapters/26-volume.tex#L664) | [23·7](../Pseudo-Proofs/23_return/7_successor.md) | 4 / 4 | 7、23 |
| [26.8　Excluding the larger subgroup](chapters/26-volume.tex#L744) | [23·8](../Pseudo-Proofs/23_return/8_crossing.md) | 2 / 2 | 7、22、23、25 |

### [27　Rank estimates along invariant flags](chapters/27-flags.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [27.1　Ranks on invariant flags and short words](chapters/27-flags.tex#L8) | [24·1](../Pseudo-Proofs/24_flags/1_data.md) | 8 / 8 | 2、5、8 |
| [27.2　Obtaining rank bounds from one classical coordinate](chapters/27-flags.tex#L156) | [24·2](../Pseudo-Proofs/24_flags/2_classical.md) | 6 / 6 | – |
| [27.3　Repeated commutators on a nilpotent orbit](chapters/27-flags.tex#L365) | [24·3](../Pseudo-Proofs/24_flags/3_differences.md) | 6 / 6 | – |
| [27.4　Actions arising from a soluble projection](chapters/27-flags.tex#L505) | [24·4](../Pseudo-Proofs/24_flags/4_actions.md) | 5 / 5 | 2、5 |
| [27.5　Simultaneous correction for soluble projections](chapters/27-flags.tex#L614) | [24·5](../Pseudo-Proofs/24_flags/5_corrections.md) | 5 / 5 | 2 |
| [27.6　Short conjugates in the nonsoluble case](chapters/27-flags.tex#L798) | [24·6](../Pseudo-Proofs/24_flags/6_short_conjugates.md) | 6 / 6 | 2、22 |
| [27.7　Return from the layers to the original spaces](chapters/27-flags.tex#L972) | [24·7](../Pseudo-Proofs/24_flags/7_reversal.md) | 2 / 2 | 2 |

<a id="part-10"></a>

## 10　The extremal group and rank descent

### [28　Order, dimension and generating sets](chapters/28-comparison.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [28.1　A bound in terms of three parameters](chapters/28-comparison.tex#L8) | [25·1](../Pseudo-Proofs/25_comparison/1_weight.md) | 5 / 5 | 2、7、8、13 |
| [28.2　Windows on the parent group and its sections](chapters/28-comparison.tex#L123) | [25·2](../Pseudo-Proofs/25_comparison/2_windows.md) | 7 / 7 | 2、7、8、12、13 |
| [28.3　The cost of recording actions on the socle](chapters/28-comparison.tex#L238) | [25·3](../Pseudo-Proofs/25_comparison/3_records.md) | 5 / 5 | 2、5、7、8、9、13 |
| [28.4　Matching factors during restriction](chapters/28-comparison.tex#L341) | [25·4](../Pseudo-Proofs/25_comparison/4_restriction.md) | 5 / 5 | 2、5、7、13 |
| [28.5　A nested family of perfect subgroups](chapters/28-comparison.tex#L441) | [25·5](../Pseudo-Proofs/25_comparison/5_perfect.md) | 6 / 6 | 2、5、7、22 |
| [28.6　Centralizer tests in subgroups](chapters/28-comparison.tex#L526) | [25·6](../Pseudo-Proofs/25_comparison/6_chains.md) | 5 / 5 | 2、5、22 |
| [28.7　Returning to the original spaces](chapters/28-comparison.tex#L610) | [25·7](../Pseudo-Proofs/25_comparison/7_flags.md) | 1 / 1 | 27 |

### [29　Rank losses at a fixed level](chapters/29-rank-levels.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [29.1　Two commuting actions on each space](chapters/29-rank-levels.tex#L8) | [26·1](../Pseudo-Proofs/26_ranks/1_actions.md) | 5 / 5 | 13、28 |
| [29.2　A potential on matrix algebras](chapters/29-rank-levels.tex#L98) | [26·2](../Pseudo-Proofs/26_ranks/2_weights.md) | 6 / 6 | 28 |
| [29.3　From the matrix algebra to its module](chapters/29-rank-levels.tex#L213) | [26·3](../Pseudo-Proofs/26_ranks/3_layers.md) | 2 / 2 | 13、28 |
| [29.4　Ranks along an ordered sequence](chapters/29-rank-levels.tex#L288) | [26·4](../Pseudo-Proofs/26_ranks/4_history.md) | 4 / 4 | 28 |
| [29.5　Increasing row and column spaces](chapters/29-rank-levels.tex#L357) | [26·5](../Pseudo-Proofs/26_ranks/5_covers.md) | 4 / 4 | – |
| [29.6　The sum of the measured ranks](chapters/29-rank-levels.tex#L439) | [26·6](../Pseudo-Proofs/26_ranks/6_charge.md) | 3 / 3 | 28 |
| [29.7　Local alternatives at a fixed rank level](chapters/29-rank-levels.tex#L514) | [26·7](../Pseudo-Proofs/26_ranks/7_trials.md) | 4 / 4 | 12、28 |

### [30　Passage between rank levels](chapters/30-compression.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [30.1　Low ranks on a set of labels](chapters/30-compression.tex#L8) | [27·1](../Pseudo-Proofs/27_compression/1_low.md) | 2 / 2 | 2、11、28、29 |
| [30.2　Short conjugators for a long input word](chapters/30-compression.tex#L51) | [27·2](../Pseudo-Proofs/27_compression/2_radius.md) | 3 / 3 | 11、28、29 |
| [30.3　Testing the two ends with one list of words](chapters/30-compression.tex#L136) | [27·3](../Pseudo-Proofs/27_compression/3_probes.md) | 2 / 2 | 12、28、29 |
| [30.4　A single choice of layers for the last test](chapters/30-compression.tex#L204) | [27·4](../Pseudo-Proofs/27_compression/4_layers.md) | 2 / 2 | 2、28、29 |
| [30.5　Passage between consecutive rank levels](chapters/30-compression.tex#L263) | [27·5](../Pseudo-Proofs/27_compression/5_transfer.md) | 1 / 1 | 28、29 |

<a id="part-11"></a>

## 11　Small volume and spectral selection

### [31　Small initial volume](chapters/31-small-volume.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [31.1　Soluble subgroups at two radii](chapters/31-small-volume.tex#L8) | [28·0](../Pseudo-Proofs/28_small/0_soluble.md) | 4 / 4 | 2、5、7、8、9、13、28 |
| [31.2　The initial volume and the natural dimension](chapters/31-small-volume.tex#L100) | [28·1](../Pseudo-Proofs/28_small/1_window.md) | 3 / 3 | 2、4、7、8、14、28 |
| [31.3　Counting by successive coordinate projections](chapters/31-small-volume.tex#L170) | [28·2](../Pseudo-Proofs/28_small/2_prefix.md) | 2 / 2 | 2、8、28 |
| [31.4　Inner actions at two levels](chapters/31-small-volume.tex#L230) | [28·3](../Pseudo-Proofs/28_small/3_inner.md) | 3 / 3 | 5、7、8、28 |
| [31.5　From a sample to an inner action](chapters/31-small-volume.tex#L329) | [28·4](../Pseudo-Proofs/28_small/4_transition.md) | 2 / 2 | 28 |
| [31.6　A rank step at small initial volume](chapters/31-small-volume.tex#L397) | [28·5](../Pseudo-Proofs/28_small/5_step.md) | 2 / 2 | 14、28、29、30 |

### [32　Selection in a local unitary model](chapters/32-selection.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [32.1　A common pair of spectral projections](chapters/32-selection.tex#L8) | [29·1](../Pseudo-Proofs/29_selection/1_data.md) | 3 / 3 | 2、8、9 |
| [32.2　Spectral cuts of a conjugation average](chapters/32-selection.tex#L105) | [29·2](../Pseudo-Proofs/29_selection/2_spectral.md) | 3 / 3 | 2 |
| [32.3　A distribution for two simultaneous averages](chapters/32-selection.tex#L197) | [29·3](../Pseudo-Proofs/29_selection/3_resolvent.md) | 2 / 2 | 2、10、24 |
| [32.4　Products with partially known blocks](chapters/32-selection.tex#L276) | [29·4](../Pseudo-Proofs/29_selection/4_measurements.md) | 4 / 4 | 10 |
| [32.5　Concentration on the visible blocks](chapters/32-selection.tex#L437) | [29·5](../Pseudo-Proofs/29_selection/5_concentration.md) | 1 / 1 | 10 |
| [32.6　Local derived length and centralizing letters](chapters/32-selection.tex#L536) | [29·6](../Pseudo-Proofs/29_selection/6_local.md) | 4 / 4 | 5、8、9、10、21、23 |
| [32.7　Centralizing a normal abelian subgroup](chapters/32-selection.tex#L658) | [29·7](../Pseudo-Proofs/29_selection/7_columns.md) | 1 / 1 | 5、21、23 |
| [32.8　Visible subspaces and centralizer tests](chapters/32-selection.tex#L756) | [29·8](../Pseudo-Proofs/29_selection/8_visible.md) | 6 / 6 | 5、9、21、23 |
| [32.9　Choosing one conjugating element](chapters/32-selection.tex#L867) | [29·9](../Pseudo-Proofs/29_selection/9_probe.md) | 1 / 1 | 21、23 |
| [32.10　The common spectral projections](chapters/32-selection.tex#L946) | [29·10](../Pseudo-Proofs/29_selection/10_selection.md) | 1 / 1 | 10 |

<a id="part-12"></a>

## 12　Reduced models and one coordinate

### [33　Soluble subsets at two radii](chapters/33-soluble-subsets.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [33.1　Local volume and the choice of scales](chapters/33-soluble-subsets.tex#L8) | [30·1](../Pseudo-Proofs/30_exclusion/1_data.md) | 5 / 5 | 2、7、8、32 |
| [33.2　Spectral columns and commuting tests](chapters/33-soluble-subsets.tex#L132) | [30·2](../Pseudo-Proofs/30_exclusion/2_columns.md) | 6 / 6 | 32 |
| [33.3　Covering columns and averaging between blocks](chapters/33-soluble-subsets.tex#L306) | [30·3](../Pseudo-Proofs/30_exclusion/3_width.md) | 4 / 4 | 32 |
| [33.4　Entropy growth for separated columns](chapters/33-soluble-subsets.tex#L456) | [30·4](../Pseudo-Proofs/30_exclusion/4_entropy.md) | 4 / 4 | 2、10、32 |
| [33.5　Orbits of a local permutation group](chapters/33-soluble-subsets.tex#L594) | [30·5](../Pseudo-Proofs/30_exclusion/5_orbits.md) | 4 / 4 | 2、5、7、8、9、22 |
| [33.6　Short conjugates and their differences](chapters/33-soluble-subsets.tex#L715) | [30·6](../Pseudo-Proofs/30_exclusion/6_centralizers.md) | 4 / 4 | 8、32 |
| [33.7　Induction on normal closures](chapters/33-soluble-subsets.tex#L810) | [30·7](../Pseudo-Proofs/30_exclusion/7_induction.md) | 4 / 4 | 32 |
| [33.8　Two volume windows for soluble subsets](chapters/33-soluble-subsets.tex#L903) | [30·8](../Pseudo-Proofs/30_exclusion/8_windows.md) | 2 / 2 | – |

### [34　Local models on shorter word balls](chapters/34-reduced-models.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [34.1　A simple factor and its original model](chapters/34-reduced-models.tex#L8) | [31·1](../Pseudo-Proofs/31_models/1_data.md) | 3 / 3 | 2、7、8、9、13、28 |
| [34.2　Short conjugators and a local trace gap](chapters/34-reduced-models.tex#L76) | [31·2](../Pseudo-Proofs/31_models/2_trace.md) | 5 / 5 | 2、8 |
| [34.3　Model scales in the two volume ranges](chapters/34-reduced-models.tex#L266) | [31·3](../Pseudo-Proofs/31_models/3_reduced.md) | 2 / 2 | 2、8、28 |

### [35　Reduction to a single coordinate](chapters/35-coordinate.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [35.1　Windows for the middle and large volumes](chapters/35-coordinate.tex#L8) | [32·1](../Pseudo-Proofs/32_coordinate/1_windows.md) | 3 / 3 | 2、28、34 |
| [35.2　Soluble cosets before projection](chapters/35-coordinate.tex#L76) | [32·2](../Pseudo-Proofs/32_coordinate/2_cosets.md) | 2 / 2 | 28、33、34 |
| [35.3　Small natural dimension in the parent group](chapters/35-coordinate.tex#L126) | [32·3](../Pseudo-Proofs/32_coordinate/3_parent.md) | 1 / 1 | 2、4、28 |
| [35.4　A new group from low differences](chapters/35-coordinate.tex#L149) | [32·4](../Pseudo-Proofs/32_coordinate/4_restart.md) | 1 / 1 | 28、29 |
| [35.5　Reduction to one coordinate](chapters/35-coordinate.tex#L181) | [32·5](../Pseudo-Proofs/32_coordinate/5_projection.md) | 4 / 4 | 14、28、29、30、34 |
| [35.6　Nonidentity lifts and common centralizers](chapters/35-coordinate.tex#L247) | [32·6](../Pseudo-Proofs/32_coordinate/6_images.md) | 2 / 2 | 2、8、28、29、34 |

<a id="part-13"></a>

## 13　Growth and the final iteration

### [36　Growth tests and matrix coefficients](chapters/36-growth.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [36.1　Testing growth in the full label group](chapters/36-growth.tex#L8) | [33·1](../Pseudo-Proofs/33_tests/1_growth.md) | 4 / 4 | 23、28、34、35 |
| [36.2　Two models on the retained coordinate](chapters/36-growth.tex#L91) | [33·2](../Pseudo-Proofs/33_tests/2_models.md) | 2 / 2 | 28、33、34、35 |
| [36.3　An upper bound on local centralizers](chapters/36-growth.tex#L136) | [33·3](../Pseudo-Proofs/33_tests/3_caps.md) | 3 / 3 | 23、26、33、34、35 |
| [36.4　Incompatible moments on the simple factor](chapters/36-growth.tex#L204) | [33·4](../Pseudo-Proofs/33_tests/4_moments.md) | 3 / 3 | 2、9、10、14、28、29、31、34、35 |

### [37　The uniform diameter bound](chapters/37-diameter.tex)

| 论文章节 | PP | 采用 / 全部 | 直接前章 |
| --- | --- | ---: | --- |
| [37.1　Changing groups on a flat interval](chapters/37-diameter.tex#L8) | [34·1](../Pseudo-Proofs/34_diameter/1_passage.md) | 2 / 2 | 28、29、30、31、35 |
| [37.2　Length and volume throughout the iteration](chapters/37-diameter.tex#L45) | [34·2](../Pseudo-Proofs/34_diameter/2_forward.md) | 3 / 3 | 28、29、30、36 |
| [37.3　Returning a short nonidentity word](chapters/37-diameter.tex#L108) | [34·3](../Pseudo-Proofs/34_diameter/3_reverse.md) | 2 / 2 | 2、28、29、30 |
| [37.4　The exponent in terms of the group order](chapters/37-diameter.tex#L167) | [34·4](../Pseudo-Proofs/34_diameter/4_diameter.md) | 1 / 1 | 2、7、28 |

## 只用到部分条目的小节

- §8.4（PP 7·4）　[`short_closure`](../Pseudo-Proofs/7_local/4_balls.md#7_local/4_balls::lem::short_closure)、[`word_data`](../Pseudo-Proofs/7_local/4_balls.md#7_local/4_balls::def::word_data)、[`local_scale`](../Pseudo-Proofs/7_local/4_balls.md#7_local/4_balls::as::local_scale)、[`local_window`](../Pseudo-Proofs/7_local/4_balls.md#7_local/4_balls::lem::local_window)、[`fixed_power`](../Pseudo-Proofs/7_local/4_balls.md#7_local/4_balls::lem::fixed_power)、[`word_model`](../Pseudo-Proofs/7_local/4_balls.md#7_local/4_balls::thm::word_model)、[`large_window`](../Pseudo-Proofs/7_local/4_balls.md#7_local/4_balls::lem::large_window)、[`large_model`](../Pseudo-Proofs/7_local/4_balls.md#7_local/4_balls::cor::large_model)
- §9.3（PP 8·3）　[`single_block`](../Pseudo-Proofs/8_soluble/3_commuting.md#8_soluble/3_commuting::lem::single_block)、[`commuting_sample`](../Pseudo-Proofs/8_soluble/3_commuting.md#8_soluble/3_commuting::thm::commuting_sample)
- §10.1（PP 9·1）　[`simultaneous`](../Pseudo-Proofs/9_commuting/1_diagonal.md#9_commuting/1_diagonal::lem::simultaneous)、[`gram`](../Pseudo-Proofs/9_commuting/1_diagonal.md#9_commuting/1_diagonal::cor::gram)
- §10.2（PP 9·2）　[`scales`](../Pseudo-Proofs/9_commuting/2_stability.md#9_commuting/2_stability::def::scales)、[`window`](../Pseudo-Proofs/9_commuting/2_stability.md#9_commuting/2_stability::as::window)
- §10.3（PP 9·3）　[`information`](../Pseudo-Proofs/9_commuting/3_information.md#9_commuting/3_information::def::information)、[`calculus`](../Pseudo-Proofs/9_commuting/3_information.md#9_commuting/3_information::lem::calculus)、[`Gaussian`](../Pseudo-Proofs/9_commuting/3_information.md#9_commuting/3_information::lem::Gaussian)
- §10.5（PP 9·5）　[`moments`](../Pseudo-Proofs/9_commuting/5_decoding.md#9_commuting/5_decoding::def::moments)、[`cuts`](../Pseudo-Proofs/9_commuting/5_decoding.md#9_commuting/5_decoding::def::cuts)、[`spectral`](../Pseudo-Proofs/9_commuting/5_decoding.md#9_commuting/5_decoding::lem::spectral)
- §12.1（PP 11·1）　[`single`](../Pseudo-Proofs/11_support/1_counting.md#11_support/1_counting::as::single)、[`intersection_tail`](../Pseudo-Proofs/11_support/1_counting.md#11_support/1_counting::lem::intersection_tail)、[`rank_difference`](../Pseudo-Proofs/11_support/1_counting.md#11_support/1_counting::lem::rank_difference)、[`separated_count`](../Pseudo-Proofs/11_support/1_counting.md#11_support/1_counting::lem::separated_count)
- §12.2（PP 11·2）　[`window`](../Pseudo-Proofs/11_support/2_minimum.md#11_support/2_minimum::as::window)、[`dyadic_count`](../Pseudo-Proofs/11_support/2_minimum.md#11_support/2_minimum::lem::dyadic_count)、[`support_test`](../Pseudo-Proofs/11_support/2_minimum.md#11_support/2_minimum::lem::support_test)、[`long_support`](../Pseudo-Proofs/11_support/2_minimum.md#11_support/2_minimum::cor::long_support)
- §12.3（PP 11·3）　[`rectangle`](../Pseudo-Proofs/11_support/3_probes.md#11_support/3_probes::def::rectangle)、[`weighted_rank`](../Pseudo-Proofs/11_support/3_probes.md#11_support/3_probes::def::weighted_rank)、[`stable_minima`](../Pseudo-Proofs/11_support/3_probes.md#11_support/3_probes::lem::stable_minima)、[`uniform_pair`](../Pseudo-Proofs/11_support/3_probes.md#11_support/3_probes::lem::uniform_pair)、[`linear_probes`](../Pseudo-Proofs/11_support/3_probes.md#11_support/3_probes::thm::linear_probes)
- §12.4（PP 11·4）　[`repair`](../Pseudo-Proofs/11_support/4_descent.md#11_support/4_descent::lem::repair)
