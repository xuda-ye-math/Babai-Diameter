# PP 与论文逐节对照

[结构与审读记录](WRITING-PLAN.md) · [论文入口](main.tex) · [证明源](../Pseudo-Proofs/README.md)

从 [PP 34·4](../Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) 回溯，143 个编号文件中用到 143 个，554 个数学条目中用到 554 个。文献与证明内的公式不单列。

| 结果 | 陈述位置 | 证明位置 | PP |
| --- | --- | --- | --- |
| 交错群命题 | [陈述](chapters/01-introduction.tex#L15) | [证明](chapters/07-diameter.tex#L9) | [6·1](../Pseudo-Proofs/6_diameter/1_record.md#6_diameter/1_record::prop::alternating) |
| 主定理 | [陈述](chapters/01-introduction.tex#L20) | [证明](chapters/36-diameter.tex#L194) | [34·4](../Pseudo-Proofs/34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) |

第 1 章先列 Thomas 和 Eberhard 的交错群命题，再陈述无条件的主定理。两项结果各在证明所在节计一次。交错群命题的推导见 §7.1，主定理的证明在 §36.4 结束。

第 2–36 章的每一节对应一个编号文件。章节链接定位 TeX 源码。末列列出该节条目在证明源中直接引用的其他论文章号，同章引用从略。

[第 1 编](#part-1) · [第 2 编](#part-2) · [第 3 编](#part-3) · [第 4 编](#part-4) · [第 5 编](#part-5) · [第 6 编](#part-6) · [第 7 编](#part-7) · [第 8 编](#part-8) · [第 9 编](#part-9) · [第 10 编](#part-10) · [第 11 编](#part-11) · [第 12 编](#part-12) · [第 13 编](#part-13)

<a id="part-1"></a>

## 1　Word length and local models

### [2　Word length and displacement](chapters/02-preliminaries.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [2.1　Word balls and local unitary models](chapters/02-preliminaries.tex#L7) | [1·1](../Pseudo-Proofs/1_foundations/1_notation.md) | 9 | – |
| [2.2　Displacement and diameter](chapters/02-preliminaries.tex#L119) | [1·2](../Pseudo-Proofs/1_foundations/2_displacement.md) | 4 | – |
| [2.3　Support and representation degrees](chapters/02-preliminaries.tex#L182) | [1·3](../Pseudo-Proofs/1_foundations/3_classical.md) | 3 | – |

### [3　Local unitary models on a word ball](chapters/03-models.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [3.1　Separating projections](chapters/03-models.tex#L8) | [2·1](../Pseudo-Proofs/2_models/1_window.md) | 8 | 2 |
| [3.2　Two consecutive commutators](chapters/03-models.tex#L136) | [2·2](../Pseudo-Proofs/2_models/2_selection.md) | 9 | – |
| [3.3　A symmetric walk with small drift](chapters/03-models.tex#L296) | [2·3](../Pseudo-Proofs/2_models/3_walk.md) | 8 | – |
| [3.4　Two averages of the second moment](chapters/03-models.tex#L434) | [2·4](../Pseudo-Proofs/2_models/4_smoothing.md) | 5 | 2 |
| [3.5　Projections along random paths](chapters/03-models.tex#L553) | [2·5](../Pseudo-Proofs/2_models/5_transfer.md) | 5 | 2 |
| [3.6　Radial concentration](chapters/03-models.tex#L702) | [2·6](../Pseudo-Proofs/2_models/6_radial.md) | 5 | 2 |
| [3.7　A change of alphabet and compression to a model](chapters/03-models.tex#L866) | [2·7](../Pseudo-Proofs/2_models/7_compression.md) | 4 | 2 |

### [4　Support in classical groups](chapters/04-support.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [4.1　Intersections after a short conjugation](chapters/04-support.tex#L6) | [3·1](../Pseudo-Proofs/3_support/1_subspaces.md) | 3 | 2 |
| [4.2　Recovering edge labels from vertex products](chapters/04-support.tex#L72) | [3·2](../Pseudo-Proofs/3_support/2_counting.md) | 5 | 2 |

<a id="part-2"></a>

## 2　Short lifts and simple factors

### [5　Quotients with soluble kernel](chapters/05-sections.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [5.1　Short lifts and derived subgroups](chapters/05-sections.tex#L8) | [4·1](../Pseudo-Proofs/4_sections/1_setup.md) | 6 | 2 |
| [5.2　Spectral blocks and commutator phases](chapters/05-sections.tex#L96) | [4·2](../Pseudo-Proofs/4_sections/2_blocks.md) | 6 | 2 |
| [5.3　A finite action on columns](chapters/05-sections.tex#L210) | [4·3](../Pseudo-Proofs/4_sections/3_columns.md) | 3 | – |
| [5.4　The order of a soluble permutation group](chapters/05-sections.tex#L282) | [4·4](../Pseudo-Proofs/4_sections/4_soluble.md) | 1 | – |
| [5.5　Lifts through two finite actions](chapters/05-sections.tex#L299) | [4·5](../Pseudo-Proofs/4_sections/5_lifting.md) | 4 | 2 |
| [5.6　Simple quotients](chapters/05-sections.tex#L393) | [4·6](../Pseudo-Proofs/4_sections/6_simple.md) | 2 | 2 |

### [6　Moments of matrix coefficients](chapters/06-moments.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [6.1　Two even moments and a spherical cap](chapters/06-moments.tex#L6) | [5·1](../Pseudo-Proofs/5_caps/1_moments.md) | 3 | – |
| [6.2　Conjugate differences of two samples](chapters/06-moments.tex#L144) | [5·2](../Pseudo-Proofs/5_caps/2_conjugacy.md) | 2 | – |

### [7　Short words in simple sections](chapters/07-diameter.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [7.1　Polynomial bounds for small factors](chapters/07-diameter.tex#L6) | [6·1](../Pseudo-Proofs/6_diameter/1_record.md) | 4 | 2 |
| [7.2　Short words in the socle](chapters/07-diameter.tex#L70) | [6·2](../Pseudo-Proofs/6_diameter/2_socle.md) | 9 | 2 |

<a id="part-3"></a>

## 3　Trace gaps and centralizers

### [8　Trace estimates and centralizer chains](chapters/08-traces.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [8.1　Averages of conjugates](chapters/08-traces.tex#L6) | [7·1](../Pseudo-Proofs/7_local/1_averages.md) | 4 | 2 |
| [8.2　A trace gap on a subspace](chapters/08-traces.tex#L116) | [7·2](../Pseudo-Proofs/7_local/2_trace.md) | 5 | 2 |
| [8.3　Entropy and square roots of states](chapters/08-traces.tex#L277) | [1·4](../Pseudo-Proofs/1_foundations/4_spectral.md) | 5 | 2 |
| [8.4　Centralizers and quotients by centralizers](chapters/08-traces.tex#L377) | [7·3](../Pseudo-Proofs/7_local/3_chains.md) | 5 | 2、5 |
| [8.5　A model inside a displacement ball](chapters/08-traces.tex#L559) | [7·4](../Pseudo-Proofs/7_local/4_balls.md) | 2 | 2、3 |

### [9　Commuting elements in soluble subgroups](chapters/09-soluble.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [9.1　A subset of small derived length](chapters/09-soluble.tex#L6) | [8·1](../Pseudo-Proofs/8_soluble/1_extraction.md) | 5 | 2、5、8 |
| [9.2　Short tests for commutation](chapters/09-soluble.tex#L136) | [8·2](../Pseudo-Proofs/8_soluble/2_short.md) | 2 | 2、8 |
| [9.3　Extracting a commuting set](chapters/09-soluble.tex#L207) | [8·3](../Pseudo-Proofs/8_soluble/3_commuting.md) | 2 | 2、5 |
| [9.4　Simple factors with short lifts](chapters/09-soluble.tex#L330) | [8·4](../Pseudo-Proofs/8_soluble/4_visible.md) | 1 | 2、5、8 |

### [10　Ranks and information in a commuting set](chapters/10-commuting.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [10.1　The Gram matrix of a commuting set](chapters/10-commuting.tex#L6) | [9·1](../Pseudo-Proofs/9_commuting/1_diagonal.md) | 2 | 2、5 |
| [10.2　Information in noisy observations](chapters/10-commuting.tex#L49) | [9·2](../Pseudo-Proofs/9_commuting/2_information.md) | 3 | 8 |

<a id="part-4"></a>

## 4　Ranks, support and moments

### [11　Compression of small ranks](chapters/11-rank.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [11.1　Slopes of a random subspace](chapters/11-rank.tex#L8) | [10·1](../Pseudo-Proofs/10_rank/1_slopes.md) | 8 | – |
| [11.2　Nearly invariant subspaces](chapters/11-rank.tex#L162) | [10·2](../Pseudo-Proofs/10_rank/2_middle.md) | 6 | – |
| [11.3　Sampling products of conjugates](chapters/11-rank.tex#L275) | [10·3](../Pseudo-Proofs/10_rank/3_sampling.md) | 4 | – |
| [11.4　Successive quotients](chapters/11-rank.tex#L391) | [10·4](../Pseudo-Proofs/10_rank/4_iteration.md) | 3 | – |
| [11.5　Products with independent conjugators](chapters/11-rank.tex#L511) | [10·5](../Pseudo-Proofs/10_rank/5_compression.md) | 2 | – |

### [12　Small support and simple sections](chapters/12-small-support.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [12.1　Counting separated elements](chapters/12-small-support.tex#L8) | [11·1](../Pseudo-Proofs/11_support/1_counting.md) | 3 | 2、4、11 |
| [12.2　Minimum support at two radii](chapters/12-small-support.tex#L106) | [11·2](../Pseudo-Proofs/11_support/2_minimum.md) | 4 | 2、8 |
| [12.3　A common flag from a short list of tests](chapters/12-small-support.tex#L213) | [11·3](../Pseudo-Proofs/11_support/3_probes.md) | 6 | – |
| [12.4　Projective representations of small degree](chapters/12-small-support.tex#L361) | [12·1](../Pseudo-Proofs/12_coordinates/1_modules.md) | 4 | 2、5、7 |

### [13　Matrix coefficients and small centralizers](chapters/13-tests.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [13.1　Conditional moments](chapters/13-tests.tex#L8) | [13·1](../Pseudo-Proofs/13_moments/1_tests.md) | 5 | 2、6 |
| [13.2　Averaging and mixtures of states](chapters/13-tests.tex#L96) | [13·2](../Pseudo-Proofs/13_moments/2_mixture.md) | 4 | 6 |
| [13.3　A trace gap and the size of a centralizer](chapters/13-tests.tex#L214) | [13·3](../Pseudo-Proofs/13_moments/3_detection.md) | 2 | 2 |

<a id="part-5"></a>

## 5　Short words in soluble groups

### [14　Characters and translates](chapters/14-shifts.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [14.1　Orders and exponents on orbits](chapters/14-shifts.tex#L8) | [14·1](../Pseudo-Proofs/14_shifts/1_soluble.md) | 3 | 5 |
| [14.2　Short sums and rational shifts](chapters/14-shifts.tex#L69) | [14·2](../Pseudo-Proofs/14_shifts/2_fourier.md) | 4 | – |
| [14.3　Frequencies of bounded rational shifts](chapters/14-shifts.tex#L148) | [14·3](../Pseudo-Proofs/14_shifts/3_frequencies.md) | 7 | – |
| [14.4　Integral polynomials on Jordan blocks](chapters/14-shifts.tex#L249) | [14·4](../Pseudo-Proofs/14_shifts/4_cyclotomic.md) | 3 | – |

### [15　Short representatives and derived length](chapters/15-depth.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [15.1　Invariance in one variable](chapters/15-depth.tex#L8) | [15·1](../Pseudo-Proofs/15_depth/1_projection.md) | 6 | 14 |
| [15.2　Detecting a derived quotient](chapters/15-depth.tex#L222) | [15·2](../Pseudo-Proofs/15_depth/2_detection.md) | 4 | 14 |
| [15.3　A nilpotent derived subgroup](chapters/15-depth.tex#L330) | [15·3](../Pseudo-Proofs/15_depth/3_tail.md) | 2 | 14 |
| [15.4　Brackets and point stabilizers](chapters/15-depth.tex#L406) | [15·4](../Pseudo-Proofs/15_depth/4_depth.md) | 4 | – |
| [15.5　Movement and derived length](chapters/15-depth.tex#L516) | [15·5](../Pseudo-Proofs/15_depth/5_support.md) | 2 | – |

### [16　Actions of normal closures](chapters/16-closures.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [16.1　Small orbits and local actions](chapters/16-closures.tex#L8) | [16·1](../Pseudo-Proofs/16_closures/1_graph.md) | 5 | 2、5、8、9 |
| [16.2　Perfect subgroups and short soluble elements](chapters/16-closures.tex#L101) | [16·2](../Pseudo-Proofs/16_closures/2_perfect.md) | 3 | 2、5、7 |

<a id="part-6"></a>

## 6　Commuting samples and measurements

### [17　Commuting samples and short products](chapters/17-extraction.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [17.1　Two bounds for commuting sets](chapters/17-extraction.tex#L8) | [17·1](../Pseudo-Proofs/17_extraction/1_commuting.md) | 3 | 2、5、8、9、15、16 |
| [17.2　Simultaneous compression of unitaries](chapters/17-extraction.tex#L112) | [18·1](../Pseudo-Proofs/18_compression/1_compression.md) | 5 | – |
| [17.3　Recording conjugates from spectral data](chapters/17-extraction.tex#L203) | [18·2](../Pseudo-Proofs/18_compression/2_marks.md) | 9 | 2 |

### [18　Restrictions of a commuting set](chapters/18-scales.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [18.1　A commuting set for the short model](chapters/18-scales.tex#L8) | [19·1](../Pseudo-Proofs/19_caps/1_windows.md) | 5 | 2 |
| [18.2　Persistence of approximate commutation](chapters/18-scales.tex#L93) | [19·2](../Pseudo-Proofs/19_caps/2_stability.md) | 1 | 2、8 |
| [18.3　Products of phases with disjoint supports](chapters/18-scales.tex#L202) | [19·3](../Pseudo-Proofs/19_caps/3_subgaussian.md) | 4 | 2、10 |
| [18.4　Ratios of phases after restriction](chapters/18-scales.tex#L336) | [19·4](../Pseudo-Proofs/19_caps/4_ratios.md) | 4 | 2、10 |

### [19　Measurements of translates](chapters/19-sampling.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [19.1　A common law for several actions](chapters/19-sampling.tex#L8) | [20·1](../Pseudo-Proofs/20_measurements/1_translates.md) | 5 | 2、10、18 |
| [19.2　A sum of trace powers](chapters/19-sampling.tex#L199) | [20·2](../Pseudo-Proofs/20_measurements/2_design.md) | 6 | – |
| [19.3　The derivative at the minimum](chapters/19-sampling.tex#L340) | [20·3](../Pseudo-Proofs/20_measurements/3_derivative.md) | 5 | 8、18 |
| [19.4　Measuring a translate](chapters/19-sampling.tex#L514) | [20·4](../Pseudo-Proofs/20_measurements/4_measurements.md) | 5 | 18 |
| [19.5　Two sets of phases](chapters/19-sampling.tex#L617) | [20·5](../Pseudo-Proofs/20_measurements/5_phase_samples.md) | 4 | 18 |

<a id="part-7"></a>

## 7　Phases and centralizers

### [20　Recovering phases](chapters/20-phase-recovery.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [20.1　One noisy observation](chapters/20-phase-recovery.tex#L8) | [21·1](../Pseudo-Proofs/21_decoding/1_noise.md) | 4 | 19 |
| [20.2　Covariances of partial products](chapters/20-phase-recovery.tex#L151) | [21·2](../Pseudo-Proofs/21_decoding/2_covariance.md) | 5 | 2、10、19 |
| [20.3　Recovery given a suffix](chapters/20-phase-recovery.tex#L279) | [21·3](../Pseudo-Proofs/21_decoding/3_decoding.md) | 4 | 10、18、19 |
| [20.4　Covering estimates for matrix images](chapters/20-phase-recovery.tex#L454) | [21·4](../Pseudo-Proofs/21_decoding/4_nets.md) | 3 | 2、19 |
| [20.5　The columns of the derivative](chapters/20-phase-recovery.tex#L546) | [21·5](../Pseudo-Proofs/21_decoding/5_width.md) | 4 | 8、18、19 |
| [20.6　A single measurement for both sets](chapters/20-phase-recovery.tex#L696) | [21·6](../Pseudo-Proofs/21_decoding/6_phases.md) | 2 | 18、19 |

### [21　The centralizer of a difference](chapters/21-centralizers.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [21.1　A partition by diagonal phases](chapters/21-centralizers.tex#L8) | [22·1](../Pseudo-Proofs/22_return/1_columns.md) | 6 | 18、19、20 |
| [21.2　Covering the columns on a sum of blocks](chapters/21-centralizers.tex#L175) | [22·2](../Pseudo-Proofs/22_return/2_blocks.md) | 5 | 18、19、20 |
| [21.3　Separation and entropy gain](chapters/21-centralizers.tex#L309) | [22·3](../Pseudo-Proofs/22_return/3_energy.md) | 2 | 20 |
| [21.4　Removing one block at a time](chapters/21-centralizers.tex#L402) | [22·4](../Pseudo-Proofs/22_return/4_return.md) | 3 | 18、20 |
| [21.5　A longer model and a finite orbit test](chapters/21-centralizers.tex#L462) | [22·5](../Pseudo-Proofs/22_return/5_layers.md) | 3 | 2、7、8、18、20 |
| [21.6　Small orbits in an abelian normal subgroup](chapters/21-centralizers.tex#L503) | [22·6](../Pseudo-Proofs/22_return/6_reset.md) | 3 | 2、5、7、9 |

### [22　Bounds for soluble subsets](chapters/22-exclusion.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [22.1　Two constructions of a commuting set](chapters/22-exclusion.tex#L8) | [23·1](../Pseudo-Proofs/23_soluble/1_activity.md) | 6 | 2、5、8、9、17、18 |
| [22.2　A central element in a normal closure](chapters/22-exclusion.tex#L164) | [23·2](../Pseudo-Proofs/23_soluble/2_return.md) | 1 | 18、20、21 |
| [22.3　The two bounds for soluble subsets](chapters/22-exclusion.tex#L218) | [23·3](../Pseudo-Proofs/23_soluble/3_exclusion.md) | 2 | 2、7、8、18、21 |

<a id="part-8"></a>

## 8　Invariant flags

### [23　Actions on a flag](chapters/23-flags.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [23.1　Ranks on successive quotients](chapters/23-flags.tex#L8) | [24·1](../Pseudo-Proofs/24_flags/1_data.md) | 8 | 2、5、8 |
| [23.2　Shortening conjugators in a classical group](chapters/23-flags.tex#L156) | [24·2](../Pseudo-Proofs/24_flags/2_classical.md) | 6 | – |
| [23.3　Differences in a nilpotent group](chapters/23-flags.tex#L365) | [24·3](../Pseudo-Proofs/24_flags/3_differences.md) | 6 | – |

### [24　Lifting through the middle quotient](chapters/24-lifting.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [24.1　Actions on two abelian sections](chapters/24-lifting.tex#L8) | [24·4](../Pseudo-Proofs/24_flags/4_actions.md) | 5 | 5、23 |
| [24.2　Correcting the primary actions](chapters/24-lifting.tex#L113) | [24·5](../Pseudo-Proofs/24_flags/5_corrections.md) | 5 | 2、23 |
| [24.3　Short pairs in the derived group](chapters/24-lifting.tex#L297) | [24·6](../Pseudo-Proofs/24_flags/6_short_conjugates.md) | 6 | 2、8、23 |
| [24.4　From the layers to the whole flag](chapters/24-lifting.tex#L469) | [24·7](../Pseudo-Proofs/24_flags/7_reversal.md) | 2 | 2、23 |

<a id="part-9"></a>

## 9　The extremal group

### [25　Relative size and natural dimension](chapters/25-comparison.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [25.1　The weight and the choice of a pair](chapters/25-comparison.tex#L8) | [25·1](../Pseudo-Proofs/25_comparison/1_weight.md) | 6 | 2、7、8、12 |
| [25.2　Actions and local models](chapters/25-comparison.tex#L138) | [25·2](../Pseudo-Proofs/25_comparison/2_windows.md) | 3 | 2、7、8、12 |
| [25.3　The cost of recording the other factors](chapters/25-comparison.tex#L175) | [25·3](../Pseudo-Proofs/25_comparison/3_records.md) | 3 | 5、7、9 |
| [25.4　Selection under restriction](chapters/25-comparison.tex#L227) | [25·4](../Pseudo-Proofs/25_comparison/4_restriction.md) | 2 | 2、5、7、12 |
| [25.5　A perfect subgroup generated from short words](chapters/25-comparison.tex#L260) | [25·5](../Pseudo-Proofs/25_comparison/5_perfect.md) | 6 | 2、5、7、16 |
| [25.6　Tests on the selected factors](chapters/25-comparison.tex#L341) | [25·6](../Pseudo-Proofs/25_comparison/6_chains.md) | 4 | 2、8 |

### [26　Displacement in a quotient](chapters/26-volume.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [26.1　Applying the flag bound in the cover](chapters/26-volume.tex#L8) | [25·7](../Pseudo-Proofs/25_comparison/7_flags.md) | 2 | 7、23、24、25 |
| [26.2　Displacement modulo a subgroup](chapters/26-volume.tex#L53) | [25·8](../Pseudo-Proofs/25_comparison/8_tower.md) | 5 | 2、25 |
| [26.3　Centralizer chains in the radical quotient](chapters/26-volume.tex#L164) | [25·9](../Pseudo-Proofs/25_comparison/9_classes.md) | 5 | 2、5、7、8、9、16、25 |

<a id="part-10"></a>

## 10　Ranks under restriction

### [27　The sum of ranks under restriction](chapters/27-rank-levels.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [27.1　The two actions on each space](chapters/27-rank-levels.tex#L8) | [26·1](../Pseudo-Proofs/26_ranks/1_actions.md) | 5 | 12、25 |
| [27.2　Weights on the image algebra](chapters/27-rank-levels.tex#L104) | [26·2](../Pseudo-Proofs/26_ranks/2_weights.md) | 6 | 25 |
| [27.3　Recovering ranks on layers](chapters/27-rank-levels.tex#L219) | [26·3](../Pseudo-Proofs/26_ranks/3_layers.md) | 2 | 23、25 |
| [27.4　A sum of difference spaces](chapters/27-rank-levels.tex#L294) | [26·4](../Pseudo-Proofs/26_ranks/4_history.md) | 4 | 25 |
| [27.5　Increasing covers by rows and columns](chapters/27-rank-levels.tex#L363) | [26·5](../Pseudo-Proofs/26_ranks/5_covers.md) | 4 | – |
| [27.6　The total rank over the restrictions](chapters/27-rank-levels.tex#L445) | [26·6](../Pseudo-Proofs/26_ranks/6_charge.md) | 3 | 25 |
| [27.7　The two types of restriction](chapters/27-rank-levels.tex#L525) | [26·7](../Pseudo-Proofs/26_ranks/7_trials.md) | 4 | 12、25、26 |

### [28　Reducing the rank bound](chapters/28-compression.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [28.1　Products of low rank](chapters/28-compression.tex#L8) | [27·1](../Pseudo-Proofs/27_compression/1_low.md) | 2 | 11、25、27 |
| [28.2　Passing from a sample to a subgroup](chapters/28-compression.tex#L51) | [27·2](../Pseudo-Proofs/27_compression/2_radius.md) | 3 | 11、25、26、27 |
| [28.3　Probes chosen before sampling](chapters/28-compression.tex#L168) | [27·3](../Pseudo-Proofs/27_compression/3_probes.md) | 2 | 12、25、27 |
| [28.4　The return to the original family](chapters/28-compression.tex#L242) | [27·4](../Pseudo-Proofs/27_compression/4_layers.md) | 2 | 2、25、26、27 |
| [28.5　Passing to the next level](chapters/28-compression.tex#L303) | [27·5](../Pseudo-Proofs/27_compression/5_transfer.md) | 1 | 25、26、27 |

<a id="part-11"></a>

## 11　Growth at a polynomial radius

### [29　A stabilizer and its orbit](chapters/29-orbit.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [29.1　Growth tests and transfers](chapters/29-orbit.tex#L8) | [28·1](../Pseudo-Proofs/28_start/1_data.md) | 5 | 2、7、8、25 |
| [29.2　Counting transfers by centralizers](chapters/29-orbit.tex#L83) | [28·2](../Pseudo-Proofs/28_start/2_chains.md) | 2 | 7、8、9、25、26 |
| [29.3　The stabilizer of a class of factors](chapters/29-orbit.tex#L127) | [28·3](../Pseudo-Proofs/28_start/3_orbit.md) | 3 | 5、7、26 |
| [29.4　The kernel on one orbit](chapters/29-orbit.tex#L190) | [28·4](../Pseudo-Proofs/28_start/4_kernel.md) | 3 | 8、25 |

### [30　The initial volume bound](chapters/30-growth.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [30.1　A common short conjugator](chapters/30-growth.tex#L8) | [28·5](../Pseudo-Proofs/28_start/5_trace.md) | 2 | 2 |
| [30.2　Models at three radii](chapters/30-growth.tex#L83) | [28·6](../Pseudo-Proofs/28_start/6_models.md) | 3 | 2、3、8、29 |
| [30.3　Soluble subgroups in word balls](chapters/30-growth.tex#L166) | [28·7](../Pseudo-Proofs/28_start/7_soluble.md) | 3 | 2、5、7、9、29 |
| [30.4　Two tests for a transfer](chapters/30-growth.tex#L234) | [28·8](../Pseudo-Proofs/28_start/8_tests.md) | 3 | 10、13、17、22、25、29 |
| [30.5　Growth at the initial radius](chapters/30-growth.tex#L375) | [28·9](../Pseudo-Proofs/28_start/9_growth.md) | 2 | 2、25、29 |

<a id="part-12"></a>

## 12　Models on one orbit

### [31　Selecting a simple factor](chapters/31-selection.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [31.1　The maximal support classes](chapters/31-selection.tex#L8) | [29·1](../Pseudo-Proofs/29_support/1_classes.md) | 4 | 2、5、7、9、25、26 |
| [31.2　A model for the orbit action](chapters/31-selection.tex#L87) | [29·2](../Pseudo-Proofs/29_support/2_models.md) | 4 | 2、3、7、8、25、30 |
| [31.3　A quotient for each block](chapters/31-selection.tex#L160) | [29·3](../Pseudo-Proofs/29_support/3_blocks.md) | 5 | 2、25、26 |
| [31.4　Displacements near a fixed vector](chapters/31-selection.tex#L227) | [29·4](../Pseudo-Proofs/29_support/4_centers.md) | 3 | 2、5、7、8、9、12、17、25、26 |

### [32　A small subspace separating short words](chapters/32-reduced-models.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [32.1　Smoothing an orbit and cutting the spectrum](chapters/32-reduced-models.tex#L8) | [30·1](../Pseudo-Proofs/30_models/1_smoothing.md) | 4 | 2、8、31 |
| [32.2　Contraction of a family of conjugates](chapters/32-reduced-models.tex#L143) | [30·2](../Pseudo-Proofs/30_models/2_conjugates.md) | 3 | 2、8、31 |
| [32.3　Separation from scalar matrices](chapters/32-reduced-models.tex#L242) | [30·3](../Pseudo-Proofs/30_models/3_adaptive.md) | 1 | 2、5、31 |
| [32.4　A bound on commuting families](chapters/32-reduced-models.tex#L318) | [30·4](../Pseudo-Proofs/30_models/4_parallel.md) | 5 | 2、8 |

### [33　A trace gap and soluble cosets](chapters/33-matching.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [33.1　Commuting normal subgroups](chapters/33-matching.tex#L8) | [30·5](../Pseudo-Proofs/30_models/5_normal.md) | 6 | 2、7、8、9、17、26、31、32 |
| [33.2　Matching translates and testing commutation](chapters/33-matching.tex#L154) | [30·6](../Pseudo-Proofs/30_models/6_matching.md) | 3 | 31 |
| [33.3　From separation to a trace gap](chapters/33-matching.tex#L278) | [30·7](../Pseudo-Proofs/30_models/7_density.md) | 5 | 2、8、31、32 |
| [33.4　Successive actions on blocks](chapters/33-matching.tex#L421) | [30·8](../Pseudo-Proofs/30_models/8_tables.md) | 3 | 2、7、8、25、31、32 |
| [33.5　Intersections with soluble cosets](chapters/33-matching.tex#L506) | [30·9](../Pseudo-Proofs/30_models/9_cosets.md) | 1 | 22、31 |

<a id="part-13"></a>

## 13　The return to the original group

### [34　Centralizers and restrictions](chapters/34-transfer.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [34.1　Two centralizer bounds on one orbit](chapters/34-transfer.tex#L8) | [31·1](../Pseudo-Proofs/31_screen/1_obstruction.md) | 1 | 2、7、10、13、17、31、33 |
| [34.2　Taking differences within a partition](chapters/34-transfer.tex#L76) | [32·1](../Pseudo-Proofs/32_progress/1_transfer.md) | 4 | 25、26、31、33 |
| [34.3　Conjugates of a high element](chapters/34-transfer.tex#L136) | [32·2](../Pseudo-Proofs/32_progress/2_high.md) | 1 | 25、27 |
| [34.4　Products of low labels](chapters/34-transfer.tex#L170) | [32·3](../Pseudo-Proofs/32_progress/3_low.md) | 1 | 25、27、28 |

### [35　A test on one coordinate](chapters/35-coordinate.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [35.1　Detecting high labels on one orbit](chapters/35-coordinate.tex#L8) | [33·1](../Pseudo-Proofs/33_coordinates/1_coordinate.md) | 4 | 7、8、13、26、27、31、33、34 |
| [35.2　The case of small natural dimension](chapters/35-coordinate.tex#L111) | [33·2](../Pseudo-Proofs/33_coordinates/2_small.md) | 1 | 2、4、12、25、31、33、34 |

### [36　The diameter bound](chapters/36-diameter.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [36.1　Testing the volume before and after a restriction](chapters/36-diameter.tex#L10) | [34·1](../Pseudo-Proofs/34_diameter/1_passage.md) | 4 | 25、26、27、28、31、34、35 |
| [36.2　The iteration through the rank levels](chapters/36-diameter.tex#L77) | [34·2](../Pseudo-Proofs/34_diameter/2_forward.md) | 3 | 25、26、27、28、30、35 |
| [36.3　Returning an element to the natural module](chapters/36-diameter.tex#L136) | [34·3](../Pseudo-Proofs/34_diameter/3_reverse.md) | 2 | 2、25、26、27、28 |
| [36.4　The diameter in terms of the group order](chapters/36-diameter.tex#L184) | [34·4](../Pseudo-Proofs/34_diameter/4_diameter.md) | 1 | 2、7、25 |
