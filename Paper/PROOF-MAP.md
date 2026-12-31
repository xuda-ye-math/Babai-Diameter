# PP 与论文逐节对照

[结构与审读记录](WRITING-PLAN.md) · [论文入口](main.tex) · [证明源](../Pseudo-Proofs/README.md)

从 [PP 22·5](../Pseudo-Proofs/22_diameter/5_uniform.md#22_diameter/5_uniform::thm::main) 回溯，92 个编号文件中用到 92 个，394 个数学条目中用到 394 个。文献与证明内的公式不单列。

| 结果 | 陈述位置 | 证明位置 | PP |
| --- | --- | --- | --- |
| 交错群命题 | [陈述](chapters/01-introduction.tex#L15) | [证明](chapters/06-diameter.tex#L9) | [5·1](../Pseudo-Proofs/5_diameter/1_bounds.md#5_diameter/1_bounds::prop::alternating) |
| 主定理 | [陈述](chapters/01-introduction.tex#L20) | [证明](chapters/25-bound.tex#L275) | [22·5](../Pseudo-Proofs/22_diameter/5_uniform.md#22_diameter/5_uniform::thm::main) |

第 1 章先列 Thomas 和 Eberhard 的交错群命题，再陈述主定理。正文将有限单群分类作为已知定理使用，[Lean 声明](verification.tex)保留分类前提。两项结果各在证明所在节计一次。交错群命题的推导见 §6.1，主定理的证明在 §25.5 结束。

第 2–25 章的每一节对应一个编号文件。章节链接定位 TeX 源码。末列列出该节条目在证明源中直接引用的其他论文章号，同章引用从略。

[第 1 编](#part-1) · [第 2 编](#part-2) · [第 3 编](#part-3) · [第 4 编](#part-4) · [第 5 编](#part-5) · [第 6 编](#part-6) · [第 7 编](#part-7)

<a id="part-1"></a>

## 1　Word length and local models

### [2　Word length and displacement](chapters/02-preliminaries.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [2.1　Word balls and local unitary models](chapters/02-preliminaries.tex#L6) | [1·1](../Pseudo-Proofs/1_foundations/1_notation.md) | 10 | – |
| [2.2　Displacement and diameter](chapters/02-preliminaries.tex#L129) | [1·2](../Pseudo-Proofs/1_foundations/2_displacement.md) | 3 | – |
| [2.3　Classical groups and representation degrees](chapters/02-preliminaries.tex#L177) | [1·3](../Pseudo-Proofs/1_foundations/3_classical.md) | 3 | – |
| [2.4　Entropy and binary measurements](chapters/02-preliminaries.tex#L213) | [1·4](../Pseudo-Proofs/1_foundations/4_spectral.md) | 4 | – |

### [3　Local unitary models on a word ball](chapters/03-models.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [3.1　Separating projections](chapters/03-models.tex#L8) | [2·1](../Pseudo-Proofs/2_models/1_window.md) | 8 | 2 |
| [3.2　Two consecutive commutators](chapters/03-models.tex#L170) | [2·2](../Pseudo-Proofs/2_models/2_selection.md) | 9 | – |
| [3.3　A symmetric walk with small drift](chapters/03-models.tex#L358) | [2·3](../Pseudo-Proofs/2_models/3_walk.md) | 8 | – |
| [3.4　Two averages of the second moment](chapters/03-models.tex#L522) | [2·4](../Pseudo-Proofs/2_models/4_smoothing.md) | 5 | 2 |
| [3.5　Projections along random paths](chapters/03-models.tex#L684) | [2·5](../Pseudo-Proofs/2_models/5_transfer.md) | 5 | 2 |
| [3.6　Radial concentration](chapters/03-models.tex#L864) | [2·6](../Pseudo-Proofs/2_models/6_radial.md) | 5 | 2 |
| [3.7　A change of alphabet and compression to a model](chapters/03-models.tex#L1042) | [2·7](../Pseudo-Proofs/2_models/7_compression.md) | 4 | 2 |

<a id="part-2"></a>

## 2　Simple sections and short words

### [4　Quotients with soluble kernel](chapters/04-sections.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [4.1　Lifts and derived groups](chapters/04-sections.tex#L6) | [3·1](../Pseudo-Proofs/3_sections/1_setup.md) | 7 | 2 |
| [4.2　The permutation of the blocks](chapters/04-sections.tex#L126) | [3·2](../Pseudo-Proofs/3_sections/2_blocks.md) | 6 | 2 |
| [4.3　Commutators on a fixed block](chapters/04-sections.tex#L267) | [3·3](../Pseudo-Proofs/3_sections/3_columns.md) | 3 | – |
| [4.4　Soluble permutation groups](chapters/04-sections.tex#L380) | [3·4](../Pseudo-Proofs/3_sections/4_soluble.md) | 1 | – |
| [4.5　The three actions on simple factors](chapters/04-sections.tex#L408) | [3·5](../Pseudo-Proofs/3_sections/5_lifting.md) | 4 | 2 |
| [4.6　A representation of a single factor](chapters/04-sections.tex#L564) | [3·6](../Pseudo-Proofs/3_sections/6_simple.md) | 2 | 2 |

### [5　Moments and conjugates of a difference](chapters/05-moments.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [5.1　Two even moments of an inner product](chapters/05-moments.tex#L6) | [4·1](../Pseudo-Proofs/4_caps/1_moments.md) | 3 | – |
| [5.2　The distribution of conjugates](chapters/05-moments.tex#L152) | [4·2](../Pseudo-Proofs/4_caps/2_conjugacy.md) | 2 | – |

### [6　Short words in simple sections](chapters/06-diameter.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [6.1　Diameter estimates](chapters/06-diameter.tex#L6) | [5·1](../Pseudo-Proofs/5_diameter/1_bounds.md) | 5 | 2 |
| [6.2　Lifts of socle generators](chapters/06-diameter.tex#L69) | [5·2](../Pseudo-Proofs/5_diameter/2_socle.md) | 4 | 2、4 |

### [7　Trace estimates and centralizer chains](chapters/07-traces.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [7.1　Averages and spectral projections](chapters/07-traces.tex#L6) | [6·1](../Pseudo-Proofs/6_local/1_averages.md) | 4 | 2 |
| [7.2　A trace gap on a smaller ball](chapters/07-traces.tex#L118) | [6·2](../Pseudo-Proofs/6_local/2_trace.md) | 6 | 2 |
| [7.3　Chains of centralizers](chapters/07-traces.tex#L298) | [6·3](../Pseudo-Proofs/6_local/3_chains.md) | 3 | 2 |

<a id="part-3"></a>

## 3　Coefficients and characters

### [8　Short lifts and soluble subgroups](chapters/08-soluble.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [8.1　Short elements of a soluble subgroup](chapters/08-soluble.tex#L6) | [7·1](../Pseudo-Proofs/7_soluble/1_tables.md) | 2 | 2、4 |
| [8.2　Orders of simple factors with short lifts](chapters/08-soluble.tex#L101) | [7·2](../Pseudo-Proofs/7_soluble/2_visible.md) | 2 | 2、4、7 |

### [9　Matrix coefficients and small centralizers](chapters/09-tests.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [9.1　Moments of translates](chapters/09-tests.tex#L6) | [8·1](../Pseudo-Proofs/8_moments/1_tests.md) | 8 | 2、5 |
| [9.2　Averages of conjugates and mixtures of states](chapters/09-tests.tex#L169) | [8·2](../Pseudo-Proofs/8_moments/2_mixture.md) | 4 | 5 |
| [9.3　Small coefficients and the dimension](chapters/09-tests.tex#L356) | [8·3](../Pseudo-Proofs/8_moments/3_detection.md) | 1 | 2 |

### [10　Characters and translates](chapters/10-shifts.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [10.1　Soluble permutation and linear groups](chapters/10-shifts.tex#L6) | [9·1](../Pseudo-Proofs/9_shifts/1_soluble.md) | 2 | 4 |
| [10.2　Small characters on a set of translates](chapters/10-shifts.tex#L68) | [9·2](../Pseudo-Proofs/9_shifts/2_fourier.md) | 4 | – |
| [10.3　Frequencies of a rational shift](chapters/10-shifts.tex#L169) | [9·3](../Pseudo-Proofs/9_shifts/3_frequencies.md) | 7 | – |
| [10.4　Polynomials on the generalized eigenspaces](chapters/10-shifts.tex#L310) | [9·4](../Pseudo-Proofs/9_shifts/4_cyclotomic.md) | 3 | – |

<a id="part-4"></a>

## 4　Subgroups and displacement

### [11　A model for the original group](chapters/11-scales.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [11.1　Scales on a sequence of classical groups](chapters/11-scales.tex#L6) | [10·1](../Pseudo-Proofs/10_scales/1_parameters.md) | 2 | 2 |
| [11.2　The model and the cutoff](chapters/11-scales.tex#L62) | [10·2](../Pseudo-Proofs/10_scales/2_mother.md) | 2 | 2、3、7 |
| [11.3　Derived length from local volume](chapters/11-scales.tex#L99) | [10·3](../Pseudo-Proofs/10_scales/3_soluble_depth.md) | 3 | 2、4、10 |

### [12　Residual subgroups and their centralizers](chapters/12-residuals.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [12.1　Residuals and short generators](chapters/12-residuals.tex#L6) | [11·1](../Pseudo-Proofs/11_residuals/1_generation.md) | 5 | 2、4、6、11 |
| [12.2　A model on a centralizer quotient](chapters/12-residuals.tex#L100) | [11·2](../Pseudo-Proofs/11_residuals/2_quotients.md) | 8 | 2、7、11 |
| [12.3　Normal subgroups of the quotient](chapters/12-residuals.tex#L274) | [11·3](../Pseudo-Proofs/11_residuals/3_normal.md) | 4 | 2、4、6、8、11 |
| [12.4　Short tests for normal closures](chapters/12-residuals.tex#L373) | [11·4](../Pseudo-Proofs/11_residuals/4_tests.md) | 5 | 2、4、6、7、11 |

### [13　Displacement on successive quotients](chapters/13-states.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [13.1　States on coset spaces](chapters/13-states.tex#L6) | [12·1](../Pseudo-Proofs/12_states/1_state.md) | 8 | 2、11、12 |
| [13.2　Fibres and strict decreases](chapters/13-states.tex#L140) | [12·2](../Pseudo-Proofs/12_states/2_fibres.md) | 3 | 2、11、12 |
| [13.3　Commuting normal closures](chapters/13-states.tex#L182) | [12·3](../Pseudo-Proofs/12_states/3_disjoint.md) | 6 | 2、11、12 |
| [13.4　Conjugation by words in a subgroup](chapters/13-states.tex#L268) | [12·4](../Pseudo-Proofs/12_states/4_sparse.md) | 1 | 2、12 |

<a id="part-5"></a>

## 5　Entropy and centralizers

### [14　Entropy of two random products](chapters/14-entropy.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [14.1　Entropy increments and channels](chapters/14-entropy.tex#L6) | [13·1](../Pseudo-Proofs/13_charges/1_channels.md) | 9 | 2、11、12 |
| [14.2　Conjugation with a label register](chapters/14-entropy.tex#L265) | [13·2](../Pseudo-Proofs/13_charges/2_labels.md) | 6 | 2、11、12 |
| [14.3　Families centralizing a table](chapters/14-entropy.tex#L549) | [13·3](../Pseudo-Proofs/13_charges/3_powers.md) | 3 | 2、9、11、12 |

### [15　The cost of passing to a subgroup](chapters/15-decreases.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [15.1　Test words in a residual subgroup](chapters/15-decreases.tex#L6) | [13·4](../Pseudo-Proofs/13_charges/4_test_words.md) | 5 | 2、11、12 |
| [15.2　Commuting subgroups and entropy](chapters/15-decreases.tex#L290) | [13·5](../Pseudo-Proofs/13_charges/5_commuting.md) | 2 | 2、11、12、14 |
| [15.3　The loss at a centralizer passage](chapters/15-decreases.tex#L447) | [13·6](../Pseudo-Proofs/13_charges/6_decreases.md) | 4 | 2、11、12、13、14 |

### [16　Element orders and random differences](chapters/16-orders.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [16.1　Gaussian mixtures and averages of states](chapters/16-orders.tex#L6) | [14·1](../Pseudo-Proofs/14_orders/1_Gaussian.md) | 6 | 2、14 |
| [16.2　A cycle of length twice the order](chapters/16-orders.tex#L242) | [14·2](../Pseudo-Proofs/14_orders/2_pair.md) | 8 | 2 |
| [16.3　Excluding small orders on a ball](chapters/16-orders.tex#L613) | [14·3](../Pseudo-Proofs/14_orders/3_single.md) | 2 | 2 |
| [16.4　The centralizer of a difference](chapters/16-orders.tex#L683) | [14·4](../Pseudo-Proofs/14_orders/4_retained.md) | 1 | 2、5、9 |

### [17　Two word balls for a small generating set](chapters/17-windows.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [17.1　Radii and dimensions](chapters/17-windows.tex#L6) | [15·1](../Pseudo-Proofs/15_windows/1_scales.md) | 5 | 2、3、6、11、12、13 |
| [17.2　Short lifts of the socle](chapters/17-windows.tex#L73) | [15·2](../Pseudo-Proofs/15_windows/2_lifts.md) | 3 | 4、6、11 |
| [17.3　Projection on the smaller ball](chapters/17-windows.tex#L145) | [15·3](../Pseudo-Proofs/15_windows/3_narrow.md) | 5 | 2、4、6、7、8、11、12、13、15 |
| [17.4　A centralizer and powers of its defining element](chapters/17-windows.tex#L251) | [15·4](../Pseudo-Proofs/15_windows/4_step.md) | 4 | 2、9、11、13、15、16 |

<a id="part-6"></a>

## 6　Derived length and conjugation

### [18　Derived length on a large subset](chapters/18-depth.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [18.1　A local action on blocks](chapters/18-depth.tex#L8) | [16·1](../Pseudo-Proofs/16_depth/1_images.md) | 3 | 2、4、8、11、12 |
| [18.2　Short commutator trees](chapters/18-depth.tex#L119) | [16·2](../Pseudo-Proofs/16_depth/2_trees.md) | 3 | 2、4、11 |
| [18.3　Prescribing the images of blocks](chapters/18-depth.tex#L271) | [16·3](../Pseudo-Proofs/16_depth/3_records.md) | 3 | 2、4、11、14 |
| [18.4　Orbits of derived groups](chapters/18-depth.tex#L388) | [16·4](../Pseudo-Proofs/16_depth/4_codes.md) | 4 | 2、4、11 |
| [18.5　Choosing a subset of small derived length](chapters/18-depth.tex#L519) | [16·5](../Pseudo-Proofs/16_depth/5_depth.md) | 2 | 2、4、11、12 |

### [19　Permutations of weighted points](chapters/19-clusters.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [19.1　From short relations to spectral projections](chapters/19-clusters.tex#L6) | [17·1](../Pseudo-Proofs/17_packing/1_clusters.md) | 13 | 2、4、16 |

### [20　Central phases and projection bounds](chapters/20-packing.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [20.1　A bound for separated elements of a soluble group](chapters/20-packing.tex#L8) | [17·2](../Pseudo-Proofs/17_packing/2_phases.md) | 9 | 2、4、14、19 |
| [20.2　Projection of a table with separated elements](chapters/20-packing.tex#L395) | [17·3](../Pseudo-Proofs/17_packing/3_bounds.md) | 5 | 2、4、11、12、13、18、19 |
| [20.3　Small coefficients and commuting sets](chapters/20-packing.tex#L510) | [17·4](../Pseudo-Proofs/17_packing/4_small.md) | 3 | 2、4、11、12、13 |

### [21　A small orbit under conjugation](chapters/21-common-orbit.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [21.1　Two actions of the differences within classes](chapters/21-common-orbit.tex#L8) | [18·1](../Pseudo-Proofs/18_freezing/1_actions.md) | 6 | 2、4、6 |
| [21.2　Short elements and a rational representation](chapters/21-common-orbit.tex#L165) | [18·2](../Pseudo-Proofs/18_freezing/2_translations.md) | 6 | 2、4、10 |
| [21.3　A fixed element from the joint characters](chapters/21-common-orbit.tex#L297) | [18·3](../Pseudo-Proofs/18_freezing/3_frequencies.md) | 2 | 10 |
| [21.4　An orbit bound on the whole set](chapters/21-common-orbit.tex#L434) | [18·4](../Pseudo-Proofs/18_freezing/4_records.md) | 2 | 2、4、6、11、12 |

<a id="part-7"></a>

## 7　Paths and the diameter bound

### [22　Equivariant paths and projections](chapters/22-paths.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [22.1　The Gaussian measure of a comparison region](chapters/22-paths.tex#L8) | [19·1](../Pseudo-Proofs/19_paths/1_increments.md) | 4 | 2 |
| [22.2　A regularized projection onto a convex hull](chapters/22-paths.tex#L165) | [19·2](../Pseudo-Proofs/19_paths/2_bridge.md) | 9 | 2 |
| [22.3　Equivariant maps and the rank of a segment](chapters/22-paths.tex#L587) | [19·3](../Pseudo-Proofs/19_paths/3_rank.md) | 8 | 2、11 |
| [22.4　Linearization in random directions](chapters/22-paths.tex#L922) | [19·4](../Pseudo-Proofs/19_paths/4_linearization.md) | 6 | 2 |
| [22.5　The path for a large generating set](chapters/22-paths.tex#L1130) | [19·5](../Pseudo-Proofs/19_paths/5_setting.md) | 3 | 11、12、13 |

### [23　Conjugation along a path](chapters/23-conjugates.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [23.1　Choosing a law on a finite set](chapters/23-conjugates.tex#L8) | [20·1](../Pseudo-Proofs/20_conjugates/1_tilt.md) | 2 | 2、22 |
| [23.2　Contraction over two segments](chapters/23-conjugates.tex#L106) | [20·2](../Pseudo-Proofs/20_conjugates/2_pairs.md) | 2 | 2、22 |
| [23.3　Lists of conjugators](chapters/23-conjugates.tex#L288) | [20·3](../Pseudo-Proofs/20_conjugates/3_lists.md) | 7 | 2、11、12、13、22 |
| [23.4　Testing inside a subgroup](chapters/23-conjugates.tex#L552) | [20·4](../Pseudo-Proofs/20_conjugates/4_internal.md) | 2 | 6、11、12、13、21、22 |
| [23.5　Passage at the last center](chapters/23-conjugates.tex#L675) | [20·5](../Pseudo-Proofs/20_conjugates/5_contraction.md) | 1 | 12、13、22 |

### [24　Centralizers on a separating segment](chapters/24-separation.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [24.1　Displacement on the projected space](chapters/24-separation.tex#L8) | [21·1](../Pseudo-Proofs/21_separation/1_states.md) | 7 | 2、9、11、12、13、22 |
| [24.2　Large intersections](chapters/24-separation.tex#L273) | [21·2](../Pseudo-Proofs/21_separation/2_large.md) | 3 | 2、11、13、15、20、22 |
| [24.3　An interval of radii and the order of a maximizer](chapters/24-separation.tex#L329) | [21·3](../Pseudo-Proofs/21_separation/3_plateau.md) | 3 | 2、11、13、15、16、22 |
| [24.4　The initial ball for small intersections](chapters/24-separation.tex#L425) | [21·4](../Pseudo-Proofs/21_separation/4_smoothing.md) | 2 | 2、11、22 |
| [24.5　The order of a difference](chapters/24-separation.tex#L461) | [21·5](../Pseudo-Proofs/21_separation/5_order.md) | 2 | 2、11、12、13、16、22 |
| [24.6　Passage to a small centralizer](chapters/24-separation.tex#L499) | [21·6](../Pseudo-Proofs/21_separation/6_small.md) | 1 | 11、13、15、20、22 |

### [25　The diameter bound](chapters/25-bound.tex)

| 论文章节 | PP | 条目数 | 直接引用的前章 |
| --- | --- | ---: | --- |
| [25.1　Five transitions](chapters/25-bound.tex#L6) | [22·1](../Pseudo-Proofs/22_diameter/1_steps.md) | 4 | 2、11、12、13、15、17、22、23、24 |
| [25.2　Total loss at strict steps](chapters/25-bound.tex#L85) | [22·2](../Pseudo-Proofs/22_diameter/2_totals.md) | 4 | 12、13、14、15 |
| [25.3　Radius, length and center of a prefix](chapters/25-bound.tex#L145) | [22·3](../Pseudo-Proofs/22_diameter/3_prefix.md) | 3 | 11、12、13、15 |
| [25.4　Termination for classical groups](chapters/25-bound.tex#L234) | [22·4](../Pseudo-Proofs/22_diameter/4_termination.md) | 2 | 2、11、12、13 |
| [25.5　Proof for all nonabelian finite simple groups](chapters/25-bound.tex#L272) | [22·5](../Pseudo-Proofs/22_diameter/5_uniform.md) | 1 | 2、6 |
