# A quasipolynomial diameter bound for finite simple groups

Write $\Delta(G,S)$ for the diameter of the undirected Cayley graph with generators $S$, and $\Delta(G)$ for its maximum over generating sets. All logarithms are natural.

**[Proposition 1](6_diameter/1_record.md#6_diameter/1_record::prop::alternating) (Thomas and Eberhard).** There is an absolute constant $c$ such that $\Delta(A_n)\le n^c$ for every $n\ge5$.

**[Theorem 1](34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main).** Let $G$ be a nonabelian finite simple group and $S$ any generating set of $G$. Put $X=\lceil\log |G|\rceil$. Then

$$
                \Delta(G,S)\le X^{O((\log X)^{1/2})}.
$$

Equivalently, there is an absolute constant $C$ such that

$$
                \log\Delta(G,S)\le C(\log X)^{3/2}.
$$

Replacing the exponent $3/2$ in the second inequality by $1$ gives $\Delta(G,S)\le X^C$, the bound conjectured by Babai.

[Proof of Theorem 1](34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) · [References](references.md) · [Offline reader](dependencies.html) · [Dependency graph](dependencies.html?graph=1) · [中文界面](dependencies.html?lang=zh)

Proposition 1 is a known result. The [formalized proof](https://github.com/seaneberhard/alternating-diameter-lean/blob/cbf53a612b7e1b69a4e7524b0772108b6903a3a3/diameter/Improved/Main.lean#L101-L106) gives the stronger explicit bound $C_0n^{18}$. We use Proposition 1 in the [polynomial bounds for sections and transitive actions](6_diameter/1_record.md#6_diameter/1_record::lem::small). Theorem 1 is stated unconditionally and uses the classification of finite simple groups.

## Which version to read

These notes and the [313-page manuscript](../Paper/main.pdf) prove the same bound with the fixed exponent $3/2$. Read the [statement](../Paper/main.pdf#page=17) and the [proof in Section 36.4](../Paper/main.pdf#page=300). The [section map](../Paper/PROOF-MAP.md) matches the 143 numbered files to the manuscript. The [offline reader](dependencies.html) uses the [page map](../Paper/pages.json) to open the corresponding PDF pages. Keep `Paper/` and `Pseudo-Proofs/` side by side when reading locally.

The earlier bound with exponent $3/2+\varepsilon$ for each fixed $\varepsilon>0$ appears in the [446-page manuscript](../Paper/archive/446-pages/Paper/main.pdf). Its [reader](../Paper/archive/446-pages/Pseudo-Proofs/dependencies.html) and [proof notes](https://github.com/xuda-ye-math/Babai-Diameter/tree/2da0f8bb68d7fd2f18e6f1eae083da06eb02daab/Pseudo-Proofs) retain the original numbering.

The [Lean development](../Lean/BabaiDiameter/Main.lean) proves the preliminary bound $\log\Delta(G,S)=O((\log X)^2)$ with an explicit classification hypothesis. The proof of Theorem 1 here is a mathematical argument in Markdown. It has not been verified in Lean.

## Where the exponent comes from

1. **Compare generating sets.** Keep the original log-order bound $Z$ fixed. Inside the proof put $B_0=\log Z$, $\ell=1+\log(1+B_0)$ and $K=\log\lceil\exp(B_0\ell)\rceil$. The [comparison](25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) rewards a decrease of natural dimension and controls the loss in relative size of the generating set. With $v=K^{.4999}$ and $L=K^{.5004}$ the two terms of the [cost](25_comparison/1_weight.md#25_comparison/1_weight::def::weight) are bounded by
   $$
   O(Kv\ell+K^2/L)=O(K^{1.4999}\ell+K^{1.4996})=O(B_0^{3/2}).
   $$
2. **Limit the number of restrictions.** At a fixed level, a restriction either records a measurable loss of rank or allows a [change of level](27_compression/5_transfer.md#27_compression/5_transfer::thm::passage). The [sum of ranks](26_ranks/6_charge.md#26_ranks/6_charge::prop::sum) limits the first kind. Failures of the [two volume tests](34_diameter/1_passage.md#34_diameter/1_passage::def::tests) increase the number of available labels. The [prefix estimate](34_diameter/2_forward.md#34_diameter/2_forward::lem::prefix) bounds both the lost volume and the radius needed for the next step.
3. **Return to the natural module.** The [forward iteration](34_diameter/2_forward.md#34_diameter/2_forward::prop::forward) ends at a level where all measured ranks are small. The [reverse iteration](34_diameter/3_reverse.md#34_diameter/3_reverse::prop::impossible) lifts a nonidentity element to the original group of natural dimension $n$. Its support is $O_t(nK^{-2.4})$, contradicting the [lower bound](25_comparison/2_windows.md#25_comparison/2_windows::lem::windows) at its displacement. Taking $Z=X$ in the final step gives Theorem 1.

## File dependencies

Each arrow points from a prerequisite to a module that uses it. The diagrams omit arrows already implied by a longer path. The [interactive graph](dependencies.html?graph=1) also shows direct dependencies between individual statements.

### Word balls, simple sections and local models

```mermaid
flowchart BT
    mR["R References"] --> m1x3["1·3 Classical groups"] --> m3x1["3·1 Short conjugation"] --> m3x2["3·2 Support count"]
    mR --> m2x1["2·1 Short commutators"] --> m2x2["2·2 Selection"] --> m2x3["2·3 Random paths"] --> m2x4["2·4 Smoothing"] --> m2x5["2·5 Projection estimates"] --> m2x6["2·6 Radial bounds"] --> m2x7["2·7 Local model"] --> m7x4["7·4 Simple groups"]
    mR --> m4x1["4·1 Sections"] --> m4x2["4·2 Spectral blocks"] --> m4x3["4·3 Phase columns"] --> m4x5["4·5 Lifting"] --> m4x6["4·6 Simple quotients"]
    m1x1["1·1 Notation"] --> m1x2["1·2 Displacement"] --> m2x1
    m1x1 --> m1x3 --> m4x6
    m1x1 --> m1x4["1·4 Measurements"] --> m7x3["7·3 Centralizer chains"]
    m1x1 --> m4x1 --> m7x3
    m1x1 --> m7x1["7·1 Conjugate averages"] --> m7x2["7·2 Trace gap"] --> m7x3
    m1x3 --> m6x1["6·1 Small factors"] --> m6x2["6·2 Socle"]
    m1x3 --> m7x4
    m7x2 --> m7x4
    m4x4["4·4 Soluble actions"]
    m5x1["5·1 Spherical caps"]
    m5x2["5·2 Conjugate differences"]
```

### Soluble sets, rank, support and moments

```mermaid
flowchart BT
    m1x1["1·1 Notation"] --> m13x1["13·1 Posterior moments"] --> m13x2["13·2 Mixtures"] --> m13x3["13·3 Detection"]
    m1x3["1·3 Classical groups"] --> m8x4["8·4 Visible factors"]
    m1x4["1·4 Measurements"] --> m9x2["9·2 Information"]
    m3x1["3·1 Short conjugation"] --> m11x1["11·1 Separated count"] --> m11x2["11·2 Minimum support"]
    m4x2["4·2 Spectral blocks"] --> m9x1["9·1 Commuting ranks"]
    m4x3["4·3 Phase columns"] --> m8x1["8·1 Soluble samples"] --> m8x2["8·2 Short tests"] --> m8x3["8·3 Commuting words"]
    m4x4["4·4 Soluble actions"] --> m8x1
    m4x5["4·5 Lifting"] --> m8x4
    m4x6["4·6 Simple quotients"] --> m12x1["12·1 Projective degrees"]
    m5x1["5·1 Spherical caps"] --> m13x2
    m5x2["5·2 Conjugate differences"] --> m13x1
    m6x1["6·1 Small factors"] --> m12x1
    m7x2["7·2 Trace gap"] --> m8x1
    m7x2 --> m8x4
    m7x3["7·3 Centralizer chains"] --> m8x2
    m7x3 --> m11x2
    m10x1["10·1 Slopes"] --> m10x2["10·2 Middle quotient"] --> m10x3["10·3 Sampling"] --> m10x4["10·4 Iteration"] --> m10x5["10·5 Rank compression"]
    m10x1 --> m11x1 --> m11x3["11·3 Common flag"]
```

### Rational shifts, derived length and short actions

```mermaid
flowchart BT
    m1x1["1·1 Notation"] --> m18x2["18·2 Spectral records"]
    m4x4["4·4 Soluble actions"] --> m14x1["14·1 Linear groups"] --> m15x2["15·2 Derived quotients"] --> m15x3["15·3 Short representatives"] --> m15x5["15·5 Stabilizers"] --> m17x1["17·1 Commuting samples"]
    m4x6["4·6 Simple quotients"] --> m16x2["16·2 Perfect subgroups"]
    m6x2["6·2 Socle"] --> m16x2
    m8x1["8·1 Soluble samples"] --> m16x1["16·1 Local actions"] --> m17x1
    m8x3["8·3 Commuting words"] --> m17x1
    m14x2["14·2 Rational shifts"] --> m15x1["15·1 One variable"] --> m15x2
    m14x3["14·3 Frequencies"] --> m14x4["14·4 Integral projections"] --> m15x1
    m15x4["15·4 Derived length"] --> m15x5
    m18x1["18·1 Joint compression"] --> m18x2
```

### Measurements, return and exclusion of soluble sets

```mermaid
flowchart BT
    m1x1["1·1 Notation"] --> m19x1["19·1 Commuting tests"] --> m20x1["20·1 Translates"] --> m20x2["20·2 Convex design"] --> m20x3["20·3 Trace derivatives"] --> m20x4["20·4 Spectral cuts"] --> m21x3["21·3 Decoding"] --> m21x6["21·6 Joint measurement"] --> m22x1["22·1 Tensor columns"] --> m22x2["22·2 Retained blocks"] --> m22x3["22·3 Separation"] --> m22x4["22·4 Displacement"] --> m22x5["22·5 Long model"] --> m22x6["22·6 Return"] --> m23x2["23·2 Return contradiction"] --> m23x3["23·3 Soluble exclusion"]
    m1x4["1·4 Measurements"] --> m19x2["19·2 Stability"] --> m23x1["23·1 Centralizer activity"] --> m23x3
    m4x6["4·6 Simple quotients"] --> m22x6
    m6x1["6·1 Small factors"] --> m22x5
    m6x2["6·2 Socle"] --> m22x6
    m7x3["7·3 Centralizer chains"] --> m22x5
    m8x1["8·1 Soluble samples"] --> m22x6
    m8x4["8·4 Visible factors"] --> m22x6
    m9x2["9·2 Information"] --> m19x3["19·3 Phase products"] --> m19x4["19·4 Phase ratios"] --> m20x5["20·5 Phase samples"] --> m21x1["21·1 Noise"] --> m21x2["21·2 Covariance"] --> m21x3
    m9x2 --> m20x1
    m17x1["17·1 Commuting samples"] --> m23x1
    m18x2["18·2 Spectral records"] --> m23x1
    m19x1 --> m23x1
    m20x2 --> m21x4["21·4 Column nets"] --> m21x5["21·5 Truncation"] --> m21x6
    m20x3 --> m20x5 --> m21x5
```

### Invariant flags, comparison and changes of level

```mermaid
flowchart BT
    m1x3["1·3 Classical groups"] --> m24x1["24·1 Invariant flags"] --> m24x2["24·2 Classical factors"] --> m24x4["24·4 Soluble projections"] --> m24x5["24·5 Corrections"] --> m24x6["24·6 Short conjugates"] --> m24x7["24·7 Return through flags"] --> m25x7["25·7 Flag estimates"] --> m27x4["27·4 Layer choice"] --> m27x5["27·5 Change of level"]
    m4x1["4·1 Sections"] --> m24x1 --> m24x3["24·3 Orbit words"] --> m24x4
    m6x2["6·2 Socle"] --> m25x1["25·1 Potential"] --> m25x2["25·2 Parent action"] --> m25x3["25·3 Radical quotient"] --> m25x5["25·5 Perfect subgroups"] --> m25x6["25·6 Centralizer tests"] --> m27x4
    m6x2 --> m25x4["25·4 Restrictions"] --> m25x5 --> m25x7
    m7x2["7·2 Trace gap"] --> m24x1 --> m26x3["26·3 Layers"] --> m27x4
    m7x3["7·3 Centralizer chains"] --> m24x6
    m7x3 --> m25x9["25·9 Support classes"]
    m7x4["7·4 Simple groups"] --> m25x1
    m8x4["8·4 Visible factors"] --> m25x3 --> m25x8["25·8 Displacement"] --> m26x7["26·7 Trials"] --> m27x1["27·1 Low ranks"] --> m27x2["27·2 Sampling radius"] --> m27x5
    m8x4 --> m25x9
    m10x5["10·5 Rank compression"] --> m27x1 --> m27x3["27·3 Probes"] --> m27x4
    m11x2["11·2 Minimum support"] --> m25x2
    m11x3["11·3 Common flag"] --> m26x7
    m12x1["12·1 Projective degrees"] --> m25x1
    m12x1 --> m25x4 --> m25x9
    m16x2["16·2 Perfect subgroups"] --> m25x5 --> m26x1["26·1 Module actions"] --> m26x2["26·2 Rank potential"] --> m26x3
    m16x2 --> m25x9
    m26x1 --> m26x4["26·4 Rank history"] --> m26x6["26·6 Sum of ranks"] --> m26x7
    m26x2 --> m26x5["26·5 Test choice"] --> m26x6
```

### Initial growth and the action on an orbit

```mermaid
flowchart BT
    m1x3["1·3 Classical groups"] --> m28x5["28·5 Common tests"] --> m28x6["28·6 Three models"] --> m28x8["28·8 Moment tests"] --> m28x9["28·9 Starting volume"]
    m1x4["1·4 Measurements"] --> m30x4["30·4 Commuting families"] --> m30x5["30·5 Normal subgroups"] --> m30x6["30·6 Matching"] --> m30x7["30·7 Trace gap"] --> m30x8["30·8 Prefix records"] --> m30x9["30·9 Soluble cosets"]
    m7x2["7·2 Trace gap"] --> m30x4
    m7x4["7·4 Simple groups"] --> m28x1["28·1 Initial scale"] --> m28x2["28·2 Chains"] --> m28x4["28·4 Kernels"] --> m28x6
    m8x1["8·1 Soluble samples"] --> m28x7["28·7 Small samples"] --> m28x8
    m9x1["9·1 Commuting ranks"] --> m28x8
    m9x1 --> m31x1["31·1 Orbit moments"]
    m13x3["13·3 Detection"] --> m28x8
    m13x3 --> m31x1
    m17x1["17·1 Commuting samples"] --> m29x4["29·4 Central displacement"] --> m30x1["30·1 Smoothing"] --> m30x2["30·2 Conjugation"] --> m30x3["30·3 Adaptive choice"] --> m30x7
    m17x1 --> m30x5
    m18x1["18·1 Joint compression"] --> m31x1
    m23x3["23·3 Soluble exclusion"] --> m28x8
    m23x3 --> m30x9
    m25x1["25·1 Potential"] --> m28x9
    m25x4["25·4 Restrictions"] --> m28x1 --> m28x3["28·3 Slow orbit"] --> m28x4
    m25x8["25·8 Displacement"] --> m29x1["29·1 Support classes"] --> m29x2["29·2 Orbit model"] --> m29x3["29·3 Support comparison"] --> m29x4
    m25x9["25·9 Support classes"] --> m28x2
    m25x9 --> m28x3
    m25x9 --> m29x1
    m28x1 --> m28x7
    m28x5 --> m29x2 --> m30x5
    m30x8 --> m31x1
```

### Restrictions and the two iterations

```mermaid
flowchart BT
    m3x2["3·2 Support count"] --> m33x2["33·2 Small dimension"] --> m34x2["34·2 Forward iteration"] --> m34x3["34·3 Reverse iteration"] --> m34x4["34·4 Diameter bound"]
    m25x6["25·6 Centralizer tests"] --> m32x1["32·1 Restrictions"] --> m32x2["32·2 High labels"] --> m32x3["32·3 Low labels"] --> m33x1["33·1 Single coordinate"] --> m34x1["34·1 Volume tests"] --> m34x2
    m26x7["26·7 Trials"] --> m32x2
    m27x1["27·1 Low ranks"] --> m32x3
    m27x5["27·5 Change of level"] --> m34x1
    m28x9["28·9 Starting volume"] --> m34x2
    m30x9["30·9 Soluble cosets"] --> m32x1
    m30x9 --> m33x2
    m31x1["31·1 Orbit moments"] --> m33x1
    m31x1 --> m33x2
```

## File Overview

| ID | File | Role | Key tag |
|---|---|---|---|
| 1·1 | [Notation](1_foundations/1_notation.md) | Word metrics, scales and local unitary models | [`def::model`](1_foundations/1_notation.md#1_foundations/1_notation::def::model) |
| 1·2 | [Displacement](1_foundations/2_displacement.md) | Displacement and diameter | [`lem::comparison`](1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) |
| 1·3 | [Classical groups](1_foundations/3_classical.md) | Classical groups and representation degrees | [`lem::simultaneous`](1_foundations/3_classical.md#1_foundations/3_classical::lem::simultaneous) |
| 1·4 | [Measurements](1_foundations/4_spectral.md) | Measurements and spectral truncation | [`lem::truncation`](1_foundations/4_spectral.md#1_foundations/4_spectral::lem::truncation) |
| 2·1 | [Short commutators](2_models/1_window.md) | A word ball, an initial vector and short commutators | [`lem::witnesses`](2_models/1_window.md#2_models/1_window::lem::witnesses) |
| 2·2 | [Selection](2_models/2_selection.md) | Choosing two adjacent commutators | [`lem::uniform_laws`](2_models/2_selection.md#2_models/2_selection::lem::uniform_laws) |
| 2·3 | [Random paths](2_models/3_walk.md) | A symmetric walk with controlled drift and tails | [`lem::tails`](2_models/3_walk.md#2_models/3_walk::lem::tails) |
| 2·4 | [Smoothing](2_models/4_smoothing.md) | Two averages of the second moment | [`lem::projection_bounds`](2_models/4_smoothing.md#2_models/4_smoothing::lem::projection_bounds) |
| 2·5 | [Projection estimates](2_models/5_transfer.md) | Transferring projection estimates along random paths | [`lem::spectral_mass`](2_models/5_transfer.md#2_models/5_transfer::lem::spectral_mass) |
| 2·6 | [Radial bounds](2_models/6_radial.md) | Radial concentration and separated displacements | [`lem::volume`](2_models/6_radial.md#2_models/6_radial::lem::volume) |
| 2·7 | [Local model](2_models/7_compression.md) | Changing the alphabet and compressing the representation | [`thm::local_model`](2_models/7_compression.md#2_models/7_compression::thm::local_model) |
| 3·1 | [Short conjugation](3_support/1_subspaces.md) | Intersections after a short conjugation | [`lem::amplify`](3_support/1_subspaces.md#3_support/1_subspaces::lem::amplify) |
| 3·2 | [Support count](3_support/2_counting.md) | Counting elements of small support | [`thm::count`](3_support/2_counting.md#3_support/2_counting::thm::count) |
| 4·1 | [Sections](4_sections/1_setup.md) | Local models and soluble kernels | [`lem::coordinate_kernels`](4_sections/1_setup.md#4_sections/1_setup::lem::coordinate_kernels) |
| 4·2 | [Spectral blocks](4_sections/2_blocks.md) | Spectral blocks and commutator phases | [`lem::column_bound`](4_sections/2_blocks.md#4_sections/2_blocks::lem::column_bound) |
| 4·3 | [Phase columns](4_sections/3_columns.md) | A finite action on phase columns | [`lem::phase_witness`](4_sections/3_columns.md#4_sections/3_columns::lem::phase_witness) |
| 4·4 | [Soluble actions](4_sections/4_soluble.md) | Order of a soluble permutation group | [`lem::soluble_permutations`](4_sections/4_soluble.md#4_sections/4_soluble::lem::soluble_permutations) |
| 4·5 | [Lifting](4_sections/5_lifting.md) | Lifting through two finite actions | [`lem::three_actions`](4_sections/5_lifting.md#4_sections/5_lifting::lem::three_actions) |
| 4·6 | [Simple quotients](4_sections/6_simple.md) | A simple quotient with short lifts | [`thm::simple_section`](4_sections/6_simple.md#4_sections/6_simple::thm::simple_section) |
| 5·1 | [Spherical caps](5_caps/1_moments.md) | Two even moments and a spherical cap | [`lem::two_moments`](5_caps/1_moments.md#5_caps/1_moments::lem::two_moments) |
| 5·2 | [Conjugate differences](5_caps/2_conjugacy.md) | Three finite sets and conjugate differences | [`lem::three_sets`](5_caps/2_conjugacy.md#5_caps/2_conjugacy::lem::three_sets) |
| 6·1 | [Small factors](6_diameter/1_record.md) | Proposition 1 and polynomial bounds for sections and actions | [`prop::alternating`](6_diameter/1_record.md#6_diameter/1_record::prop::alternating) |
| 6·2 | [Socle](6_diameter/2_socle.md) | Short words in the socle | [`lem::isolate`](6_diameter/2_socle.md#6_diameter/2_socle::lem::isolate) |
| 7·1 | [Conjugate averages](7_local/1_averages.md) | Averages of conjugates and a spectral projection | [`lem::spectral_block`](7_local/1_averages.md#7_local/1_averages::lem::spectral_block) |
| 7·2 | [Trace gap](7_local/2_trace.md) | A uniform trace gap on a subspace | [`thm::trace_gap`](7_local/2_trace.md#7_local/2_trace::thm::trace_gap) |
| 7·3 | [Centralizer chains](7_local/3_chains.md) | Short centralizer chains | [`lem::quotient_chain`](7_local/3_chains.md#7_local/3_chains::lem::quotient_chain) |
| 7·4 | [Simple groups](7_local/4_balls.md) | Unitary models on balls of a simple group | [`lem::large_window`](7_local/4_balls.md#7_local/4_balls::lem::large_window) |
| 8·1 | [Soluble samples](8_soluble/1_extraction.md) | Reducing the derived length of a soluble sample | [`lem::derived_sample`](8_soluble/1_extraction.md#8_soluble/1_extraction::lem::derived_sample) |
| 8·2 | [Short tests](8_soluble/2_short.md) | Short tests for centralizing a subgroup of class at most two | [`lem::short_tests`](8_soluble/2_short.md#8_soluble/2_short::lem::short_tests) |
| 8·3 | [Commuting words](8_soluble/3_commuting.md) | Extracting a large commuting set of short words | [`thm::commuting_sample`](8_soluble/3_commuting.md#8_soluble/3_commuting::thm::commuting_sample) |
| 8·4 | [Visible factors](8_soluble/4_visible.md) | Total order of simple factors with short lifts | [`lem::visible_size`](8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size) |
| 9·1 | [Commuting ranks](9_commuting/1_diagonal.md) | A rank bound for commuting elements | [`cor::gram`](9_commuting/1_diagonal.md#9_commuting/1_diagonal::cor::gram) |
| 9·2 | [Information](9_commuting/2_information.md) | Information in noisy observations | [`lem::Gaussian`](9_commuting/2_information.md#9_commuting/2_information::lem::Gaussian) |
| 10·1 | [Slopes](10_rank/1_slopes.md) | Slopes of random subspaces | [`lem::uniform_intersections`](10_rank/1_slopes.md#10_rank/1_slopes::lem::uniform_intersections) |
| 10·2 | [Middle quotient](10_rank/2_middle.md) | Nearly invariant flags and the middle quotient | [`lem::middle_model`](10_rank/2_middle.md#10_rank/2_middle::lem::middle_model) |
| 10·3 | [Sampling](10_rank/3_sampling.md) | Sampling products of conjugates | [`lem::sample_step`](10_rank/3_sampling.md#10_rank/3_sampling::lem::sample_step) |
| 10·4 | [Iteration](10_rank/4_iteration.md) | Iterating on the original space | [`lem::terminal_flag`](10_rank/4_iteration.md#10_rank/4_iteration::lem::terminal_flag) |
| 10·5 | [Rank compression](10_rank/5_compression.md) | Low rank for products of short conjugates | [`lem::rank_compression`](10_rank/5_compression.md#10_rank/5_compression::lem::rank_compression) |
| 11·1 | [Separated count](11_support/1_counting.md) | Counting separated elements of small support | [`lem::separated_count`](11_support/1_counting.md#11_support/1_counting::lem::separated_count) |
| 11·2 | [Minimum support](11_support/2_minimum.md) | Minimum support on two word scales | [`cor::long_support`](11_support/2_minimum.md#11_support/2_minimum::cor::long_support) |
| 11·3 | [Common flag](11_support/3_probes.md) | Testing a common flag and adjusting its middle quotient | [`lem::repair`](11_support/3_probes.md#11_support/3_probes::lem::repair) |
| 12·1 | [Projective degrees](12_coordinates/1_modules.md) | Small projective degrees and soluble kernels | [`lem::section`](12_coordinates/1_modules.md#12_coordinates/1_modules::lem::section) |
| 13·1 | [Posterior moments](13_moments/1_tests.md) | Conditional moments with normalized Hilbert–Schmidt errors | [`lem::translated`](13_moments/1_tests.md#13_moments/1_tests::lem::translated) |
| 13·2 | [Mixtures](13_moments/2_mixture.md) | Reducing the coefficients while keeping the state density bounded | [`lem::mixture`](13_moments/2_mixture.md#13_moments/2_mixture::lem::mixture) |
| 13·3 | [Detection](13_moments/3_detection.md) | Detecting a centralizer in one coordinate | [`lem::projection`](13_moments/3_detection.md#13_moments/3_detection::lem::projection) |
| 14·1 | [Linear groups](14_shifts/1_soluble.md) | Orders of soluble linear groups and exponents on orbits | [`lem::orbit_exponent`](14_shifts/1_soluble.md#14_shifts/1_soluble::lem::orbit_exponent) |
| 14·2 | [Rational shifts](14_shifts/2_fourier.md) | Short sums and rational shifts | [`lem::shift_space`](14_shifts/2_fourier.md#14_shifts/2_fourier::lem::shift_space) |
| 14·3 | [Frequencies](14_shifts/3_frequencies.md) | Frequencies of bounded rational shifts | [`lem::joint_witness`](14_shifts/3_frequencies.md#14_shifts/3_frequencies::lem::joint_witness) |
| 14·4 | [Integral projections](14_shifts/4_cyclotomic.md) | Integral projections at roots of unity | [`lem::joint_projection`](14_shifts/4_cyclotomic.md#14_shifts/4_cyclotomic::lem::joint_projection) |
| 15·1 | [One variable](15_depth/1_projection.md) | Invariance in one variable of a multilinear map | [`lem::one_variable`](15_depth/1_projection.md#15_depth/1_projection::lem::one_variable) |
| 15·2 | [Derived quotients](15_depth/2_detection.md) | Detecting a derived quotient by multilinear maps | [`lem::detect_quotient`](15_depth/2_detection.md#15_depth/2_detection::lem::detect_quotient) |
| 15·3 | [Short representatives](15_depth/3_tail.md) | Short representatives for a nilpotent derived subgroup | [`thm::short_tail`](15_depth/3_tail.md#15_depth/3_tail::thm::short_tail) |
| 15·4 | [Derived length](15_depth/4_depth.md) | Derived length from point stabilizers | [`lem::inputs`](15_depth/4_depth.md#15_depth/4_depth::lem::inputs) |
| 15·5 | [Stabilizers](15_depth/5_support.md) | Short permutations and derived length | [`prop::depth`](15_depth/5_support.md#15_depth/5_support::prop::depth) |
| 16·1 | [Local actions](16_closures/1_graph.md) | Graphs of local actions and small orbits | [`lem::graph_image`](16_closures/1_graph.md#16_closures/1_graph::lem::graph_image) |
| 16·2 | [Perfect subgroups](16_closures/2_perfect.md) | Perfect subgroups and short soluble elements | [`thm::centralize`](16_closures/2_perfect.md#16_closures/2_perfect::thm::centralize) |
| 17·1 | [Commuting samples](17_extraction/1_commuting.md) | Extracting commuting words at two scales | [`lem::abelian`](17_extraction/1_commuting.md#17_extraction/1_commuting::lem::abelian) |
| 18·1 | [Joint compression](18_compression/1_compression.md) | Simultaneous compression on a common subspace | [`lem::joint`](18_compression/1_compression.md#18_compression/1_compression::lem::joint) |
| 18·2 | [Spectral records](18_compression/2_marks.md) | Recording conjugates from local spectral data | [`lem::freeze`](18_compression/2_marks.md#18_compression/2_marks::lem::freeze) |
| 19·1 | [Commuting tests](19_caps/1_windows.md) | Short models and a commuting test set | [`lem::inherit`](19_caps/1_windows.md#19_caps/1_windows::lem::inherit) |
| 19·2 | [Stability](19_caps/2_stability.md) | Stability of commutation on a large subset | [`lem::relative`](19_caps/2_stability.md#19_caps/2_stability::lem::relative) |
| 19·3 | [Phase products](19_caps/3_subgaussian.md) | Concentration for products of phases | [`lem::phase_covariance`](19_caps/3_subgaussian.md#19_caps/3_subgaussian::lem::phase_covariance) |
| 19·4 | [Phase ratios](19_caps/4_ratios.md) | Phase ratios after further restrictions | [`lem::dephase`](19_caps/4_ratios.md#19_caps/4_ratios::lem::dephase) |
| 20·1 | [Translates](20_measurements/1_translates.md) | One sampling law for several unitary actions | [`lem::local_law`](20_measurements/1_translates.md#20_measurements/1_translates::lem::local_law) |
| 20·2 | [Convex design](20_measurements/2_design.md) | A convex choice of the sampling matrices | [`lem::tail`](20_measurements/2_design.md#20_measurements/2_design::lem::tail) |
| 20·3 | [Trace derivatives](20_measurements/3_derivative.md) | Derivatives of the trace powers | [`lem::midpoint`](20_measurements/3_derivative.md#20_measurements/3_derivative::lem::midpoint) |
| 20·4 | [Spectral cuts](20_measurements/4_measurements.md) | Spectral projections for a shift of the final law | [`lem::shifts`](20_measurements/4_measurements.md#20_measurements/4_measurements::lem::shifts) |
| 20·5 | [Phase samples](20_measurements/5_phase_samples.md) | Preparing the independent phase samples | [`lem::prepare`](20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare) |
| 21·1 | [Noise](21_decoding/1_noise.md) | One step of the matrix product | [`lem::propagation`](21_decoding/1_noise.md#21_decoding/1_noise::lem::propagation) |
| 21·2 | [Covariance](21_decoding/2_covariance.md) | Conditional means of prefixes | [`lem::estimates`](21_decoding/2_covariance.md#21_decoding/2_covariance::lem::estimates) |
| 21·3 | [Decoding](21_decoding/3_decoding.md) | Recovering a large set of labels from one product | [`prop::concentration`](21_decoding/3_decoding.md#21_decoding/3_decoding::prop::concentration) |
| 21·4 | [Column nets](21_decoding/4_nets.md) | Nets for columns of operators on matrix space | [`cor::vectors`](21_decoding/4_nets.md#21_decoding/4_nets::cor::vectors) |
| 21·5 | [Truncation](21_decoding/5_width.md) | Truncating the derivative and recording selected blocks | [`prop::width`](21_decoding/5_width.md#21_decoding/5_width::prop::width) |
| 21·6 | [Joint measurement](21_decoding/6_phases.md) | The joint measurement on a single commuting set | [`prop::joint`](21_decoding/6_phases.md#21_decoding/6_phases::prop::joint) |
| 22·1 | [Tensor columns](22_return/1_columns.md) | Partitioning the coordinates and marking tensor columns | [`lem::initial`](22_return/1_columns.md#22_return/1_columns::lem::initial) |
| 22·2 | [Retained blocks](22_return/2_blocks.md) | A restriction on any union of retained blocks | [`lem::averaging`](22_return/2_blocks.md#22_return/2_blocks::lem::averaging) |
| 22·3 | [Separation](22_return/3_energy.md) | Information from left multiplication | [`lem::separation`](22_return/3_energy.md#22_return/3_energy::lem::separation) |
| 22·4 | [Displacement](22_return/4_return.md) | Returning at a fixed displacement | [`lem::delete`](22_return/4_return.md#22_return/4_return::lem::delete) |
| 22·5 | [Long model](22_return/5_layers.md) | A common local model for the return argument | [`lem::truncate`](22_return/5_layers.md#22_return/5_layers::lem::truncate) |
| 22·6 | [Return](22_return/6_reset.md) | Returning to a layer by commutators | [`lem::reset`](22_return/6_reset.md#22_return/6_reset::lem::reset) |
| 23·1 | [Centralizer activity](23_soluble/1_activity.md) | Obtaining the active commuting set | [`prop::starter`](23_soluble/1_activity.md#23_soluble/1_activity::prop::starter) |
| 23·2 | [Return contradiction](23_soluble/2_return.md) | Passing through all the retained blocks | [`thm::empty`](23_soluble/2_return.md#23_soluble/2_return::thm::empty) |
| 23·3 | [Soluble exclusion](23_soluble/3_exclusion.md) | Excluding soluble samples at two scales | [`lem::ordinary`](23_soluble/3_exclusion.md#23_soluble/3_exclusion::lem::ordinary) |
| 24·1 | [Invariant flags](24_flags/1_data.md) | Ranks on invariant flags and short words | [`lem::small_orders`](24_flags/1_data.md#24_flags/1_data::lem::small_orders) |
| 24·2 | [Classical factors](24_flags/2_classical.md) | Obtaining rank bounds from one classical coordinate | [`lem::unipotent_words`](24_flags/2_classical.md#24_flags/2_classical::lem::unipotent_words) |
| 24·3 | [Orbit words](24_flags/3_differences.md) | Repeated commutators on a nilpotent orbit | [`lem::prime_coordinates`](24_flags/3_differences.md#24_flags/3_differences::lem::prime_coordinates) |
| 24·4 | [Soluble projections](24_flags/4_actions.md) | Actions arising from a soluble projection | [`lem::long_difference`](24_flags/4_actions.md#24_flags/4_actions::lem::long_difference) |
| 24·5 | [Corrections](24_flags/5_corrections.md) | Simultaneous correction in the soluble case | [`prop::soluble`](24_flags/5_corrections.md#24_flags/5_corrections::prop::soluble) |
| 24·6 | [Short conjugates](24_flags/6_short_conjugates.md) | Short conjugates in the nonsoluble case | [`prop::next_pair`](24_flags/6_short_conjugates.md#24_flags/6_short_conjugates::prop::next_pair) |
| 24·7 | [Return through flags](24_flags/7_reversal.md) | Passing from the layers to the original representations | [`thm::whole_flag`](24_flags/7_reversal.md#24_flags/7_reversal::thm::whole_flag) |
| 25·1 | [Potential](25_comparison/1_weight.md) | A potential for dimension and relative density | [`lem::comparison`](25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) |
| 25·2 | [Parent action](25_comparison/2_windows.md) | Actions and models on the parent group | [`lem::windows`](25_comparison/2_windows.md#25_comparison/2_windows::lem::windows) |
| 25·3 | [Radical quotient](25_comparison/3_records.md) | Counting short words modulo the radical | [`cor::fibers`](25_comparison/3_records.md#25_comparison/3_records::cor::fibers) |
| 25·4 | [Restrictions](25_comparison/4_restriction.md) | Nested perfect preimages | [`lem::nesting`](25_comparison/4_restriction.md#25_comparison/4_restriction::lem::nesting) |
| 25·5 | [Perfect subgroups](25_comparison/5_perfect.md) | A nested family of perfect subgroups | [`cor::commute`](25_comparison/5_perfect.md#25_comparison/5_perfect::cor::commute) |
| 25·6 | [Centralizer tests](25_comparison/6_chains.md) | Passing short centralizer tests to subgroups | [`lem::radical`](25_comparison/6_chains.md#25_comparison/6_chains::lem::radical) |
| 25·7 | [Flag estimates](25_comparison/7_flags.md) | Returning through the flags | [`lem::return`](25_comparison/7_flags.md#25_comparison/7_flags::lem::return) |
| 25·8 | [Displacement](25_comparison/8_tower.md) | A displacement on successive quotients | [`lem::volume`](25_comparison/8_tower.md#25_comparison/8_tower::lem::volume) |
| 25·9 | [Support classes](25_comparison/9_classes.md) | Short supports and centralizer chains | [`lem::quotient`](25_comparison/9_classes.md#25_comparison/9_classes::lem::quotient) |
| 26·1 | [Module actions](26_ranks/1_actions.md) | Two commuting actions on each space | [`lem::equality`](26_ranks/1_actions.md#26_ranks/1_actions::lem::equality) |
| 26·2 | [Rank potential](26_ranks/2_weights.md) | A potential on matrix algebras | [`lem::change`](26_ranks/2_weights.md#26_ranks/2_weights::lem::change) |
| 26·3 | [Layers](26_ranks/3_layers.md) | From the matrix algebra to its module | [`lem::layers`](26_ranks/3_layers.md#26_ranks/3_layers::lem::layers) |
| 26·4 | [Rank history](26_ranks/4_history.md) | Combining ranks over an ordered sequence | [`lem::total`](26_ranks/4_history.md#26_ranks/4_history::lem::total) |
| 26·5 | [Test choice](26_ranks/5_covers.md) | Increasing row and column spaces | [`lem::deterministic`](26_ranks/5_covers.md#26_ranks/5_covers::lem::deterministic) |
| 26·6 | [Sum of ranks](26_ranks/6_charge.md) | The sum of the measured ranks | [`prop::sum`](26_ranks/6_charge.md#26_ranks/6_charge::prop::sum) |
| 26·7 | [Trials](26_ranks/7_trials.md) | Local alternatives at a fixed rank level | [`lem::reduce`](26_ranks/7_trials.md#26_ranks/7_trials::lem::reduce) |
| 27·1 | [Low ranks](27_compression/1_low.md) | Low ranks on a set of labels | [`lem::low`](27_compression/1_low.md#27_compression/1_low::lem::low) |
| 27·2 | [Sampling radius](27_compression/2_radius.md) | Fixed conjugators and a variable sample | [`lem::exact`](27_compression/2_radius.md#27_compression/2_radius::lem::exact) |
| 27·3 | [Probes](27_compression/3_probes.md) | Testing the two ends with one list of words | [`lem::tested`](27_compression/3_probes.md#27_compression/3_probes::lem::tested) |
| 27·4 | [Layer choice](27_compression/4_layers.md) | A fixed choice of layers for the last test | [`lem::lift`](27_compression/4_layers.md#27_compression/4_layers::lem::lift) |
| 27·5 | [Change of level](27_compression/5_transfer.md) | Passage between consecutive rank levels | [`thm::passage`](27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) |
| 28·1 | [Initial scale](28_start/1_data.md) | Polynomial growth at the first scale | [`def::trial`](28_start/1_data.md#28_start/1_data::def::trial) |
| 28·2 | [Chains](28_start/2_chains.md) | Two bounds on centralizer chains | [`lem::chains`](28_start/2_chains.md#28_start/2_chains::lem::chains) |
| 28·3 | [Slow orbit](28_start/3_orbit.md) | A single orbit in a maximal class | [`lem::orbit`](28_start/3_orbit.md#28_start/3_orbit::lem::orbit) |
| 28·4 | [Kernels](28_start/4_kernel.md) | Short kernels give transfers | [`lem::kernel`](28_start/4_kernel.md#28_start/4_kernel::lem::kernel) |
| 28·5 | [Common tests](28_start/5_trace.md) | Simultaneous tests in an orbit of factors | [`lem::shorten`](28_start/5_trace.md#28_start/5_trace::lem::shorten) |
| 28·6 | [Three models](28_start/6_models.md) | Three models for the same orbit | [`lem::volume`](28_start/6_models.md#28_start/6_models::lem::volume) |
| 28·7 | [Small samples](28_start/7_soluble.md) | Soluble sets at a local volume scale | [`lem::tiny`](28_start/7_soluble.md#28_start/7_soluble::lem::tiny) |
| 28·8 | [Moment tests](28_start/8_tests.md) | Centralizers and moment tests on the orbit | [`lem::transfer`](28_start/8_tests.md#28_start/8_tests::lem::transfer) |
| 28·9 | [Starting volume](28_start/9_growth.md) | The starting volume | [`cor::volume`](28_start/9_growth.md#28_start/9_growth::cor::volume) |
| 29·1 | [Support classes](29_support/1_classes.md) | Large support classes | [`lem::classes`](29_support/1_classes.md#29_support/1_classes::lem::classes) |
| 29·2 | [Orbit model](29_support/2_models.md) | A model on one orbit | [`lem::tests`](29_support/2_models.md#29_support/2_models::lem::tests) |
| 29·3 | [Support comparison](29_support/3_blocks.md) | A second comparison of supports | [`lem::injective`](29_support/3_blocks.md#29_support/3_blocks::lem::injective) |
| 29·4 | [Central displacement](29_support/4_centers.md) | Displacement on a short quotient | [`prop::center`](29_support/4_centers.md#29_support/4_centers::prop::center) |
| 30·1 | [Smoothing](30_models/1_smoothing.md) | Smoothing on the whole orbit | [`lem::linearization`](30_models/1_smoothing.md#30_models/1_smoothing::lem::linearization) |
| 30·2 | [Conjugation](30_models/2_conjugates.md) | Conjugating a fixed element | [`lem::contract`](30_models/2_conjugates.md#30_models/2_conjugates::lem::contract) |
| 30·3 | [Adaptive choice](30_models/3_adaptive.md) | Choosing the conjugators after the tests | [`prop::separation`](30_models/3_adaptive.md#30_models/3_adaptive::prop::separation) |
| 30·4 | [Commuting families](30_models/4_parallel.md) | Commuting families with large simple images | [`prop::parallel`](30_models/4_parallel.md#30_models/4_parallel::prop::parallel) |
| 30·5 | [Normal subgroups](30_models/5_normal.md) | Short elements of normal subgroups | [`lem::number`](30_models/5_normal.md#30_models/5_normal::lem::number) |
| 30·6 | [Matching](30_models/6_matching.md) | Matching and a uniform conjugation estimate | [`prop::conjugation`](30_models/6_matching.md#30_models/6_matching::prop::conjugation) |
| 30·7 | [Trace gap](30_models/7_density.md) | Obtaining a fixed trace gap | [`prop::gap`](30_models/7_density.md#30_models/7_density::prop::gap) |
| 30·8 | [Prefix records](30_models/8_tables.md) | Models and prefix records for a passing table | [`prop::prefixes`](30_models/8_tables.md#30_models/8_tables::prop::prefixes) |
| 30·9 | [Soluble cosets](30_models/9_cosets.md) | Soluble cosets in a passing table | [`thm::cosets`](30_models/9_cosets.md#30_models/9_cosets::thm::cosets) |
| 31·1 | [Orbit moments](31_screen/1_obstruction.md) | Two moment estimates on a single orbit | [`lem::obstruction`](31_screen/1_obstruction.md#31_screen/1_obstruction::lem::obstruction) |
| 32·1 | [Restrictions](32_progress/1_transfer.md) | Partitions and restrictions | [`lem::retention`](32_progress/1_transfer.md#32_progress/1_transfer::lem::retention) |
| 32·2 | [High labels](32_progress/2_high.md) | High labels and centralizers | [`lem::high`](32_progress/2_high.md#32_progress/2_high::lem::high) |
| 32·3 | [Low labels](32_progress/3_low.md) | Compressing and multiplying low labels | [`lem::low`](32_progress/3_low.md#32_progress/3_low::lem::low) |
| 33·1 | [Single coordinate](33_coordinates/1_coordinate.md) | Detecting every short nonidentity coordinate | [`prop::progress`](33_coordinates/1_coordinate.md#33_coordinates/1_coordinate::prop::progress) |
| 33·2 | [Small dimension](33_coordinates/2_small.md) | The case of small natural dimension | [`prop::small`](33_coordinates/2_small.md#33_coordinates/2_small::prop::small) |
| 34·1 | [Volume tests](34_diameter/1_passage.md) | The two volume tests | [`prop::change`](34_diameter/1_passage.md#34_diameter/1_passage::prop::change) |
| 34·2 | [Forward iteration](34_diameter/2_forward.md) | Reaching the final level | [`prop::forward`](34_diameter/2_forward.md#34_diameter/2_forward::prop::forward) |
| 34·3 | [Reverse iteration](34_diameter/3_reverse.md) | Returning to the natural module | [`prop::impossible`](34_diameter/3_reverse.md#34_diameter/3_reverse::prop::impossible) |
| 34·4 | [Diameter bound](34_diameter/4_diameter.md) | The two forms of Theorem 1 and the final calculation | [`thm::main`](34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) |
| R | [References](references.md) | Statements and versions of the external results | [`ref::ThomasEberhard`](references.md#references::ref::ThomasEberhard) |

## Reading Order

The numbered files give a topological order. Consult [R](references.md) for the external theorems used along the way.

1. Read 1·1–7·4 for the word metric, local models and the reduction to large classical groups. Section 6·1 combines Proposition 1 with Eberhard’s general diameter bound.
2. Read 8·1–13·3 for the estimates on soluble sets, ranks, support and moments. In 14·1–18·2 the argument bounds derived length and constructs short commuting sets.
3. In 19·1–23·3 follow the measurement on a commuting set, then the return argument. Together they rule out large soluble samples at two different scales.
4. Read 24·1–27·5 for the return through invariant flags, the extremal comparison, the sum of ranks and the change of level.
5. Read 28·1–31·1 for initial growth and the models on the selected simple factors. Chapters 32 and 33 turn these estimates into restrictions in the original group.
6. Follow 34·1–34·4 for the volume tests, both iterations and the deduction of Theorem 1.
