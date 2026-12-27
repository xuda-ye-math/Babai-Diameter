# A quasipolynomial diameter bound for finite simple groups

Assuming the polynomial diameter bound for alternating groups, this candidate proof gives the following uniform estimate for every nonabelian finite simple group $G$ and every generating set $S$.

$$
       \Delta(G,S)\le X^{(\log X)^{1/2+o(1)}},
               \qquad X=\lceil\log|G|\rceil .
$$

Equivalently, for every fixed $\varepsilon>0$ the log diameter is at most $C_\varepsilon(\log X)^{3/2+\varepsilon}$, with $C_\varepsilon$ independent of $G$ and $S$.

[Main theorem](34_diameter/4_diameter.md#34_diameter/4_diameter::thm::main) · [Alternating input](6_diameter/1_record.md#6_diameter/1_record::as::alternating) · [References](references.md) · [Offline reader](dependencies.html)

The [37-chapter manuscript](../Paper/main.pdf) covers all 34 proof chapters in this directory. The [section map](../Paper/PROOF-MAP.md) matches the two numbering systems. The page links in the reader point to the current manuscript, including the [statement of Theorem 1](../Paper/main.pdf#page=17) and its [proof in Section 37.4](../Paper/main.pdf#page=434).

Chapters 1–16 here give the [preliminary estimate](6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) $X^{O(\log X)}$ and the [intermediate estimate](16_diameter/3_diameter.md#16_diameter/3_diameter::thm::main) $X^{O(\log X/\log\log X)}$. Chapters 17–34 use the preliminary estimate and the [polynomial bound for sections](14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections) derived from it.

The [new extremal problem](25_comparison/1_weight.md) assigns separate costs to changing order, natural dimension and the size of the generating set. A [rank estimate](26_ranks/6_charge.md) bounds how many times the argument can pass to centralizers before a [change of rank level](27_compression/5_transfer.md) becomes possible. The [growth tests](33_tests/1_growth.md) apply to the full action even when a single simple factor supplies the obstruction. The [forward iteration](34_diameter/2_forward.md) controls word lengths and the [reverse iteration](34_diameter/3_reverse.md) produces a nonidentity element of impossibly small support.

## Notation

| Symbol | Meaning |
|---|---|
| $\Delta(G,S)$ | Undirected word diameter. Omitting $S$ takes the maximum over generating sets. |
| $X$ | Rounded log order in the main theorem. Inside the proofs it is an ambient bound on log order. |
| $Z_b$ | The bound on log order before enlargement in [25·1](25_comparison/1_weight.md). |
| $P$, $B$, $n$ | Extremal group, its log order and its natural dimension. |
| $h$, $k$ | Log size of the original generating set and its logarithm. |
| $B_s$, $V_s$ | Word ball and displacement ball in the parent. |
| $\Gamma$, $Y$ | Current subgroup of $P$ and its generating set. |
| $\Sigma$, $f$ | Image of the current generators on the selected factors and the log size of that image. |
| $\rho_j$, $\ell_i$ | Rank bound at level $j$ and the weighted rank measured at a trial. |

All logarithms are natural unless a base is shown. See the [general conventions](1_foundations/1_notation.md), [selected factors](12_coordinates/2_sections.md), [current action](25_comparison/2_windows.md) and [rank input](26_ranks/1_actions.md).

## Dependency Graph

Arrows run from prerequisites to results. The diagrams omit arrows implied by longer paths and repeat earlier prerequisites at chapter boundaries. The [interactive graph](dependencies.html?graph=1) also shows individual statements.

### Preliminary and intermediate estimates

```mermaid
flowchart BT
    m1x1["1·1 Notation"] --> m1x2["1·2 Displacement"] --> m2x1["2·1 Window"] --> m2x2["2·2 Selection"] --> m2x3["2·3 Walk"] --> m2x4["2·4 Smoothing"] --> m2x5["2·5 Transfer"]
    m1x1 --> m1x3["1·3 Classical groups"] --> m3x1["3·1 Subspaces"] --> m3x2["3·2 Counting"] --> m6x4["6·4 Centralizers"] --> m6x5["6·5 Preliminary bound"] --> m7x4["7·4 Word balls"]
    mR["R References"] --> m1x3 --> m4x6["4·6 Simple factors"] --> m4x8["4·8 Products"] --> m6x4
    mR --> m2x1
    m2x5 --> m2x6["2·6 Concentration"] --> m2x7["2·7 Compression"] --> m6x2["6·2 Extremum"] --> m6x4
    m3x1 --> m3x3["3·3 Movement"] --> m6x4
    m1x1 --> m4x1["4·1 Kernels"] --> m4x2["4·2 Blocks"] --> m4x3["4·3 Columns"] --> m4x4["4·4 Soluble groups"] --> m4x8
    mR --> m4x1
    m4x3 --> m4x5["4·5 Lifts"] --> m4x6 --> m8x4["8·4 Visible factors"] --> m14x4["14·4 Fibers"] --> m15x1["15·1 Subgroups"] --> m15x2["15·2 Soluble fibers"]
    m4x5 --> m4x7["4·7 Dimensions"] --> m4x8
    m1x1 --> m5x2["5·2 Conjugacy"] --> m5x3["5·3 Conditioning"] --> m5x4["5·4 Averaging"] --> m5x5["5·5 Obstruction"] --> m6x5 --> m12x1["12·1 Modules"]
    m5x1["5·1 Moments"] --> m5x4
    m1x3 --> m6x1["6·1 Records"] --> m6x2
    m6x1 --> m6x3["6·3 Socle"] --> m6x4
    m1x1 --> m7x1["7·1 Averages"] --> m7x2["7·2 Trace gap"] --> m7x3["7·3 Chains"] --> m8x2["8·2 Short tests"] --> m8x3["8·3 Extraction"] --> m15x2
    m1x3 --> m7x2 --> m7x4 --> m14x2["14·2 Budget"] --> m14x3["14·3 Scales"] --> m14x4
    m4x2 --> m7x3 --> m9x10["9·10 Exclusion"] --> m15x2 --> m15x5["15·5 Rank step"] --> m15x6["15·6 Rescaling"] --> m16x3["16·3 Intermediate bound"]
    m4x4 --> m8x1["8·1 Derived length"] --> m8x2
    m7x2 --> m8x1
    m4x7 --> m8x4
    m7x2 --> m8x4
    m1x1 --> m9x1["9·1 Diagonalization"] --> m9x2["9·2 Restriction"] --> m9x4["9·4 Deletion"] --> m9x8["9·8 Samples"] --> m9x9["9·9 Center"] --> m9x10
    m9x3["9·3 Information"] --> m9x4
    m9x2 --> m9x5["9·5 Decoding"] --> m9x6["9·6 Phases"] --> m9x7["9·7 Sparsity"] --> m9x8
    m9x3 --> m9x5
    m10x1["10·1 Slopes"] --> m10x2["10·2 Middle quotient"] --> m10x3["10·3 Sampling"] --> m10x4["10·4 Iteration"] --> m10x5["10·5 Low rank"] --> m12x3["12·3 Adjoint rank"] --> m14x4
    m3x1 --> m11x1["11·1 Conjugates"] --> m11x2["11·2 Minimum support"] --> m11x4["11·4 Order drop"] --> m16x1["16·1 Active coordinate"] --> m16x2["16·2 Endpoint"] --> m16x3
    m7x3 --> m11x2 --> m15x3["15·3 Batches"] --> m15x4["15·4 Thresholds"] --> m15x5 --> m15x7["15·7 Large volume"] --> m16x2
    m11x1 --> m11x3["11·3 Probes"] --> m11x4
    m12x1 --> m12x2["12·2 Sections"] --> m12x3
    m5x2 --> m13x1["13·1 Conditional moments"] --> m13x2["13·2 Mixture"] --> m13x3["13·3 Detection"] --> m15x4
    m5x1 --> m13x2
    m12x1 --> m14x1["14·1 Dimension"] --> m14x2
    m12x2 --> m14x2
    m8x3 --> m15x3
    m9x1 --> m15x3
    m15x1 --> m15x3
    m15x2 --> m16x1
```

### Short words and normal closures

```mermaid
flowchart BT
    m1x1["1·1 Notation"] --> m19x1["19·1 Stabilizers"] --> m19x2["19·2 Lie rings"] --> m19x3["19·3 Adjoint powers"] --> m19x4["19·4 Bracket trees"] --> m19x5["19·5 Bracket words"] --> m19x6["19·6 Class bound"] --> m19x7["19·7 Other primes"] --> m19x9["19·9 Axis depth"] --> m21x6["21·6 Rectangles"] --> m21x10["21·10 Soluble closure"]
    m1x1 --> m20x1["20·1 Truncation"] --> m20x2["20·2 Stable subsets"] --> m20x3["20·3 Entropy"] --> m20x4["20·4 Permutations"] --> m20x5["20·5 Point corrections"] --> m21x6
    m4x4["4·4 Soluble groups"] --> m17x1["17·1 Soluble orbits"] --> m17x7["17·7 Derived quotients"] --> m17x8["17·8 Short representatives"] --> m19x9
    m7x2["7·2 Trace gap"] --> m18x1["18·1 Axes"] --> m18x2["18·2 Phase increments"] --> m18x3["18·3 Characters"] --> m18x4["18·4 Maximal characters"] --> m18x5["18·5 Symmetric forms"] --> m18x6["18·6 Height"] --> m18x7["18·7 Common quotient"] --> m18x8["18·8 Cyclic inversion"] --> m18x9["18·9 Normal powers"] --> m21x6
    m7x3["7·3 Chains"] --> m20x2 --> m21x7["21·7 Perfect groups"] --> m21x10
    m7x3 --> m21x1["21·1 Centralizer chains"] --> m21x2["21·2 Normal words"] --> m21x5["21·5 Column actions"] --> m21x6
    m8x1["8·1 Derived length"] --> m20x2 --> m21x9["21·9 Commutator trees"] --> m21x10
    m8x1 --> m21x3["21·3 Graph subgroups"] --> m21x4["21·4 Abelian witnesses"] --> m21x5
    m8x4["8·4 Visible factors"] --> m21x7
    m14x1["14·1 Dimension"] --> m21x7
    m17x1 --> m18x2
    m17x1 --> m19x10["19·10 Orbit witnesses"] --> m21x6
    m17x2["17·2 Fourier sums"] --> m17x4["17·4 Integral projections"] --> m17x6["17·6 One variable"] --> m17x7 --> m18x7
    m17x2 --> m18x3
    m17x3["17·3 Frequencies"] --> m17x4 --> m18x4
    m17x4 --> m19x5
    m17x5["17·5 Prime power averages"] --> m17x6
    m17x5 --> m18x2
    m19x1 --> m19x10
    m19x1 --> m21x8["21·8 Conjugate products"] --> m21x9
    m19x6 --> m19x8["19·8 Nilpotent subgroup"] --> m19x9
    m20x1 --> m21x1 --> m21x4
```

### Centralizers, volume and flags

```mermaid
flowchart BT
    m1x1["1·1 Notation"] --> m22x8["22·8 Phase concentration"] --> m22x9["22·9 Phase ratios"] --> m22x14["22·14 Independent samples"] --> m22x15["22·15 Noise"] --> m22x16["22·16 Covariance"] --> m22x17["22·17 Decoding"] --> m22x20["22·20 Common basis"] --> m23x1["23·1 Tensor columns"] --> m23x2["23·2 Retained blocks"] --> m23x3["23·3 Left multiplication"] --> m23x4["23·4 Deletion"] --> m23x5["23·5 Volume increase"] --> m23x6["23·6 Scalar precision"] --> m23x7["23·7 Successive centers"] --> m23x8["23·8 Volume bound"]
    m4x1["4·1 Kernels"] --> m24x1["24·1 Short words"] --> m24x2["24·2 Classical actions"] --> m24x4["24·4 Soluble projections"] --> m24x5["24·5 Corrections"] --> m24x6["24·6 Short conjugates"] --> m24x7["24·7 Whole flags"]
    m7x2["7·2 Trace gap"] --> m22x1["22·1 Volume windows"] --> m22x2["22·2 Local subgroups"] --> m22x3["22·3 Pairs of blocks"] --> m22x4["22·4 Automorphisms"] --> m22x6["22·6 Refinement"] --> m22x7["22·7 Commuting tests"] --> m22x20
    m7x2 --> m24x1 --> m24x3["24·3 Repeated differences"] --> m24x4
    m7x4["7·4 Word balls"] --> m22x2 --> m22x14 --> m22x19["22·19 Width"] --> m22x20
    m8x2["8·2 Short tests"] --> m22x2
    m8x4["8·4 Visible factors"] --> m23x6
    m9x3["9·3 Information"] --> m22x8
    m9x3 --> m22x10["22·10 Common law"] --> m22x11["22·11 Convex choice"] --> m22x12["22·12 Trace powers"] --> m22x14
    m9x5["9·5 Decoding"] --> m22x11 --> m22x13["22·13 Shifted projections"] --> m22x17
    m14x1["14·1 Dimension"] --> m23x5
    m17x1["17·1 Soluble orbits"] --> m22x4
    m20x1["20·1 Truncation"] --> m22x5["22·5 Compression"] --> m22x6
    m20x1 --> m22x11 --> m22x18["22·18 Operator nets"] --> m22x19
    m20x2["20·2 Stable subsets"] --> m22x3
    m21x1["21·1 Centralizer chains"] --> m24x6
    m21x3["21·3 Graph subgroups"] --> m23x6
    m21x10["21·10 Soluble closure"] --> m23x8
    m22x1 --> m22x5
    m22x1 --> m22x10
```

### The new extremum and rank levels

```mermaid
flowchart BT
    m7x4["7·4 Word balls"] --> m25x1["25·1 Three costs"] --> m25x2["25·2 Model radii"] --> m25x3["25·3 Socle records"] --> m25x4["25·4 Restriction"] --> m25x5["25·5 Perfect subgroups"] --> m25x6["25·6 Common tests"] --> m27x4["27·4 Last layers"] --> m27x5["27·5 Rank passage"]
    m8x1["8·1 Derived length"] --> m28x0["28·0 Two radii"] --> m28x1["28·1 Initial volume"] --> m28x2["28·2 Prefixes"] --> m28x4["28·4 Sample restriction"] --> m28x5["28·5 Small volume"]
    m8x4["8·4 Visible factors"] --> m25x3 --> m28x1 --> m28x3["28·3 Inner actions"] --> m28x4
    m10x5["10·5 Low rank"] --> m27x1["27·1 Low labels"] --> m27x2["27·2 Separate lengths"] --> m27x3["27·3 Probe images"] --> m27x4
    m11x2["11·2 Minimum support"] --> m25x2 --> m28x0
    m11x3["11·3 Probes"] --> m26x7["26·7 Trials"] --> m27x1 --> m28x5
    m11x4["11·4 Order drop"] --> m27x3
    m12x2["12·2 Sections"] --> m25x1
    m13x3["13·3 Detection"] --> m28x1
    m14x1["14·1 Dimension"] --> m25x1
    m21x1["21·1 Centralizer chains"] --> m25x6
    m21x7["21·7 Perfect groups"] --> m25x5 --> m25x7["25·7 Return estimate"] --> m27x5
    m24x7["24·7 Whole flags"] --> m25x7
    m25x4 --> m28x3
    m25x5 --> m26x1["26·1 Two actions"] --> m26x2["26·2 Matrix weights"] --> m26x3["26·3 Module layers"] --> m27x4
    m26x1 --> m26x4["26·4 Ordered ranks"] --> m26x6["26·6 Total rank"] --> m26x7
    m26x2 --> m26x5["26·5 Subspace covers"] --> m26x6
```

### Soluble subsets and reduced models

```mermaid
flowchart BT
    m7x2["7·2 Trace gap"] --> m31x2["31·2 Local trace gap"] --> m31x3["31·3 Reduced models"]
    m8x1["8·1 Derived length"] --> m29x1["29·1 Selection data"] --> m29x2["29·2 Spectral cuts"] --> m29x4["29·4 Measurements"] --> m29x5["29·5 Visible blocks"] --> m29x10["29·10 Selection"] --> m30x1["30·1 Local scales"] --> m30x2["30·2 Retained columns"] --> m30x3["30·3 Covering"] --> m30x4["30·4 Entropy growth"] --> m30x6["30·6 Short tests"] --> m30x7["30·7 Induction"] --> m30x8["30·8 Two windows"]
    m8x1 --> m31x1["31·1 Original model"] --> m31x3
    m8x4["8·4 Visible factors"] --> m30x5["30·5 Local orbits"] --> m30x7
    m9x1["9·1 Diagonalization"] --> m29x6["29·6 Local length"] --> m29x7["29·7 Central columns"] --> m29x10
    m14x1["14·1 Dimension"] --> m30x1 --> m30x5
    m21x3["21·3 Graph subgroups"] --> m30x5
    m22x3["22·3 Pairs of blocks"] --> m29x6 --> m29x8["29·8 Visible spaces"] --> m29x9["29·9 One probe"] --> m29x10
    m22x4["22·4 Automorphisms"] --> m29x7
    m22x6["22·6 Refinement"] --> m29x8
    m22x7["22·7 Commuting tests"] --> m29x9
    m22x10["22·10 Common law"] --> m29x3["29·3 Resolvent"] --> m29x4
    m25x2["25·2 Model radii"] --> m31x1
    m29x1 --> m29x3
    m29x1 --> m29x6
    m29x2 --> m29x8
```

### A single coordinate and the final iteration

```mermaid
flowchart BT
    m8x3["8·3 Extraction"] --> m33x4["33·4 Two moments"] --> m34x2["34·2 Forward iteration"] --> m34x3["34·3 Reverse iteration"] --> m34x4["34·4 Main theorem"]
    m13x3["13·3 Detection"] --> m32x5["32·5 One coordinate"] --> m32x6["32·6 Radical images"] --> m33x1["33·1 Growth tests"] --> m33x2["33·2 Two models"] --> m33x3["33·3 Centralizer bounds"] --> m33x4
    m23x8["23·8 Volume bound"] --> m33x3
    m25x3["25·3 Socle records"] --> m32x1["32·1 Two ranges"] --> m32x2["32·2 Soluble cosets"] --> m32x3["32·3 Parent support"] --> m32x6
    m25x4["25·4 Restriction"] --> m32x2 --> m32x4["32·4 Restart"] --> m32x5
    m25x6["25·6 Common tests"] --> m32x6
    m26x7["26·7 Trials"] --> m32x4
    m27x1["27·1 Low labels"] --> m32x5
    m27x5["27·5 Rank passage"] --> m34x1["34·1 Change of group"] --> m34x2
    m28x4["28·4 Sample restriction"] --> m34x1
    m28x5["28·5 Small volume"] --> m33x4
    m30x8["30·8 Two windows"] --> m32x2 --> m34x1
    m31x1["31·1 Original model"] --> m32x1
    m31x3["31·3 Reduced models"] --> m33x2
```

## File Overview

| ID | File | Role | Key tag |
|---|---|---|---|
| 1·1 | [Notation](1_foundations/1_notation.md) | Fix word length, balls, norms and states | `def::coefficient` |
| 1·2 | [Displacement](1_foundations/2_displacement.md) | Compare displacement with diameter and control growth | `lem::growth` |
| 1·3 | [Classical groups](1_foundations/3_classical.md) | Relate support to class size and degree to order | `lem::centralizer` |
| 2·1 | [Window](2_models/1_window.md) | Produce a chain of short commutator witnesses | `lem::witnesses` |
| 2·2 | [Selection](2_models/2_selection.md) | Choose adjacent commutators with comparable energies | `lem::selection` |
| 2·3 | [Walk](2_models/3_walk.md) | Control drift and tails of a symmetric walk | `lem::drift` |
| 2·4 | [Smoothing](2_models/4_smoothing.md) | Extract a projection by a spectral cut | `lem::projection_bounds` |
| 2·5 | [Transfer](2_models/5_transfer.md) | Pass from single steps to reweighted paths | `lem::spectral_mass` |
| 2·6 | [Concentration](2_models/6_radial.md) | Pack separated displacements at several scales | `lem::volume` |
| 2·7 | [Compression](2_models/7_compression.md) | Construct a separated unitary model | `thm::local_model` |
| 3·1 | [Subspaces](3_support/1_subspaces.md) | Bound intersections after short conjugations | `lem::walk` |
| 3·2 | [Counting](3_support/2_counting.md) | Turn small support into a large centralizer | `cor::low_support` |
| 3·3 | [Movement](3_support/3_movement.md) | Force movement and a uniform coefficient gap | `thm::movement` |
| 4·1 | [Kernels](4_sections/1_setup.md) | Find a normal subgroup of class at most two | `lem::central_layers` |
| 4·2 | [Blocks](4_sections/2_blocks.md) | Read commutator phases on spectral blocks | `lem::phase_rules` |
| 4·3 | [Columns](4_sections/3_columns.md) | Construct a finite action on phase columns | `lem::column_action` |
| 4·4 | [Soluble groups](4_sections/4_soluble.md) | Count short elements in soluble subgroups | `thm::soluble_count` |
| 4·5 | [Lifts](4_sections/5_lifting.md) | Separate two finite actions and a central cover | `lem::three_actions` |
| 4·6 | [Simple factors](4_sections/6_simple.md) | Bound representation degrees of short quotients | `thm::simple_section` |
| 4·7 | [Dimensions](4_sections/7_dimensions.md) | Assign the dimension cost of each factor | `def::weights` |
| 4·8 | [Products](4_sections/8_products.md) | Bound the order and number of factors with short lifts | `thm::product_count` |
| 5·1 | [Moments](5_caps/1_moments.md) | Detect a spherical cap from two even moments | `lem::two_moments` |
| 5·2 | [Conjugacy](5_caps/2_conjugacy.md) | Select differences before the conjugating subset | `lem::three_sets` |
| 5·3 | [Conditioning](5_caps/3_posteriors.md) | Bound moments of translated samples | `lem::translated_moment` |
| 5·4 | [Averaging](5_caps/4_averaging.md) | Find one average controlling every short translate | `lem::common_average` |
| 5·5 | [Obstruction](5_caps/5_obstruction.md) | Use a commutator to retain two components | `thm::local_obstruction` |
| 6·1 | [Records](6_diameter/1_record.md) | Reduce to large classical groups | `lem::small` |
| 6·2 | [Extremum](6_diameter/2_extremum.md) | Choose the group, generators and two radii | `lem::models` |
| 6·3 | [Socle](6_diameter/3_socle.md) | Isolate one simple coordinate with short words | `lem::isolate` |
| 6·4 | [Centralizers](6_diameter/4_centralizers.md) | Count twice using successively stronger bounds | `lem::second` |
| 6·5 | [Preliminary bound](6_diameter/5_diameter.md) | Apply the obstruction twice and use a second moment | `thm::diameter` |
| 7·1 | [Averages](7_local/1_averages.md) | Find a spectral subspace for averages of conjugates | `lem::spectral_block` |
| 7·2 | [Trace gap](7_local/2_trace.md) | Obtain a uniform trace gap on a subspace | `thm::trace_gap` |
| 7·3 | [Chains](7_local/3_chains.md) | Bound chains of centralizers using a local model | `lem::short_chain` |
| 7·4 | [Word balls](7_local/4_balls.md) | Control model dimension by a ball volume | `thm::word_model` |
| 8·1 | [Derived length](8_soluble/1_extraction.md) | Reduce the derived length of a soluble sample | `lem::derived_sample` |
| 8·2 | [Short tests](8_soluble/2_short.md) | Test centralization in a group of class at most two | `lem::short_tests` |
| 8·3 | [Extraction](8_soluble/3_commuting.md) | Find many commuting short words in a soluble sample | `thm::commuting_sample` |
| 8·4 | [Visible factors](8_soluble/4_visible.md) | Bound the total order of factors with short lifts | `lem::visible_size` |
| 9·1 | [Diagonalization](9_commuting/1_diagonal.md) | Approximate commuting matrices in a common basis | `cor::packing` |
| 9·2 | [Restriction](9_commuting/2_stability.md) | Preserve short centralizers under restriction | `lem::restriction` |
| 9·3 | [Information](9_commuting/3_information.md) | Estimate information retained by noisy observations | `lem::survival` |
| 9·4 | [Deletion](9_commuting/4_deletion.md) | Choose one threshold for removing columns | `lem::overlap` |
| 9·5 | [Decoding](9_commuting/5_decoding.md) | Control noisy scores by fourth moments | `lem::concentration` |
| 9·6 | [Phases](9_commuting/6_phases.md) | Record coordinates after grouping phases | `lem::records` |
| 9·7 | [Sparsity](9_commuting/7_sparsity.md) | Test concentration of columns in two bases | `lem::two_bases` |
| 9·8 | [Samples](9_commuting/8_samples.md) | Control the remaining columns of a stable sample | `lem::last_columns` |
| 9·9 | [Center](9_commuting/9_reset.md) | Maintain a short central element through the restrictions | `prop::contradiction` |
| 9·10 | [Exclusion](9_commuting/10_exclusion.md) | Bound short commuting sets in one coordinate | `cor::coordinate` |
| 10·1 | [Slopes](10_rank/1_slopes.md) | Control intersections of random subspaces | `lem::uniform_intersections` |
| 10·2 | [Middle quotient](10_rank/2_middle.md) | Construct a model between nearly invariant subspaces | `lem::middle_model` |
| 10·3 | [Sampling](10_rank/3_sampling.md) | Choose products of conjugates with controlled movement | `lem::sample_step` |
| 10·4 | [Iteration](10_rank/4_iteration.md) | Keep the rank and length estimates on the original space | `lem::terminal_flag` |
| 10·5 | [Low rank](10_rank/5_compression.md) | Compress products of conjugates into a smaller rank range | `lem::rank_compression` |
| 11·1 | [Conjugates](11_support/1_counting.md) | Count joint conjugacy records at small support | `cor::conjugate_records` |
| 11·2 | [Minimum support](11_support/2_minimum.md) | Force large support on a long word ball | `cor::long_support` |
| 11·3 | [Probes](11_support/3_probes.md) | Use a short list of matrices to construct a flag | `cor::projective_probes` |
| 11·4 | [Order drop](11_support/4_descent.md) | Bound a group using a section that fixes the ends of a flag | `thm::order_drop` |
| 12·1 | [Modules](12_coordinates/1_modules.md) | Identify small projective representations | `lem::projective_degree` |
| 12·2 | [Sections](12_coordinates/2_sections.md) | Track selected simple factors under restriction | `lem::factor_through` |
| 12·3 | [Adjoint rank](12_coordinates/3_adjoint.md) | Compare a sum of ranks across changes of group | `lem::drop` |
| 13·1 | [Conditional moments](13_moments/1_tests.md) | Omit exceptional differences in the moment estimates | `lem::translated` |
| 13·2 | [Mixture](13_moments/2_mixture.md) | Compare a minimizing state with a perturbed state | `lem::mixture` |
| 13·3 | [Detection](13_moments/3_detection.md) | Find a large centralizer outside the exceptional set | `thm::detection` |
| 14·1 | [Dimension](14_extremum/1_dimension.md) | Give a preliminary estimate in the natural dimension | `lem::dimension` |
| 14·2 | [Budget](14_extremum/2_budget.md) | Separate the costs of changing order and volume | `lem::compare` |
| 14·3 | [Scales](14_extremum/3_models.md) | Choose model radii for both volume ranges | `lem::models` |
| 14·4 | [Fibers](14_extremum/4_records.md) | Bound the number of labels over the slow coordinates | `cor::fibers` |
| 15·1 | [Subgroups](15_descent/1_data.md) | Retain letters after restricting a group | `lem::restrict` |
| 15·2 | [Soluble fibers](15_descent/2_fibers.md) | Charge relative losses along successive projections | `lem::prefix` |
| 15·3 | [Batches](15_descent/3_balls.md) | Turn a rank bound on a ball into a dimension bound | `lem::release` |
| 15·4 | [Thresholds](15_descent/4_tests.md) | Apply the moment test at two thresholds | `lem::second_threshold` |
| 15·5 | [Rank step](15_descent/5_step.md) | Reduce the rank bound or increase the volume | `lem::operation` |
| 15·6 | [Rescaling](15_descent/6_rescaling.md) | Sum the losses for small initial volume | `prop::small_range` |
| 15·7 | [Large volume](15_descent/7_powers.md) | Reach the terminal pair with many short products | `prop::entry` |
| 16·1 | [Active coordinate](16_diameter/1_reduction.md) | Obtain a fixed loss of log order in one projection | `prop::drop` |
| 16·2 | [Endpoint](16_diameter/2_endpoint.md) | Iterate the loss using nested sets of initial letters | `prop::impossible` |
| 16·3 | [Intermediate bound](16_diameter/3_diameter.md) | Combine the two volume ranges and recover the diameter | `thm::main` |
| 17·1 | [Soluble orbits](17_shifts/1_soluble.md) | Bound linear group orders and exponents on orbits | `lem::orbit_exponent` |
| 17·2 | [Fourier sums](17_shifts/2_fourier.md) | Describe short sums of rational shifts | `lem::shift_space` |
| 17·3 | [Frequencies](17_shifts/3_frequencies.md) | Find witnesses for several shifts at once | `lem::joint_witness` |
| 17·4 | [Integral projections](17_shifts/4_cyclotomic.md) | Bound factorial differences by cyclotomic projections | `lem::factorial_difference` |
| 17·5 | [Prime power averages](17_shifts/5_sampling.md) | Choose simultaneous averages for a prime power group | `lem::simultaneous_average` |
| 17·6 | [One variable](17_shifts/6_projection.md) | Derive invariance in one argument of a multilinear map | `lem::one_variable` |
| 17·7 | [Derived quotients](17_shifts/7_detection.md) | Detect a nonzero quotient by multilinear maps | `lem::detect_quotient` |
| 17·8 | [Short representatives](17_shifts/8_tail.md) | Represent a nilpotent derived subgroup by short words | `thm::short_tail` |
| 18·1 | [Axes](18_phases/1_data.md) | Describe characters and corrections on an abelian axis | `def::axis_words` |
| 18·2 | [Phase increments](18_phases/2_sampling.md) | Average over prime power subgroups of phases | `lem::phase_increments` |
| 18·3 | [Characters](18_phases/3_characters.md) | Compute the kernel on a translated abelian set | `lem::axis_kernel` |
| 18·4 | [Maximal characters](18_phases/4_peak.md) | Locate a largest joint character for one axis | `lem::maximal_character` |
| 18·5 | [Symmetric forms](18_phases/5_forms.md) | Obtain a form on each orbit of points | `lem::orbit_forms` |
| 18·6 | [Height](18_phases/6_window.md) | Bound the phase height by counting in an abelian group | `lem::axis_annihilator` |
| 18·7 | [Common quotient](18_phases/7_module.md) | Combine the phase groups and the point orbits | `lem::merged_support` |
| 18·8 | [Cyclic inversion](18_phases/8_powers.md) | Control integral powers on a cyclic module | `lem::rounded_module` |
| 18·9 | [Normal powers](18_phases/9_hall.md) | Use one common power in a normal nilpotent subgroup | `thm::normal_powers` |
| 19·1 | [Stabilizers](19_nilpotent/1_filtrations.md) | Compare relative central series and point stabilizers | `lem::nilpotent_images` |
| 19·2 | [Lie rings](19_nilpotent/2_logarithms.md) | Pass from the relative series to a Lie ring | `prop::relative_class` |
| 19·3 | [Adjoint powers](19_nilpotent/3_powers.md) | Work with powers in the associated graded action | `prop::log_pair_properties` |
| 19·4 | [Bracket trees](19_nilpotent/4_trees.md) | Choose a large subtree of controlled size | `lem::relative_cut` |
| 19·5 | [Bracket words](19_nilpotent/5_words.md) | Represent bracket trees by short words | `prop::short_representatives` |
| 19·6 | [Class bound](19_nilpotent/6_corrections.md) | Count layers after correcting the letters | `prop::class_bound` |
| 19·7 | [Other primes](19_nilpotent/7_relative.md) | Treat the factors outside the exceptional primes | `prop::good_depth` |
| 19·8 | [Nilpotent subgroup](19_nilpotent/8_nilpotent_tail.md) | Count layers in a derived subgroup of short words | `prop::tail_depth` |
| 19·9 | [Axis depth](19_nilpotent/9_axes.md) | Bound derived length from the local module estimates | `thm::axis_depth` |
| 19·10 | [Orbit witnesses](19_nilpotent/10_orbits.md) | Retain few tables witnessing the derived length | `thm::orbit_witness` |
| 20·1 | [Truncation](20_rectangles/1_spectral.md) | Control the loss of information in spectral measurements | `lem::truncation` |
| 20·2 | [Stable subsets](20_rectangles/2_stability.md) | Find a subset whose centralizers survive restriction | `lem::stable_subtable` |
| 20·3 | [Entropy](20_rectangles/3_potential.md) | Track the information retained in a rectangle | `lem::trace_distance` |
| 20·4 | [Permutations](20_rectangles/4_axes.md) | Record the permutation actions of the axes | `lem::union_pairs` |
| 20·5 | [Point corrections](20_rectangles/5_corrections.md) | Correct several point values at once | `lem::joint_correction` |
| 21·1 | [Centralizer chains](21_closures/1_tower.md) | Control chains in successive quotients | `lem::quotient_chain` |
| 21·2 | [Normal words](21_closures/2_normal_words.md) | Shorten conjugations in normal closures | `thm::normal_words` |
| 21·3 | [Graph subgroups](21_closures/3_graph.md) | Keep track of local actions and their small orbits | `lem::graph_image` |
| 21·4 | [Abelian witnesses](21_closures/4_witness.md) | Find short abelian witnesses for nontrivial permutations | `lem::witness` |
| 21·5 | [Column actions](21_closures/5_columns.md) | Transfer the action on witnesses to columns | `lem::transfer` |
| 21·6 | [Rectangles](21_closures/6_axis_depth.md) | Reduce derived length after restricting a rectangle | `thm::rectangle_depth` |
| 21·7 | [Perfect groups](21_closures/7_perfect.md) | Centralize a perfect group by short soluble elements | `thm::centralize` |
| 21·8 | [Conjugate products](21_closures/8_sandwich.md) | Test conjugates by short products | `prop::abelian_word` |
| 21·9 | [Commutator trees](21_closures/9_tree.md) | Limit the number of fixed shifts in a commutator tree | `thm::tree` |
| 21·10 | [Soluble closure](21_closures/10_return.md) | Obtain a nonidentity word with soluble normal closure | `thm::soluble_closure` |
| 22·1 | [Volume windows](22_caps/1_windows.md) | State the two volume hypotheses and choose nested intervals | `lem::comparisons` |
| 22·2 | [Local subgroups](22_caps/2_local.md) | Locate short soluble subgroups and centralizer tests | `lem::central_tests` |
| 22·3 | [Pairs of blocks](22_caps/3_pairs.md) | Control the cost of tests on two blocks | `lem::two_step` |
| 22·4 | [Automorphisms](22_caps/4_automorphisms.md) | Restrict the action on commutator columns | `prop::central_case` |
| 22·5 | [Compression](22_caps/5_stability.md) | Prove stability on a compressed subspace | `lem::split` |
| 22·6 | [Refinement](22_caps/6_refinement.md) | Retest centralizers after enlarging a subspace | `lem::refine` |
| 22·7 | [Commuting tests](22_caps/7_activity.md) | Choose a commuting family with centralizer tests | `prop::active` |
| 22·8 | [Phase concentration](22_caps/8_subgaussian.md) | Estimate the covariance of phase products | `lem::phase_covariance` |
| 22·9 | [Phase ratios](22_caps/9_ratios.md) | Compare phases after restrictions | `lem::dephase` |
| 22·10 | [Common law](22_caps/10_translates.md) | Sample several unitary actions from the same law | `lem::local_law` |
| 22·11 | [Convex choice](22_caps/11_design.md) | Choose the sampling matrices by a convex optimization | `lem::tail` |
| 22·12 | [Trace powers](22_caps/12_derivative.md) | Control changes of trace powers under perturbations | `lem::midpoint` |
| 22·13 | [Shifted projections](22_caps/13_measurements.md) | Measure spectral projections after a shift | `lem::shifts` |
| 22·14 | [Independent samples](22_caps/14_phase_samples.md) | Prepare independent samples of the phases | `lem::prepare` |
| 22·15 | [Noise](22_caps/15_noise.md) | Track the effect of one additional matrix factor | `lem::propagation` |
| 22·16 | [Covariance](22_caps/16_covariance.md) | Estimate conditional means of prefix products | `lem::estimates` |
| 22·17 | [Decoding](22_caps/17_decoding.md) | Recover many labels from a product | `prop::concentration` |
| 22·18 | [Operator nets](22_caps/18_nets.md) | Cover columns of operators on matrix space | `cor::vectors` |
| 22·19 | [Width](22_caps/19_width.md) | Record blocks after truncating the derivative | `prop::width` |
| 22·20 | [Common basis](22_caps/20_phases.md) | Combine the centralizer tests in a common basis | `prop::joint` |
| 23·1 | [Tensor columns](23_return/1_columns.md) | Partition the coordinates and mark columns in each block | `lem::initial` |
| 23·2 | [Retained blocks](23_return/2_blocks.md) | Restrict the action on a union of blocks | `lem::averaging` |
| 23·3 | [Left multiplication](23_return/3_energy.md) | Measure information retained by multiplication | `lem::separation` |
| 23·4 | [Deletion](23_return/4_return.md) | Return a difference at a prescribed displacement | `lem::delete` |
| 23·5 | [Volume increase](23_return/5_layers.md) | Locate the first increase in subgroup volume | `lem::truncate` |
| 23·6 | [Scalar precision](23_return/6_reset.md) | Control the scalars on one more orbit | `lem::reset` |
| 23·7 | [Successive centers](23_return/7_successor.md) | Preserve a central element through the deletions | `lem::common` |
| 23·8 | [Volume bound](23_return/8_crossing.md) | Exclude a large volume at the initial radius | `thm::cap_exclusion` |
| 24·1 | [Short words](24_flags/1_data.md) | Set up ranks on invariant flags and quotient groups | `lem::small_orders` |
| 24·2 | [Classical actions](24_flags/2_classical.md) | Obtain rank estimates from one classical coordinate | `lem::unipotent_words` |
| 24·3 | [Repeated differences](24_flags/3_differences.md) | Control iterated commutators on nilpotent orbits | `lem::prime_coordinates` |
| 24·4 | [Soluble projections](24_flags/4_actions.md) | Analyze actions arising from a soluble projection | `lem::long_difference` |
| 24·5 | [Corrections](24_flags/5_corrections.md) | Correct the soluble actions simultaneously | `prop::soluble` |
| 24·6 | [Short conjugates](24_flags/6_short_conjugates.md) | Find the next pair for a nonsoluble projection | `prop::next_pair` |
| 24·7 | [Whole flags](24_flags/7_reversal.md) | Return from flag layers to the original modules | `thm::whole_flag` |
| 25·1 | [Three costs](25_comparison/1_weight.md) | Compare order, natural dimension and the size of the letters | `lem::comparison` |
| 25·2 | [Model radii](25_comparison/2_windows.md) | Obtain long and short models on the parent and its sections | `cor::initial` |
| 25·3 | [Socle records](25_comparison/3_records.md) | Bound the cost of recovering labels from slow factors | `lem::record` |
| 25·4 | [Restriction](25_comparison/4_restriction.md) | Match selected factors and stabilize a subgroup | `lem::subset` |
| 25·5 | [Perfect subgroups](25_comparison/5_perfect.md) | Choose nested perfect subgroups from short words | `lem::kernel` |
| 25·6 | [Common tests](25_comparison/6_chains.md) | Pass centralizer tests through a radical quotient | `cor::transfer` |
| 25·7 | [Return estimate](25_comparison/7_flags.md) | Apply the whole flag estimate in the current generators | `lem::return` |
| 26·1 | [Two actions](26_ranks/1_actions.md) | Keep two commuting actions on each weighted space | `lem::equality` |
| 26·2 | [Matrix weights](26_ranks/2_weights.md) | Optimize a potential on two-sided ideals | `lem::decrease` |
| 26·3 | [Module layers](26_ranks/3_layers.md) | Bound changes on the module by ranks on ideal quotients | `lem::layers` |
| 26·4 | [Ordered ranks](26_ranks/4_history.md) | Control the combined rank of successive differences | `lem::total` |
| 26·5 | [Subspace covers](26_ranks/5_covers.md) | Choose increasing row and column spaces | `lem::deterministic` |
| 26·6 | [Total rank](26_ranks/6_charge.md) | Sum the measured ranks over one level | `prop::sum` |
| 26·7 | [Trials](26_ranks/7_trials.md) | Define steps and test the kernel after a low step | `lem::reduce` |
| 27·1 | [Low labels](27_compression/1_low.md) | Clear denominators and compress a low-rank sample | `lem::low` |
| 27·2 | [Separate lengths](27_compression/2_radius.md) | Use short conjugators even when the input words are long | `lem::exact` |
| 27·3 | [Probe images](27_compression/3_probes.md) | Test both ends using one direct sum | `lem::tested` |
| 27·4 | [Last layers](27_compression/4_layers.md) | Recover the actions from ranks of triple commutators | `lem::lift` |
| 27·5 | [Rank passage](27_compression/5_transfer.md) | Connect consecutive rank levels in both directions | `thm::passage` |
| 28·0 | [Two radii](28_small/0_soluble.md) | Estimate soluble subgroups using two models | `lem::tiny` |
| 28·1 | [Initial volume](28_small/1_window.md) | Exclude a small natural dimension at small volume | `lem::large_dimension` |
| 28·2 | [Prefixes](28_small/2_prefix.md) | Count soluble cosets by coordinate projections | `lem::prefix` |
| 28·3 | [Inner actions](28_small/3_inner.md) | Compare the inner actions at successive restrictions | `lem::tests` |
| 28·4 | [Sample restriction](28_small/4_transition.md) | Obtain a new inner action from an arbitrary large sample | `thm::ordinary` |
| 28·5 | [Small volume](28_small/5_step.md) | Construct a step in the small range | `thm::small_step` |
| 29·1 | [Selection data](29_selection/1_data.md) | Set local volume and accuracy requirements | `lem::prepare` |
| 29·2 | [Spectral cuts](29_selection/2_spectral.md) | Measure a spectral truncation of a conjugation average | `lem::measurement` |
| 29·3 | [Resolvent](29_selection/3_resolvent.md) | Choose one law for two averages | `lem::law` |
| 29·4 | [Measurements](29_selection/4_measurements.md) | Estimate a product from partially known blocks | `lem::estimate` |
| 29·5 | [Visible blocks](29_selection/5_concentration.md) | Prove concentration on the visible blocks | `lem::concentrate` |
| 29·6 | [Local length](29_selection/6_local.md) | Reduce the derived length and find a centralizing set | `lem::restrict` |
| 29·7 | [Central columns](29_selection/7_columns.md) | Centralize a normal abelian subgroup | `prop::central_case` |
| 29·8 | [Visible spaces](29_selection/8_visible.md) | Select subspaces using centralizer tests | `lem::tests` |
| 29·9 | [One probe](29_selection/9_probe.md) | Choose one conjugating element | `lem::probe` |
| 29·10 | [Selection](29_selection/10_selection.md) | Select a commuting set and one or two tables for its centralizer tests | `thm::selection` |
| 30·1 | [Local scales](30_exclusion/1_data.md) | Choose the local radii and precision for soluble subsets | `lem::sizes` |
| 30·2 | [Retained columns](30_exclusion/2_columns.md) | Test commuting elements on spectral columns | `lem::retained` |
| 30·3 | [Covering](30_exclusion/3_width.md) | Bound the number of columns needed for block averages | `lem::average` |
| 30·4 | [Entropy growth](30_exclusion/4_entropy.md) | Detect a return using the separation of columns | `lem::return` |
| 30·5 | [Local orbits](30_exclusion/5_orbits.md) | Count orbits in a local permutation action | `lem::digits` |
| 30·6 | [Short tests](30_exclusion/6_centralizers.md) | Return differences by testing short conjugates | `lem::cosets` |
| 30·7 | [Induction](30_exclusion/7_induction.md) | Exclude large soluble subsets by induction on normal closures | `thm::exclusion` |
| 30·8 | [Two windows](30_exclusion/8_windows.md) | Specialize the exclusion to the original and reduced scales | `cor::middle_exclusion` |
| 31·1 | [Original model](31_models/1_data.md) | Reduce derived length in the original model | `lem::preliminary` |
| 31·2 | [Local trace gap](31_models/2_trace.md) | Shorten conjugators and recover a trace gap | `lem::local_trace` |
| 31·3 | [Reduced models](31_models/3_reduced.md) | Build models at the two smaller parameter scales | `thm::reduced_model` |
| 32·1 | [Two ranges](32_coordinate/1_windows.md) | Choose the test intervals for middle and large volumes | `lem::window` |
| 32·2 | [Soluble cosets](32_coordinate/2_cosets.md) | Count soluble cosets before projection | `lem::prefix` |
| 32·3 | [Parent support](32_coordinate/3_parent.md) | Bound radical images at small natural dimension | `lem::support` |
| 32·4 | [Restart](32_coordinate/4_restart.md) | Recover enough labels from a set of low differences | `lem::restart` |
| 32·5 | [One coordinate](32_coordinate/5_projection.md) | Retain one slow coordinate with small fibers | `lem::projection` |
| 32·6 | [Radical images](32_coordinate/6_images.md) | Estimate the image of a set with a common centralizer | `thm::images` |
| 33·1 | [Growth tests](33_tests/1_growth.md) | Translate growth in the full label group to long products | `lem::volume` |
| 33·2 | [Two models](33_tests/2_models.md) | Match the model domains and dimensions | `lem::models` |
| 33·3 | [Centralizer bounds](33_tests/3_caps.md) | Obtain the centralizer bound in each volume range | `cor::centralizers` |
| 33·4 | [Two moments](33_tests/4_moments.md) | Use incompatible moment bounds to force a step | `cor::trials` |
| 34·1 | [Change of group](34_diameter/1_passage.md) | Pass a flat interval to the next rank level | `lem::change` |
| 34·2 | [Forward iteration](34_diameter/2_forward.md) | Bound the costs of growth and restriction at every prefix | `prop::forward` |
| 34·3 | [Reverse iteration](34_diameter/3_reverse.md) | Produce a short nonidentity element of small support | `prop::impossible` |
| 34·4 | [Main theorem](34_diameter/4_diameter.md) | Recover the uniform diameter bound at the actual log order | `thm::main` |
| R | [References](references.md) | Locate the external inputs and their versions | `ref::EMST` |

## Reading Order

1. Consult R for external results. Read Chapters 1–6 for the preliminary bound.
2. Read Chapters 7–13 for the local models, counting, ranks and moments. Chapters 14–16 use these to prove the intermediate bound.
3. Read Chapters 17–19 for short words and derived length. Chapters 20–21 use these estimates in the argument on rectangles and normal closures.
4. Chapters 22–23 bound the volume of soluble sets and centralizers in the large range. Chapter 24 gives the return from the layers of invariant flags.
5. Read Chapters 25–27 for the new comparison, the sum of rank losses and the passage to a new level. Chapter 28 supplies the step at small initial volume.
6. Chapters 29–31 provide selection, exclusion and shorter models. Read Chapters 32–33 for the step at middle and large initial volumes.
7. Read 34·1–34·4 for the iteration and the final bound. The file numbers give a topological order within every chapter.

For a first pass through the improvement, start at [34·4](34_diameter/4_diameter.md) and work back through [34·3](34_diameter/3_reverse.md) and [34·2](34_diameter/2_forward.md). The two main inputs to the iteration are [27·5](27_compression/5_transfer.md) and [33·4](33_tests/4_moments.md). For the new bound one can skip 9·4, 9·6–9·10, 12·3, and the part of the earlier proof after the first lemma of 14·1.

The intermediate estimate is [Proposition 1.1](../Paper/main.pdf#page=17), proved in [Section 17.3](../Paper/main.pdf#page=153). It was Theorem 1 in the [148-page manuscript](../Paper/archive/148-pages/Paper/main.pdf#page=2). The [archived reader](../Paper/archive/148-pages/Pseudo-Proofs/dependencies.html) uses that version’s numbering.
