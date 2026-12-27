# A quasipolynomial diameter bound for finite simple groups

Assuming the polynomial diameter bound for alternating groups, this candidate proof gives the following estimate for every nonabelian finite simple group $G$ and every generating set $S$.

$$
\Delta(G,S)\le X^{O(\log X/\log\log X)},\qquad X=\lceil\log|G|\rceil .
$$

[Main theorem](16_diameter/3_diameter.md#16_diameter/3_diameter::thm::main) · [Alternating input](6_diameter/1_record.md#6_diameter/1_record::as::alternating) · [References](references.md) · [Offline reader](dependencies.html)

Chapters 1–6 establish the [preliminary bound](6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) $X^{O(\log X)}$ in [Section 7](../Paper/main.pdf#page=56). Chapters 7–16 use this estimate to bound the word lengths needed to pass to sections and prove the sharper bound in [Section 17](../Paper/main.pdf#page=143).

The [extremal argument](14_extremum/2_budget.md) charges separately for decreasing the group order and enlarging the generating set. The [rank reduction](15_descent/5_step.md) then leads to two contradictions. At [small initial volume](15_descent/6_rescaling.md) the sum of cubes of the selected dimensions becomes too small. At [large initial volume](15_descent/7_powers.md) many short products have small support, forcing a repeated [drop in the total log order](16_diameter/2_endpoint.md).

## Notation

| Symbol | Meaning |
|---|---|
| $\Delta(G,S)$ | Undirected word diameter. Omitting $S$ takes the maximum over generating sets. |
| $X$ | Ambient bound on log order, fixed throughout each descent. |
| $P$, $B$, $h$ | Extremal group, its log order and the log size of its generating set. |
| $B_s$, $V_s$ | Word ball and displacement ball. The extremal choice gives $V_1=S$. |
| $Q$ | Word length allowed for taking sections. Chapter 6 chooses it at a record. Chapter 14 fixes a power of $X$. |
| $\Gamma$, $Y$ | Current subgroup of $P$ and its generating set. |
| $\Sigma$, $f$ | Image of the current letters on the selected factors and the log size of that image. |
| $N$, $\ell$ | Sum of the cubes of the selected dimensions and the weighted rank of an inner action. |

All logarithms are natural unless a base is shown. See the [general conventions](1_foundations/1_notation.md), [selected factors](12_coordinates/2_sections.md) and [current letters](14_extremum/4_records.md).

## Dependency Graph

Arrows run from prerequisites to results. The diagram omits arrows implied by longer paths. The [interactive graph](dependencies.html?graph=1) also shows individual statements.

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
    m4x2 --> m7x3 --> m9x10["9·10 Exclusion"] --> m15x2 --> m15x5["15·5 Rank step"] --> m15x6["15·6 Rescaling"] --> m16x3["16·3 Main theorem"]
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
| 16·3 | [Main theorem](16_diameter/3_diameter.md) | Combine the two volume ranges and recover the diameter | `thm::main` |
| R | [References](references.md) | Locate the external inputs and their versions | `ref::EMST` |

## Reading Order

1. Consult R for the external statements. Read 1·1–1·3 for notation and the initial reductions.
2. Read Chapters 2–5 in file order, then 6·1–6·5 for the preliminary estimate.
3. Chapters 7–9 give the local models and counting estimates. Chapters 10–12 give the rank and support estimates and their behavior under restriction. Chapter 13 develops the moment test.
4. Read 14·1–14·4 for the new extremal problem. Follow 15·1–15·5 for one reduction. Read 15·6 for the first case and 15·7 followed by 16·1–16·2 for the second. Both enter 16·3.

For a first pass through the improvement, start at 16·3 and follow its links to the two cases. Chapter $j$ corresponds to Section $j+1$ of the [manuscript](../Paper/main.pdf). The reader links the [statement](../Paper/main.pdf#page=2) and [proof](../Paper/main.pdf#page=147) separately.
