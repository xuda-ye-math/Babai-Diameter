# A Quasipolynomial Diameter Bound for Finite Simple Groups

Let $G$ be a nonabelian finite simple group, let $S$ be any generating set and put $X=\lceil\log |G|\rceil$. The proof gives an absolute constant $C>0$ such that the undirected Cayley diameter satisfies

$$
\Delta(G,S)\le\Delta(G)\le X^{C\log\log X}.
$$

[247-page manuscript](../Paper/main.pdf) · [Main theorem](22_diameter/5_uniform.md#22_diameter/5_uniform::thm::main) · [Offline reader](dependencies.html) · [Dependency graph](dependencies.html?graph=1) · [中文界面](dependencies.html?lang=zh) · [References](references.md)

Equivalently, $\log\Delta(G,S)\le C\log X\log\log X$. Replacing $\log\log X$ by $1$ would give Babai’s conjecture. The proof uses the classification of finite simple groups and the [polynomial bound for alternating groups](5_diameter/1_bounds.md#5_diameter/1_bounds::prop::alternating) of Thomas and Eberhard.

## Reading order

Start with the [five possible steps](22_diameter/1_steps.md#22_diameter/1_steps::def::steps). A state keeps a generating table in a quotient, a center, a radius and a width. A successful [growth test](12_states/1_state.md#12_states/1_state::def::slow) replaces the table by a larger ball. When the test fails, the resulting [volume estimates](12_states/1_state.md#12_states/1_state::lem::volume_bounds) apply both to word balls and to displacement balls.

The subgroup certificate and centralizer steps each carry a strict witness. The proof [bounds their total cost](22_diameter/2_totals.md#22_diameter/2_totals::prop::totals) by counting strict decreases and estimating how much of the table can be lost. A [single potential](22_diameter/3_prefix.md#22_diameter/3_prefix::lem::balance) then bounds the radius and the number of steps in every finite prefix. This gives [termination](22_diameter/4_termination.md#22_diameter/4_termination::lem::finite) and the uniform diameter bound.

To see how the order bound enters, follow the [choice of one interval](13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval), the [order of a random difference](14_orders/2_pair.md#14_orders/2_pair::prop::pair) and the [count of conjugates of a fixed element](14_orders/3_single.md#14_orders/3_single::prop::single). These estimates let the [small table](15_windows/4_step.md#15_windows/4_step::prop::low_step) and [intermediate intersection](21_separation/3_plateau.md#21_separation/3_plateau::prop::medium) arguments use one element for the table and its centralizing powers. For [small intersections](21_separation/4_smoothing.md#21_separation/4_smoothing::lem::common), sampling starts directly in the unit displacement ball.

For a complete reading, follow the file tables in order. Each row links to its module and one principal statement. The reference list records the external inputs. The diagrams show the same order with arrows from prerequisites to results. An edge is omitted if a longer path already supplies that dependency. Repeated boxes connect the diagrams.

Open `dependencies.html` locally with the `Paper/` and `Pseudo-Proofs/` directories side by side. Search by statement, formula or page, or follow the arrows from prerequisites to results. The language switch changes the interface. The proof text is in English.

The reader uses the manuscript’s [page map](../Paper/pages.json). It links [Proposition 1 and Theorem 1](../Paper/main.pdf#page=11) to their proofs on [PDF page 55](../Paper/main.pdf#page=55) and [page 234](../Paper/main.pdf#page=234), respectively. To refresh the reader from the project root, use `--paper ../Paper/main.pdf --pages Paper/pages.json`.

The [Lean 4.36.0 formalization](../Lean/BabaiDiameter/Main.lean) passed the [full build and global audit](../Lean/Build.log#L8327-L8364). Proposition 1 requires no classification hypothesis. Theorem 1 takes CFSG as its only external mathematical premise. The [verification note](../Paper/main.pdf#page=238) explains how the five steps above correspond to the cases in Lean.

## File Overview

### Foundations and the construction of a local model

| ID | Module | Role | Entry |
| --- | --- | --- | --- |
| R | [References](references.md) | Identify the external statements and their versions | [Wilson](references.md#references::ref::Wilson) |
| 1·1 | [Word metrics](1_foundations/1_notation.md) | Fix lengths, logarithmic size and the model convention | [diameter](1_foundations/1_notation.md#1_foundations/1_notation::def::diameter) |
| 1·2 | [Displacement](1_foundations/2_displacement.md) | Construct a cutoff with controlled support and motion | [cutoff](1_foundations/2_displacement.md#1_foundations/2_displacement::lem::cutoff) |
| 1·3 | [Classical groups](1_foundations/3_classical.md) | Relate order to degree and find simultaneous commutators | [simultaneous](1_foundations/3_classical.md#1_foundations/3_classical::lem::simultaneous) |
| 1·4 | [Measurements](1_foundations/4_spectral.md) | Compare measurements, spectral projections and binary tests | [binary](1_foundations/4_spectral.md#1_foundations/4_spectral::lem::binary) |
| 2·1 | [Witnesses](2_models/1_window.md) | Use escape and short commutators on one word ball | [witnesses](2_models/1_window.md#2_models/1_window::lem::witnesses) |
| 2·2 | [Selection](2_models/2_selection.md) | Compare adjacent commutators with two common laws | [selection](2_models/2_selection.md#2_models/2_selection::lem::selection) |
| 2·3 | [Walks](2_models/3_walk.md) | Control drift and tails of the symmetric walk | [tails](2_models/3_walk.md#2_models/3_walk::lem::tails) |
| 2·4 | [Smoothing](2_models/4_smoothing.md) | Average the second moment and bound a spectral projection | [projection_bounds](2_models/4_smoothing.md#2_models/4_smoothing::lem::projection_bounds) |
| 2·5 | [Transfer](2_models/5_transfer.md) | Carry projection estimates along the walk | [spectral_mass](2_models/5_transfer.md#2_models/5_transfer::lem::spectral_mass) |
| 2·6 | [Volume](2_models/6_radial.md) | Count separated displacements by radial concentration | [volume](2_models/6_radial.md#2_models/6_radial::lem::volume) |
| 2·7 | [Compression](2_models/7_compression.md) | Change generators and compress a true representation | [local_model](2_models/7_compression.md#2_models/7_compression::thm::local_model) |

<details>
<summary>Dependencies for foundations and the construction of a local model</summary>

```mermaid
flowchart BT
    mR["R References"]
    m1x1["1·1 Word metrics"]
    m1x2["1·2 Displacement"]
    m1x3["1·3 Classical groups"]
    m1x4["1·4 Measurements"]
    m2x1["2·1 Witnesses"]
    m2x2["2·2 Selection"]
    m2x3["2·3 Walks"]
    m2x4["2·4 Smoothing"]
    m2x5["2·5 Transfer"]
    m2x6["2·6 Volume"]
    m2x7["2·7 Compression"]
    m1x1 --> m1x2
    mR --> m1x3
    m1x1 --> m1x3
    m1x1 --> m1x4
    mR --> m2x1
    m1x2 --> m2x1
    m2x1 --> m2x2
    m2x2 --> m2x3
    m2x3 --> m2x4
    m2x4 --> m2x5
    m2x5 --> m2x6
    m2x6 --> m2x7
```

</details>

### Group sections, moments and diameter estimates

| ID | Module | Role | Entry |
| --- | --- | --- | --- |
| 3·1 | [Short lifts](3_sections/1_setup.md) | Reduce the soluble kernel on a full set of lifts | [central_layers](3_sections/1_setup.md#3_sections/1_setup::lem::central_layers) |
| 3·2 | [Blocks](3_sections/2_blocks.md) | Approximate diagonal actions and record phases | [block_action](3_sections/2_blocks.md#3_sections/2_blocks::lem::block_action) |
| 3·3 | [Columns](3_sections/3_columns.md) | Construct a finite action on the phase columns | [column_action](3_sections/3_columns.md#3_sections/3_columns::lem::column_action) |
| 3·4 | [Permutations](3_sections/4_soluble.md) | Bound the order of a soluble permutation group | [soluble_permutations](3_sections/4_soluble.md#3_sections/4_soluble::lem::soluble_permutations) |
| 3·5 | [Three actions](3_sections/5_lifting.md) | Lift through the two finite actions and a central cover | [three_actions](3_sections/5_lifting.md#3_sections/5_lifting::lem::three_actions) |
| 3·6 | [Simple sections](3_sections/6_simple.md) | Detect a simple quotient in a representation of small degree | [simple_section](3_sections/6_simple.md#3_sections/6_simple::thm::simple_section) |
| 4·1 | [Even moments](4_caps/1_moments.md) | Compare exponential moments in adaptive and fixed directions to find a spherical cap | [two_moments](4_caps/1_moments.md#4_caps/1_moments::lem::two_moments) |
| 4·2 | [Differences](4_caps/2_conjugacy.md) | Count conjugates of a random difference | [three_sets](4_caps/2_conjugacy.md#4_caps/2_conjugacy::lem::three_sets) |
| 5·1 | [Diameter inputs](5_diameter/1_bounds.md) | Collect bounds for simple groups, products and transitive actions | [power](5_diameter/1_bounds.md#5_diameter/1_bounds::lem::power) |
| 5·2 | [Socles](5_diameter/2_socle.md) | Obtain short generators over a semisimple socle | [base](5_diameter/2_socle.md#5_diameter/2_socle::lem::base) |

<details>
<summary>Dependencies for group sections, moments and diameter estimates</summary>

```mermaid
flowchart BT
    mR["R References"]
    m1x1["1·1 Word metrics"]
    m1x3["1·3 Classical groups"]
    m3x1["3·1 Short lifts"]
    m3x2["3·2 Blocks"]
    m3x3["3·3 Columns"]
    m3x4["3·4 Permutations"]
    m3x5["3·5 Three actions"]
    m3x6["3·6 Simple sections"]
    m4x1["4·1 Even moments"]
    m4x2["4·2 Differences"]
    m5x1["5·1 Diameter inputs"]
    m5x2["5·2 Socles"]
    mR --> m3x1
    m1x1 --> m3x1
    m3x1 --> m3x2
    m3x2 --> m3x3
    m3x3 --> m3x5
    m1x3 --> m3x6
    m3x5 --> m3x6
    m1x3 --> m5x1
    m3x1 --> m5x2
    m5x1 --> m5x2
```

</details>

### Trace gaps, visible factors and rational shifts

| ID | Module | Role | Entry |
| --- | --- | --- | --- |
| 6·1 | [Averages](6_local/1_averages.md) | Choose a projection by averaging conjugates | [spectral_block](6_local/1_averages.md#6_local/1_averages::lem::spectral_block) |
| 6·2 | [Trace gap](6_local/2_trace.md) | Compress again and retain a true representation for comparison | [trace_gap](6_local/2_trace.md#6_local/2_trace::thm::trace_gap) |
| 6·3 | [Chains](6_local/3_chains.md) | Sum binary entropy gains to bound strict centralizer chains | [binary_tests](6_local/3_chains.md#6_local/3_chains::lem::binary_tests) |
| 7·1 | [Soluble tables](7_soluble/1_tables.md) | Bound a generating table by the model dimension | [soluble_table](7_soluble/1_tables.md#7_soluble/1_tables::lem::soluble_table) |
| 7·2 | [Visible factors](7_soluble/2_visible.md) | Count factors detected by the three actions | [visible_size](7_soluble/2_visible.md#7_soluble/2_visible::lem::visible_size) |
| 8·1 | [Tests](8_moments/1_tests.md) | Estimate probabilities for retained differences | [test_probabilities](8_moments/1_tests.md#8_moments/1_tests::lem::test_probabilities) |
| 8·2 | [Mixtures](8_moments/2_mixture.md) | Reduce coefficients with controlled density | [mixture](8_moments/2_mixture.md#8_moments/2_mixture::lem::mixture) |
| 8·3 | [Detection](8_moments/3_detection.md) | Turn a coefficient gap into a dimension obstruction | [detection](8_moments/3_detection.md#8_moments/3_detection::thm::detection) |
| 9·1 | [Linear groups](9_shifts/1_soluble.md) | Bound the derived length of soluble permutation and linear groups | [linear_depth](9_shifts/1_soluble.md#9_shifts/1_soluble::lem::linear_depth) |
| 9·2 | [Shifts](9_shifts/2_fourier.md) | Construct a rational shift space from short sums | [shift_space](9_shifts/2_fourier.md#9_shifts/2_fourier::lem::shift_space) |
| 9·3 | [Frequencies](9_shifts/3_frequencies.md) | Control the frequencies of rational shifts | [joint_witness](9_shifts/3_frequencies.md#9_shifts/3_frequencies::lem::joint_witness) |
| 9·4 | [Projections](9_shifts/4_cyclotomic.md) | Isolate joint frequencies by integral projections | [joint_projection](9_shifts/4_cyclotomic.md#9_shifts/4_cyclotomic::lem::joint_projection) |

<details>
<summary>Dependencies for trace gaps, visible factors and rational shifts</summary>

```mermaid
flowchart BT
    m1x1["1·1 Word metrics"]
    m1x3["1·3 Classical groups"]
    m1x4["1·4 Measurements"]
    m3x1["3·1 Short lifts"]
    m3x3["3·3 Columns"]
    m3x4["3·4 Permutations"]
    m3x5["3·5 Three actions"]
    m4x1["4·1 Even moments"]
    m4x2["4·2 Differences"]
    m6x1["6·1 Averages"]
    m6x2["6·2 Trace gap"]
    m6x3["6·3 Chains"]
    m7x1["7·1 Soluble tables"]
    m7x2["7·2 Visible factors"]
    m8x1["8·1 Tests"]
    m8x2["8·2 Mixtures"]
    m8x3["8·3 Detection"]
    m9x1["9·1 Linear groups"]
    m9x2["9·2 Shifts"]
    m9x3["9·3 Frequencies"]
    m9x4["9·4 Projections"]
    m1x1 --> m6x1
    m6x1 --> m6x2
    m1x4 --> m6x3
    m6x2 --> m6x3
    m3x3 --> m7x1
    m3x4 --> m7x1
    m1x3 --> m7x2
    m3x5 --> m7x2
    m6x2 --> m7x2
    m1x1 --> m8x1
    m4x2 --> m8x1
    m4x1 --> m8x2
    m8x1 --> m8x2
    m8x2 --> m8x3
    m3x1 --> m9x1
    m9x3 --> m9x4
```

</details>

### The original group, centralizer quotients and states

| ID | Module | Role | Entry |
| --- | --- | --- | --- |
| 10·1 | [Scales](10_scales/1_parameters.md) | Set the parameters on a sequence with large diameter | [scales](10_scales/1_parameters.md#10_scales/1_parameters::as::scales) |
| 10·2 | [Original model](10_scales/2_mother.md) | Choose a common domain and error bound | [prepayment](10_scales/2_mother.md#10_scales/2_mother::prop::prepayment) |
| 10·3 | [Local depth](10_scales/3_soluble_depth.md) | Control soluble sections using local volume and the natural action | [local_depth](10_scales/3_soluble_depth.md#10_scales/3_soluble_depth::lem::local_depth) |
| 11·1 | [Residuals](11_residuals/1_generation.md) | Generate the residual of the small factor class | [generation](11_residuals/1_generation.md#11_residuals/1_generation::lem::generation) |
| 11·2 | [Quotients](11_residuals/2_quotients.md) | Construct local models retaining the original spectral blocks | [quotient_model](11_residuals/2_quotients.md#11_residuals/2_quotients::prop::quotient_model) |
| 11·3 | [Normal subgroups](11_residuals/3_normal.md) | Exclude short normal subgroups of the indicated kinds | [exclusion](11_residuals/3_normal.md#11_residuals/3_normal::thm::exclusion) |
| 11·4 | [Orbit tests](11_residuals/4_tests.md) | Find a short list of conjugates generating outside the class | [sparse](11_residuals/4_tests.md#11_residuals/4_tests::prop::sparse) |
| 12·1 | [States](12_states/1_state.md) | Test growth, bound volumes and transfer the state to a quotient | [volume_bounds](12_states/1_state.md#12_states/1_state::lem::volume_bounds) |
| 12·2 | [Fibers](12_states/2_fibres.md) | Reduce projection loss to soluble differences and count witnesses | [strict](12_states/2_fibres.md#12_states/2_fibres::lem::strict) |
| 12·3 | [Disjoint pairs](12_states/3_disjoint.md) | Use commuting normal closures to pass to a smaller group | [one_near](12_states/3_disjoint.md#12_states/3_disjoint::prop::one_near) |
| 12·4 | [External tests](12_states/4_sparse.md) | Restrict conjugators to a prescribed alphabet | [external](12_states/4_sparse.md#12_states/4_sparse::lem::external) |

<details>
<summary>Dependencies for the original group, centralizer quotients and states</summary>

```mermaid
flowchart BT
    m1x3["1·3 Classical groups"]
    m2x7["2·7 Compression"]
    m3x6["3·6 Simple sections"]
    m5x2["5·2 Socles"]
    m6x2["6·2 Trace gap"]
    m6x3["6·3 Chains"]
    m7x2["7·2 Visible factors"]
    m9x1["9·1 Linear groups"]
    m10x1["10·1 Scales"]
    m10x2["10·2 Original model"]
    m10x3["10·3 Local depth"]
    m11x1["11·1 Residuals"]
    m11x2["11·2 Quotients"]
    m11x3["11·3 Normal subgroups"]
    m11x4["11·4 Orbit tests"]
    m12x1["12·1 States"]
    m12x2["12·2 Fibers"]
    m12x3["12·3 Disjoint pairs"]
    m12x4["12·4 External tests"]
    m1x3 --> m10x1
    m2x7 --> m10x2
    m6x2 --> m10x2
    m10x1 --> m10x2
    m9x1 --> m10x3
    m10x1 --> m10x3
    m5x2 --> m11x1
    m10x1 --> m11x1
    m6x3 --> m11x2
    m10x2 --> m11x2
    m11x1 --> m11x2
    m3x6 --> m11x3
    m7x2 --> m11x3
    m11x2 --> m11x3
    m11x3 --> m11x4
    m11x2 --> m12x1
    m11x3 --> m12x2
    m12x1 --> m12x2
    m11x4 --> m12x3
    m12x2 --> m12x3
    m11x4 --> m12x4
```

</details>

### Entropy and orders of group elements

| ID | Module | Role | Entry |
| --- | --- | --- | --- |
| 13·1 | [Entropy](13_charges/1_channels.md) | Bound the information in two random products | [increments](13_charges/1_channels.md#13_charges/1_channels::lem::increments) |
| 13·2 | [Labels](13_charges/2_labels.md) | Sum entropy gains for an ordered list of families | [labels](13_charges/2_labels.md#13_charges/2_labels::prop::labels) |
| 13·3 | [Powers](13_charges/3_powers.md) | Control the total log size of centralizing families | [powers](13_charges/3_powers.md#13_charges/3_powers::prop::powers) |
| 13·4 | [Test words](13_charges/4_test_words.md) | Find short words witnessing a large factor | [test_words](13_charges/4_test_words.md#13_charges/4_test_words::prop::test_words) |
| 13·5 | [Commuting groups](13_charges/5_commuting.md) | Count transitions certified by commuting residuals | [commuting](13_charges/5_commuting.md#13_charges/5_commuting::prop::commuting) |
| 13·6 | [Loss parameter](13_charges/6_decreases.md) | Choose one interval for the table, the order test and the powers | [centralizer_interval](13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval) |
| 14·1 | [Gaussian tests](14_orders/1_Gaussian.md) | Use Gaussian rotation to bound posterior overlap and find a common state | [flow](14_orders/1_Gaussian.md#14_orders/1_Gaussian::lem::flow) |
| 14·2 | [Random order](14_orders/2_pair.md) | Estimate the order distribution of a difference given a projection and a state | [pair](14_orders/2_pair.md#14_orders/2_pair::prop::pair) |
| 14·3 | [Fixed element](14_orders/3_single.md) | Count conjugates to exclude low order for a prescribed element | [single](14_orders/3_single.md#14_orders/3_single::prop::single) |
| 14·4 | [Retained labels](14_orders/4_retained.md) | Select a single difference for two estimates | [retained](14_orders/4_retained.md#14_orders/4_retained::prop::retained) |

<details>
<summary>Dependencies for entropy and orders of group elements</summary>

```mermaid
flowchart BT
    m8x3["8·3 Detection"]
    m11x2["11·2 Quotients"]
    m12x2["12·2 Fibers"]
    m13x1["13·1 Entropy"]
    m13x2["13·2 Labels"]
    m13x3["13·3 Powers"]
    m13x4["13·4 Test words"]
    m13x5["13·5 Commuting groups"]
    m13x6["13·6 Loss parameter"]
    m14x1["14·1 Gaussian tests"]
    m14x2["14·2 Random order"]
    m14x3["14·3 Fixed element"]
    m14x4["14·4 Retained labels"]
    m11x2 --> m13x1
    m13x1 --> m13x2
    m8x3 --> m13x3
    m13x2 --> m13x3
    m11x2 --> m13x4
    m13x1 --> m13x5
    m13x4 --> m13x5
    m12x2 --> m13x6
    m13x3 --> m13x6
    m13x1 --> m14x1
    m14x1 --> m14x2
    m14x2 --> m14x3
    m8x3 --> m14x4
```

</details>

### Small tables, derived length and packing

| ID | Module | Role | Entry |
| --- | --- | --- | --- |
| 15·1 | [Word balls](15_windows/1_scales.md) | Choose a wide radius before the table for projection | [models](15_windows/1_scales.md#15_windows/1_scales::lem::models) |
| 15·2 | [Shorter lifts](15_windows/2_lifts.md) | Recompute the word length of socle lifts | [short_lifts](15_windows/2_lifts.md#15_windows/2_lifts::prop::short_lifts) |
| 15·3 | [Narrow ball](15_windows/3_narrow.md) | Control a projection fiber with and without a trace gap | [trace_or_step](15_windows/3_narrow.md#15_windows/3_narrow::prop::trace_or_step) |
| 15·4 | [Small tables](15_windows/4_step.md) | Use the first word ball to start the centralizer estimate | [low_step](15_windows/4_step.md#15_windows/4_step::prop::low_step) |
| 16·1 | [Local actions](16_depth/1_images.md) | Compare derived lengths through a permutation action | [graph_image](16_depth/1_images.md#16_depth/1_images::lem::graph_image) |
| 16·2 | [Witness trees](16_depth/2_trees.md) | Produce short witnesses in derived subgroups | [short_tree](16_depth/2_trees.md#16_depth/2_trees::lem::short_tree) |
| 16·3 | [Trajectories](16_depth/3_records.md) | Record one trajectory at a time | [trajectory](16_depth/3_records.md#16_depth/3_records::lem::trajectory) |
| 16·4 | [Codes](16_depth/4_codes.md) | Count root values using disjoint Hamming balls | [root_count](16_depth/4_codes.md#16_depth/4_codes::lem::root_count) |
| 16·5 | [Derived length](16_depth/5_depth.md) | Pass to a large subtable of small derived length | [table_depth](16_depth/5_depth.md#16_depth/5_depth::prop::table_depth) |
| 17·1 | [Clusters](17_packing/1_clusters.md) | Group weighted points and count permutations | [clusters](17_packing/1_clusters.md#17_packing/1_clusters::prop::clusters) |
| 17·2 | [Phases](17_packing/2_phases.md) | Pack short tables using conjugation and central phases | [packing](17_packing/2_phases.md#17_packing/2_phases::prop::packing) |
| 17·3 | [Separated tables](17_packing/3_bounds.md) | Give two loss bounds from displacement estimates | [separated_loss](17_packing/3_bounds.md#17_packing/3_bounds::prop::separated_loss) |
| 17·4 | [Small coefficients](17_packing/4_small.md) | Improve the loss bound for the smallest intersections | [small_loss](17_packing/4_small.md#17_packing/4_small::prop::small_loss) |

<details>
<summary>Dependencies for small tables, derived length and packing</summary>

```mermaid
flowchart BT
    m7x1["7·1 Soluble tables"]
    m10x3["10·3 Local depth"]
    m11x2["11·2 Quotients"]
    m12x2["12·2 Fibers"]
    m12x3["12·3 Disjoint pairs"]
    m13x1["13·1 Entropy"]
    m13x6["13·6 Loss parameter"]
    m14x1["14·1 Gaussian tests"]
    m14x3["14·3 Fixed element"]
    m15x1["15·1 Word balls"]
    m15x2["15·2 Shorter lifts"]
    m15x3["15·3 Narrow ball"]
    m15x4["15·4 Small tables"]
    m16x1["16·1 Local actions"]
    m16x2["16·2 Witness trees"]
    m16x3["16·3 Trajectories"]
    m16x4["16·4 Codes"]
    m16x5["16·5 Derived length"]
    m17x1["17·1 Clusters"]
    m17x2["17·2 Phases"]
    m17x3["17·3 Separated tables"]
    m17x4["17·4 Small coefficients"]
    m12x3 --> m15x1
    m10x3 --> m15x2
    m15x1 --> m15x2
    m7x1 --> m15x3
    m13x6 --> m15x3
    m15x2 --> m15x3
    m14x3 --> m15x4
    m15x3 --> m15x4
    m7x1 --> m16x1
    m11x2 --> m16x1
    m16x1 --> m16x2
    m13x1 --> m16x3
    m16x2 --> m16x3
    m16x3 --> m16x4
    m10x3 --> m16x5
    m16x4 --> m16x5
    m14x1 --> m17x1
    m17x1 --> m17x2
    m12x2 --> m17x3
    m16x5 --> m17x3
    m17x2 --> m17x3
    m17x3 --> m17x4
```

</details>

### Common conjugacy orbits and equivariant paths

| ID | Module | Role | Entry |
| --- | --- | --- | --- |
| 18·1 | [Refinement](18_freezing/1_actions.md) | Refine one table using block permutations | [refine](18_freezing/1_actions.md#18_freezing/1_actions::lem::refine) |
| 18·2 | [Translations](18_freezing/2_translations.md) | Model short elements by rational translations | [coordinates](18_freezing/2_translations.md#18_freezing/2_translations::lem::coordinates) |
| 18·3 | [Fixed elements](18_freezing/3_frequencies.md) | Find a fixed element from the largest joint frequency | [fixed](18_freezing/3_frequencies.md#18_freezing/3_frequencies::lem::fixed) |
| 18·4 | [Common orbit](18_freezing/4_records.md) | Control a single conjugacy orbit on a whole table | [freezing](18_freezing/4_records.md#18_freezing/4_records::lem::freezing) |
| 19·1 | [Increments](19_paths/1_increments.md) | Set up a Gaussian comparison at a positive volume increment | [likelihood](19_paths/1_increments.md#19_paths/1_increments::lem::likelihood) |
| 19·2 | [Local maps](19_paths/2_bridge.md) | Construct smooth maps by Gaussian conditioning | [rotation](19_paths/2_bridge.md#19_paths/2_bridge::lem::rotation) |
| 19·3 | [Paths](19_paths/3_rank.md) | Build equivariant segments with projections of small rank | [paths](19_paths/3_rank.md#19_paths/3_rank::prop::paths) |
| 19·4 | [Linearization](19_paths/4_linearization.md) | Bound deterministic and random errors even at tiny scales | [linearization](19_paths/4_linearization.md#19_paths/4_linearization::prop::linearization) |
| 19·5 | [Large tables](19_paths/5_setting.md) | Check the path hypotheses at a state after growth tests | [unsaturated](19_paths/5_setting.md#19_paths/5_setting::lem::unsaturated) |

<details>
<summary>Dependencies for common conjugacy orbits and equivariant paths</summary>

```mermaid
flowchart BT
    m1x2["1·2 Displacement"]
    m1x4["1·4 Measurements"]
    m3x2["3·2 Blocks"]
    m5x2["5·2 Socles"]
    m9x2["9·2 Shifts"]
    m9x3["9·3 Frequencies"]
    m9x4["9·4 Projections"]
    m10x1["10·1 Scales"]
    m11x2["11·2 Quotients"]
    m12x3["12·3 Disjoint pairs"]
    m18x1["18·1 Refinement"]
    m18x2["18·2 Translations"]
    m18x3["18·3 Fixed elements"]
    m18x4["18·4 Common orbit"]
    m19x1["19·1 Increments"]
    m19x2["19·2 Local maps"]
    m19x3["19·3 Paths"]
    m19x4["19·4 Linearization"]
    m19x5["19·5 Large tables"]
    m3x2 --> m18x1
    m5x2 --> m18x1
    m9x2 --> m18x2
    m9x3 --> m18x2
    m18x1 --> m18x2
    m9x4 --> m18x3
    m18x2 --> m18x3
    m11x2 --> m18x4
    m18x3 --> m18x4
    m1x2 --> m19x1
    m19x1 --> m19x2
    m1x4 --> m19x3
    m10x1 --> m19x3
    m19x2 --> m19x3
    m19x3 --> m19x4
    m12x3 --> m19x5
    m19x3 --> m19x5
```

</details>

### The two alternatives for a path

| ID | Module | Role | Entry |
| --- | --- | --- | --- |
| 20·1 | [Tilting](20_conjugates/1_tilt.md) | Choose a law controlling a specified column | [column](20_conjugates/1_tilt.md#20_conjugates/1_tilt::lem::column) |
| 20·2 | [Two segments](20_conjugates/2_pairs.md) | Control simultaneous displacements of conjugate differences | [contract](20_conjugates/2_pairs.md#20_conjugates/2_pairs::prop::contract) |
| 20·3 | [Lists](20_conjugates/3_lists.md) | Propagate the common tests along the path | [temporary](20_conjugates/3_lists.md#20_conjugates/3_lists::lem::temporary) |
| 20·4 | [Intersections](20_conjugates/4_internal.md) | Keep a large image or certify a strict step | [advance](20_conjugates/4_internal.md#20_conjugates/4_internal::lem::advance) |
| 20·5 | [Contraction](20_conjugates/5_contraction.md) | Handle a path with no separating segment | [contraction](20_conjugates/5_contraction.md#20_conjugates/5_contraction::prop::contraction) |
| 21·1 | [Matrix states](21_separation/1_states.md) | Obtain a matrix state with small coefficients on a fixed ball | [coefficients](21_separation/1_states.md#21_separation/1_states::lem::coefficients) |
| 21·2 | [Large intersections](21_separation/2_large.md) | Project a centralizer while keeping a fixed fraction | [large](21_separation/2_large.md#21_separation/2_large::prop::large) |
| 21·3 | [Intermediate sizes](21_separation/3_plateau.md) | Test the maximizing element and form its powers on one interval | [medium](21_separation/3_plateau.md#21_separation/3_plateau::prop::medium) |
| 21·4 | [Initial ball](21_separation/4_smoothing.md) | Use the initial displacement ball and a single matrix state | [common](21_separation/4_smoothing.md#21_separation/4_smoothing::lem::common) |
| 21·5 | [Order and size](21_separation/5_order.md) | Select a difference that supplies both a table and powers | [label](21_separation/5_order.md#21_separation/5_order::lem::label) |
| 21·6 | [Small intersections](21_separation/6_small.md) | Bound the loss using the original state | [small_step](21_separation/6_small.md#21_separation/6_small::prop::small_step) |

<details>
<summary>Dependencies for the two alternatives for a path</summary>

```mermaid
flowchart BT
    m8x3["8·3 Detection"]
    m12x4["12·4 External tests"]
    m13x6["13·6 Loss parameter"]
    m14x2["14·2 Random order"]
    m14x3["14·3 Fixed element"]
    m14x4["14·4 Retained labels"]
    m17x3["17·3 Separated tables"]
    m17x4["17·4 Small coefficients"]
    m18x4["18·4 Common orbit"]
    m19x4["19·4 Linearization"]
    m19x5["19·5 Large tables"]
    m20x1["20·1 Tilting"]
    m20x2["20·2 Two segments"]
    m20x3["20·3 Lists"]
    m20x4["20·4 Intersections"]
    m20x5["20·5 Contraction"]
    m21x1["21·1 Matrix states"]
    m21x2["21·2 Large intersections"]
    m21x3["21·3 Intermediate sizes"]
    m21x4["21·4 Initial ball"]
    m21x5["21·5 Order and size"]
    m21x6["21·6 Small intersections"]
    m19x4 --> m20x1
    m20x1 --> m20x2
    m19x5 --> m20x3
    m20x2 --> m20x3
    m12x4 --> m20x4
    m18x4 --> m20x4
    m20x3 --> m20x4
    m20x4 --> m20x5
    m8x3 --> m21x1
    m19x5 --> m21x1
    m13x6 --> m21x2
    m17x3 --> m21x2
    m21x1 --> m21x2
    m14x3 --> m21x3
    m21x2 --> m21x3
    m21x1 --> m21x4
    m14x2 --> m21x5
    m14x4 --> m21x5
    m21x4 --> m21x5
    m17x4 --> m21x6
    m21x2 --> m21x6
    m21x5 --> m21x6
```

</details>

### Iteration and the uniform theorem

| ID | Module | Role | Entry |
| --- | --- | --- | --- |
| 22·1 | [Steps](22_diameter/1_steps.md) | Construct one of five steps under the query bound | [successor](22_diameter/1_steps.md#22_diameter/1_steps::prop::successor) |
| 22·2 | [Total loss](22_diameter/2_totals.md) | Bound the number and total cost of strict steps in any finite prefix | [totals](22_diameter/2_totals.md#22_diameter/2_totals::prop::totals) |
| 22·3 | [Potential](22_diameter/3_prefix.md) | Control width, radius, prefix length and cumulative displacement | [legal](22_diameter/3_prefix.md#22_diameter/3_prefix::prop::legal) |
| 22·4 | [Termination](22_diameter/4_termination.md) | Use a finite upper bound on prefix length to rule out large diameters | [classical](22_diameter/4_termination.md#22_diameter/4_termination::thm::classical) |
| 22·5 | [Uniform bound](22_diameter/5_uniform.md) | Combine the families of finite simple groups | [main](22_diameter/5_uniform.md#22_diameter/5_uniform::thm::main) |

<details>
<summary>Dependencies for iteration and the uniform theorem</summary>

```mermaid
flowchart BT
    m13x5["13·5 Commuting groups"]
    m15x4["15·4 Small tables"]
    m20x5["20·5 Contraction"]
    m21x3["21·3 Intermediate sizes"]
    m21x6["21·6 Small intersections"]
    m22x1["22·1 Steps"]
    m22x2["22·2 Total loss"]
    m22x3["22·3 Potential"]
    m22x4["22·4 Termination"]
    m22x5["22·5 Uniform bound"]
    m15x4 --> m22x1
    m20x5 --> m22x1
    m21x3 --> m22x1
    m21x6 --> m22x1
    m13x5 --> m22x2
    m22x1 --> m22x2
    m22x2 --> m22x3
    m22x3 --> m22x4
    m22x4 --> m22x5
```

</details>
