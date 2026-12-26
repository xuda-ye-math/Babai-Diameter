# A quasipolynomial diameter bound for finite simple groups

This candidate proof takes the polynomial diameter bound for alternating groups as an external input. For any nonabelian finite simple group $G$ and any generating set $S$, the proposed bound is

$$
\Delta(G,S)\le X^{O(\log X)},\qquad X=\lceil\log |G|\rceil .
$$

[Paper](../Paper/main.pdf) · [Main theorem](6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) · [Alternating input](6_diameter/1_record.md#6_diameter/1_record::as::alternating) · [References](references.md) · [Offline reader](dependencies.html)

A counterexample would give slowly growing displacement balls. Two local unitary models control the centralizers in these balls. A moment argument then forces a coefficient bound below the minimum allowed by the dimension.

## Notation

| Symbol | Meaning |
|---|---|
| $\Delta(G,S)$ | Undirected word diameter. Omitting $S$ takes the maximum over generating sets. |
| $X$ | Ambient bound on log order. It stays fixed in the descent. |
| $P$, $B$, $h$ | Extremal group, its log order and the log size of its generating set. |
| $B_s$, $V_s$ | Word ball and displacement ball. The extremal choice gives $V_1=S$. |
| $u$, $Q=e^u$ | Scale chosen once at a record. Every fixed power of $X$ is $Q^{o(1)}$. |
| $\pi$, $d$, $T(C)$ | Local unitary model, its dimension and the minimum over states of the largest absolute coefficient on $C$ away from $1$. |

All logarithms are natural unless a base is shown. The [definitions](1_foundations/1_notation.md) fix the conventions.

## Dependency Graph

Arrows run from prerequisites to results. The diagram omits arrows implied by longer paths. The [interactive graph](dependencies.html?graph=1) also shows individual statements.

```mermaid
flowchart BT
    mR["R References"] --> m21["2·1 Window"]
    m11["1·1 Notation"] --> m12["1·2 Displacement"] --> m21 --> m22["2·2 Selection"] --> m23["2·3 Walk"] --> m24["2·4 Smoothing"] --> m25["2·5 Transfer"] --> m26["2·6 Concentration"] --> m27["2·7 Compression"] --> m62["6·2 Extremum"]
    m11 --> m13["1·3 Classical groups"] --> m31["3·1 Subspaces"] --> m32["3·2 Counting"] --> m64["6·4 Centralizers"] --> m65["6·5 Diameter"]
    m31 --> m33["3·3 Movement"] --> m64
    mR --> m13 --> m61["6·1 Records"] --> m62 --> m64
    m61 --> m63["6·3 Socle"] --> m64
    mR --> m41["4·1 Kernels"] --> m42["4·2 Blocks"] --> m43["4·3 Columns"] --> m44["4·4 Soluble groups"] --> m48["4·8 Products"] --> m64
    m11 --> m41
    m43 --> m45["4·5 Lifts"] --> m46["4·6 Simple factors"] --> m48
    m13 --> m46
    m45 --> m47["4·7 Dimensions"] --> m48
    m11 --> m52["5·2 Conjugacy"] --> m53["5·3 Conditioning"] --> m54["5·4 Averaging"] --> m55["5·5 Obstruction"] --> m65
    m51["5·1 Moments"] --> m54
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
| 6·5 | [Diameter](6_diameter/5_diameter.md) | Apply the obstruction twice and use a second moment | `thm::diameter` |
| R | [References](references.md) | Locate the external inputs and their versions | `ref::EMST` |

## Reading Order

1. Consult R for the external statements. Start with 1·1–1·3 for the common notation and elementary reductions.
2. Read 2·1–2·7, 3·1–3·3, 4·1–4·8 and 5·1–5·5 in any order between chapters. Within each chapter follow the file numbers.
3. Follow 6·1–6·5 in order. For a first pass through the argument, read this chapter after the definitions and follow the links back as needed.
