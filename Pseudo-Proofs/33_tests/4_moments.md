---
namespace: 33_tests/4_moments
imports:
  - 1_growth.md
  - ../1_foundations/1_notation.md
  - 2_models.md
  - 3_caps.md
  - ../8_soluble/1_extraction.md
  - ../8_soluble/3_commuting.md
  - ../9_commuting/1_diagonal.md
  - ../13_moments/1_tests.md
  - ../13_moments/3_detection.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../26_ranks/7_trials.md
  - ../28_small/1_window.md
  - ../28_small/5_step.md
  - ../31_models/1_data.md
  - ../31_models/3_reduced.md
  - ../32_coordinate/1_windows.md
  - ../32_coordinate/5_projection.md
  - ../32_coordinate/6_images.md
---

# Incompatible moment estimates on the simple factor

The first test requires a large centralizer. Its image modulo the radical is small, so a soluble subset must account for much of its size. The second test supplies a state which rules out a short commuting set extracted from that subset.

---

<a id="33_tests/4_moments::lem::centralizer"></a>`lem::centralizer` << [33_tests/1_growth::as::flat](1_growth.md#33_tests/1_growth::as::flat), [33_tests/2_models::def::threshold](2_models.md#33_tests/2_models::def::threshold), [13_moments/1_tests::as::screen](../13_moments/1_tests.md#13_moments/1_tests::as::screen)

**Lemma (A centralizer and a state).**
Set $u_0=z\lceil k^{20}\rceil$. Use the second model $\pi_s$ of [models](2_models.md#33_tests/2_models::lem::models), with $a_0,C_R$ chosen sufficiently large for [centralizers](3_caps.md#33_tests/3_caps::cor::centralizers). There exist $1\ne y\in V'_{u_0}$ and a state $\omega$ such that

$$
 \begin{gathered}
     \log |C_T(y)\cap V'_{u_0}|>f/k^2,\\
     |\operatorname{tr}(\omega\pi_s(x))|\le2e^{-W_0}
                         \quad(1\ne x\in V'_{4u_0P_0}).
 \end{gathered}
$$

**Proof.**
Apply [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection) on the group $T$ with rescaled balls $V'_{bs}$ at radius $s$, where $b$ will be $z$ or $2u_0P_0$. In both applications take exceptional set $\{1\}$. All radii in the argument lie between $z$ and $b_1$ when the rescaled radius is between one and the sixth power of the test parameter. This follows by [centralizers](3_caps.md#33_tests/3_caps::cor::centralizers) since both parameters $W_d,W_0$ are $O(k)$. The log sizes there are $(1+o(1))f_*$, by [window](../32_coordinate/1_windows.md#32_coordinate/1_windows::lem::window) and [projection](../32_coordinate/5_projection.md#32_coordinate/5_projection::lem::projection).

The absolute trace gap holds throughout, and $P_s^{-a_0}$ is less than $e^{-100W_d}$ and $e^{-100W_0}$ by [models](2_models.md#33_tests/2_models::lem::models). Also $k^2=o(f)$ since $\log f\sim k$. Thus it remains only to check the centralizer condition of [screen](../13_moments/1_tests.md#13_moments/1_tests::as::screen).

If the first conclusion fails, take $b=z$ and parameter $W_d=\log(2d)$. Since $zW_d^6\le u_0$ and $f/k^2=o(f_*/W_d)$, the centralizer condition holds. This contradicts part 2 of the detection theorem. For $b=2u_0P_0$ and parameter $W_0$, the bound $\tau=o(f_*/W_0)$ from [centralizers](3_caps.md#33_tests/3_caps::cor::centralizers) and [threshold](2_models.md#33_tests/2_models::def::threshold) gives the condition directly. Part 1 gives the state. $\blacksquare$

---

<a id="33_tests/4_moments::thm::impossible"></a>`thm::impossible` << [33_tests/1_growth::as::flat](1_growth.md#33_tests/1_growth::as::flat), [33_tests/2_models::def::threshold](2_models.md#33_tests/2_models::def::threshold), [8_soluble/1_extraction::as::sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::as::sample), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Theorem (Exclusion of the retained coordinate without growth).**
For sufficiently large fixed $C_R$ the hypotheses of [flat](1_growth.md#33_tests/1_growth::as::flat) are impossible.

**Proof.**

1. **A soluble subset.** Use $y,u_0,\omega$ of [centralizer](#33_tests/4_moments::lem::centralizer) and set $A'=C_T(y)\cap V'_{u_0}$. This is symmetric containing $1$ and $u_0\le Q'$. By [images](../32_coordinate/6_images.md#32_coordinate/6_images::thm::images) the log number of values in the quotient by the radical of $\langle A'\rangle$ is at most $f/(4k^2)$. Left divide a largest fiber by one of its members. The resulting subset $Y'$ of the radical lies in $V'_{2u_0}$, and

   $$
                       g=\log|Y'|\ge 3f/(4k^2).
   $$

2. **A commuting subset.** Use the original model in [models](2_models.md#33_tests/2_models::lem::models) for [sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::as::sample), with balls $V'_s$ and initial radius $2u_0$. Its required domain lies inside $J_{\rm old}^{\lfloor X^{405}\rfloor}$ by [original](../31_models/1_data.md#31_models/1_data::lem::original). We have $\log|T|\le X$, $k\le K$, $d_+\le\min(X^3,e^{3k})$ and $g\ge k^5$. Moreover

   $$
                 \log\big(k^4(2+d_+/g)\big)
                      =O(K^{\delta+2.1t})=o(k).
   $$

   By [commuting_sample](../8_soluble/3_commuting.md#8_soluble/3_commuting::thm::commuting_sample) the set $V'_{2u_0 P_0}$ contains a pairwise commuting set $A''$ with

   $$
              \log |A''|\gg\frac{f}{k^2 K^{2\delta+4.2t}}.
   $$

   Indeed the exponent in the length bound is $O(K^{\delta+2.1t})=o(\log P_0)$.

3. **The rank bound.** The second model contains $A''$, its square and its left differences in its domain. Apply [gram](../9_commuting/1_diagonal.md#9_commuting/1_diagonal::cor::gram) with $D=P_s$, dimension $d\le P_s^3$, error at most $P_s^{-a_0}$ and state $\omega$. All nonidentity left differences lie in $V'_{4u_0P_0}$. Consequently

   $$
       \log |A''|\ll(1+d e^{-2W_0})\log(2d)=o(f K^{-m})
   $$

   for every fixed $m>0$. Indeed $\log(2+d/f)=o(W_0)$, $W_0/\log K\to\infty$, and $\log(2d)\sim k\sim\log f$. This contradicts the lower bound. $\blacksquare$

---

<a id="33_tests/4_moments::cor::trials"></a>`cor::trials` << [33_tests/1_growth::def::choices](1_growth.md#33_tests/1_growth::def::choices), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [25_comparison/2_windows::def::small](../25_comparison/2_windows.md#25_comparison/2_windows::def::small)

**Corollary (A step whenever all growth tests hold).**
Under the extremal assumption $n>e^{10w}$. Fix $C_R$ sufficiently large in [choices](1_growth.md#33_tests/1_growth::def::choices). In every range a trial satisfying all the applicable inequalities there has a step.

**Proof.**
For small initial volumes use [large_dimension](../28_small/1_window.md#28_small/1_window::lem::large_dimension) and [small_step](../28_small/5_step.md#28_small/5_step::thm::small_step), since the first inequality at $i=1$ is enough. Above that range, if $n\le e^{10w}$ use the parent case of [ranges](../32_coordinate/1_windows.md#32_coordinate/1_windows::def::ranges). By [parent](1_growth.md#33_tests/1_growth::lem::parent) all tests hold, and the parent requires no trial in [interval](../32_coordinate/5_projection.md#32_coordinate/5_projection::def::interval). Thus [impossible](#33_tests/4_moments::thm::impossible) gives a contradiction.

For a trial above the small range, absence of a step and the first inequality at $i=1$ give [interval](../32_coordinate/5_projection.md#32_coordinate/5_projection::def::interval) in the action case. If all tests hold we have [flat](1_growth.md#33_tests/1_growth::as::flat), again impossible. The finitely many fixed parameters used in the two cases of [centralizers](3_caps.md#33_tests/3_caps::cor::centralizers) can be covered by a single sufficiently large $C_R$ by [reduced_model](../31_models/3_reduced.md#31_models/3_reduced::thm::reduced_model). $\blacksquare$
