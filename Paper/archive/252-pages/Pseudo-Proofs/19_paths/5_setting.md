---
namespace: 19_paths/5_setting
imports:
  - ../10_scales/1_parameters.md
  - ../11_residuals/3_normal.md
  - ../12_states/1_state.md
  - ../12_states/3_disjoint.md
  - 1_increments.md
  - 3_rank.md
---

# Applying the path to a large table

---

<a id="19_paths/5_setting::as::large"></a>`as::large` << [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Assumption (A large displacement ball after testing growth).**
Take a state satisfying the query bound, with $A=D_1$, $b=f\ge b_*$ and

$$
 h(D_{R^{1200}})\le1.001f,\qquad
 h(D_s)\le f s^{1/\ell}\quad(R^{1200}\le s\le U_*).
$$

Use $v=p/r$ for the vector in the action.

---

<a id="19_paths/5_setting::lem::unsaturated"></a>`lem::unsaturated` << [as::large](#19_paths/5_setting::as::large), [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/3_rank::def::path](3_rank.md#19_paths/3_rank::def::path)

**Lemma (A positive increment).**
Under the large table assumptions the increment hypotheses hold for the action of the state, with

$$
                   J=h(D_{R^{1154}})-h(D_{R^{1134}}).
$$

Consequently there is a path as in [paths](3_rank.md#19_paths/3_rank::prop::paths).

**Proof.**
By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), $1\le m\le R^{.001}$ and $R^{1200}<U_*$. The upper bound $J\le.001 f$ follows from [large](#19_paths/5_setting::as::large) and monotonicity.

If $J<\log 2$, put $B=D_{R^{1134}}$. For $y\in B^3\setminus B^2$ the sets $B$ and $yB$ are disjoint and lie in $D_{R^{1154}}$, contradicting $J<\log 2$. Thus $B^3=B^2$ and $B^2=\langle B\rangle=Q$ because $A\subseteq B$.

But $B^2\subseteq D_{U_*}$ consists of elements of original length at most $2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Applied to $Q$ itself, [exclusion](../11_residuals/3_normal.md#11_residuals/3_normal::thm::exclusion) would give $Q=1$, impossible for a state. This proves the lower bound. Apply [paths](3_rank.md#19_paths/3_rank::prop::paths) to the orthogonal action of [state](../12_states/1_state.md#12_states/1_state::def::state). $\blacksquare$

---

<a id="19_paths/5_setting::as::active"></a>`as::active` << [as::large](#19_paths/5_setting::as::large), [12_states/3_disjoint::def::disjoint](../12_states/3_disjoint.md#12_states/3_disjoint::def::disjoint), [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/3_rank::def::path](3_rank.md#19_paths/3_rank::def::path)

**Assumption (Path after excluding an initial pair).**
Under [large](#19_paths/5_setting::as::large), assume there are no elements $x,y$ disjoint in $Q$ with $x\in D_{R^{1200}}$ and $|y|\le P^6$. Fix a path satisfying the estimates of [paths](3_rank.md#19_paths/3_rank::prop::paths) for the action of the state. The increment assumptions are valid by [unsaturated](#19_paths/5_setting::lem::unsaturated). Use $A_0=D_1$ for the generating table when other alphabets occur.
