---
namespace: 22_diameter/1_steps
imports:
  - ../1_foundations/2_displacement.md
  - ../10_scales/1_parameters.md
  - ../10_scales/2_mother.md
  - ../11_residuals/1_generation.md
  - ../11_residuals/2_quotients.md
  - ../11_residuals/3_normal.md
  - ../11_residuals/4_tests.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
  - ../12_states/3_disjoint.md
  - ../13_charges/6_decreases.md
  - ../15_windows/1_scales.md
  - ../15_windows/4_step.md
  - ../19_paths/3_rank.md
  - ../19_paths/5_setting.md
  - ../20_conjugates/5_contraction.md
  - ../21_separation/1_states.md
  - ../21_separation/2_large.md
  - ../21_separation/3_plateau.md
  - ../21_separation/4_smoothing.md
  - ../21_separation/6_small.md
---

# The possible steps

At each state we test growth before using a change of subgroup. A step only requires the query bound at its input. This allows estimates over prefixes ending at the first state where that bound might fail.

---

<a id="22_diameter/1_steps::def::steps"></a>`def::steps` << [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [12_states/1_state::def::slow](../12_states/1_state.md#12_states/1_state::def::slow), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [12_states/3_disjoint::def::width](../12_states/3_disjoint.md#12_states/3_disjoint::def::width), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [11_residuals/2_quotients::def::limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit)

**Definition (Five transitions).**
Use primes for the next state and put $t=r'/r$. In each step $H'\le H$, and $\delta'\le\delta$ except where a separate bound is given. The input must satisfy the query bound. At the output we require all state conditions, including $b'\ge\log 2$.

1. **Growth.** Keep the group data and $p$. For $1\le t\le U_*$ take $A'=D_t$, with $1+\log t\le L_g\log(b'/b)$.
2. **Width reduction.** For $\log R\le b<b_*$, decrease the width to at most half, with $\log t\le 2W^{.95}$.
3. **Subgroup certificate.** Use a certificate at the input or at an intermediate layer, with $t\le R^{1201}$ and $b'\ge b/(4M^3)$.
4. **Centralizer.** Use a transition with a loss parameter as in [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), with $t\le R^{1201}$.
5. **Contraction.** For $b\ge b_*$ take

   $$
       t=R^{1/3-m},\qquad b'\ge b/(2M),\qquad
       \delta'\le\delta+rR^{1155}.
   $$

The certificate and centralizer steps are called strict. Each carries a strict witness. We use only the constructions below, so centralizer steps belong to a fixed finite list of collections with the stated loss property.

---

<a id="22_diameter/1_steps::lem::first"></a>`lem::first` << [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient)

**Lemma (Initial state).**
There is a state with $H=U=G$, $Q=G$, $p=v_*$, $r=1$, $A=S$ and $\delta=0$, satisfying the query bound.

**Proof.**
By [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality) the residual is $G$, with trivial centralizer by simplicity. The generators $S$ have original length at most one. The cutoff is nonnegative with generator displacements at most one by [mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother). For the trivial kernel we have $\mathcal R_{1,1}v_*=v_*$, so these data form a state<sup>[state](../12_states/1_state.md#12_states/1_state::def::state)</sup>. Use $U_*=P^{o(1)}$ from [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) for the query bound. $\blacksquare$

---

<a id="22_diameter/1_steps::lem::elementary"></a>`lem::elementary` << [def::steps](#22_diameter/1_steps::def::steps), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [12_states/1_state::def::slow](../12_states/1_state.md#12_states/1_state::def::slow)

**Lemma (Growth on a fixed quotient).**
At any input satisfying the query bound, either there is a growth step or the state has slow growth and $b\ge\log R$.

**Proof.**
If slow growth fails, use any witnessing $t$. With $r'=rt$ the new unit ball is $D_t$. It is symmetric, contains $1$ and contains the generating set $A$, so the growth step is valid even for $t=1$.

For $b<\log R$ take $t=R^2\le U_*$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Every element of $D_t$ has original length at most $2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Thus $D_t\ne Q$ by [exclusion](../11_residuals/3_normal.md#11_residuals/3_normal::thm::exclusion) applied to the nontrivial normal subgroup $Q$ of itself. By subadditivity of displacement<sup>[displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)</sup>, $A^t\subseteq D_t$. A shortest path from $1$ to a point outside $A^t$ gives $t+1$ distinct points in $A^t$. Hence

$$
     h(D_t)\ge2\log R>2b,\qquad
     1+\log t=1+2\log R\le L_g\log 2 .
$$

This supplies a growth step. $\blacksquare$

---

<a id="22_diameter/1_steps::prop::successor"></a>`prop::successor` << [def::steps](#22_diameter/1_steps::def::steps), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [12_states/3_disjoint::def::disjoint](../12_states/3_disjoint.md#12_states/3_disjoint::def::disjoint)

**Proposition (Existence of a step).**
For all sufficiently large indices, every state satisfying the query bound has a successor of one of the five types.

**Proof.**
By [elementary](#22_diameter/1_steps::lem::elementary) we may assume slow growth and $b\ge\log R$. Use [volume_bounds](../12_states/1_state.md#12_states/1_state::lem::volume_bounds) throughout. In particular

$$
     h(A^{W^{300}})\le (1+1/j)b,\qquad
     h(D_{W^{300}})\le (1+1/j)f .
$$

**Small tables.** Suppose $b<b_*$. Since $h(A^R)\le2b$, the conditions in [low](../15_windows/1_scales.md#15_windows/1_scales::as::low) hold. Choose $L$ by [candidates](../15_windows/1_scales.md#15_windows/1_scales::def::candidates). By [room](../15_windows/1_scales.md#15_windows/1_scales::lem::room) we have $R<L<L+2b_0\le U_*$ and $\log(L+2b_0)\le2W^{.95}$. Thus $h(A^L)\le h(D_L)\le bL^{1/\ell}$. If a disjoint pair occurs in $A^L$, use [width_drop](../12_states/3_disjoint.md#12_states/3_disjoint::lem::width_drop) with $a=L$. Otherwise [windows](../15_windows/1_scales.md#15_windows/1_scales::as::windows) holds and [low_step](../15_windows/4_step.md#15_windows/4_step::prop::low_step) gives a centralizer step.

**Large tables.** Suppose $b\ge b_*$. For the construction of this step use $A_0=D_1$ in place of $A$. It contains $A$, generates $Q$ and leaves the other state data unchanged. Its log size $f\ge b$ satisfies the bounds in [large](../19_paths/5_setting.md#19_paths/5_setting::as::large). A lower bound on $b'$ in terms of $f$ gives the required one in terms of $b$. Also $\log^+(b/b')\le\log^+(f/b')$ and any family for the table used to form the new subgroup is unchanged.

Suppose there are disjoint elements $x,y$ in $Q$ with $x\in D_{R^{1200}}$ and $|y|\le P^6$. Apply [one_near](../12_states/3_disjoint.md#12_states/3_disjoint::prop::one_near) to $A_0,x,y$, using [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) for $A_0,x$. Each entry of the resulting table $T$ has displacement at $v$ at most

$$
         R^{1200}+2M+2+4b_0\le R^{1201}\le U_* ,
$$

since $M=O(W)$ and $b_0=\lceil W^5\rceil$ by [radii](../11_residuals/4_tests.md#11_residuals/4_tests::def::radii). This calculation uses only $x$ and $A_0$. Thus $T$ has representatives of original length at most $2P^5$. The image of $T$ has log size at least $f/(2M)$, so [projection](../12_states/1_state.md#12_states/1_state::lem::projection) and [transfer](../12_states/1_state.md#12_states/1_state::lem::transfer) with $w=v$ and $t=R^{1201}$ give a state. This gives a certificate step.

In the absence of such a pair, the path from [unsaturated](../19_paths/5_setting.md#19_paths/5_setting::lem::unsaturated) satisfies [active](../19_paths/5_setting.md#19_paths/5_setting::as::active). If no segment separates<sup>[separation](../19_paths/3_rank.md#19_paths/3_rank::def::separation)</sup>, apply [contraction](../20_conjugates/5_contraction.md#20_conjugates/5_contraction::prop::contraction) to obtain a certificate step or a contraction.

Otherwise fix a separating segment<sup>[separated](../21_separation/1_states.md#21_separation/1_states::as::separated)</sup>. Let $\Gamma_a$ be the maximum log size of a centralizer intersection on $D_{R^a}$, testing nonidentity elements of that ball, and let $\eta=1/(\ell\sqrt j)$ as in [intersections](../21_separation/1_states.md#21_separation/1_states::def::intersections).

- For $\Gamma_{.08}\ge .1 f$ use [large](../21_separation/2_large.md#21_separation/2_large::prop::large).
- For $\Gamma_{.08}<.1 f$ and $\Gamma_{.04}\ge\eta f$ use [medium](../21_separation/3_plateau.md#21_separation/3_plateau::prop::medium).
- For $\Gamma_{.08}<.1 f$ and $\Gamma_{.04}<\eta f$, the bound on $h(D_{W^{300}})$ above gives the last hypothesis of [small](../21_separation/4_smoothing.md#21_separation/4_smoothing::as::small). Apply [small_step](../21_separation/6_small.md#21_separation/6_small::prop::small_step).

All three give centralizer steps. These and the small table transition are the promised fixed list of collections. The constructions use the query bound only for the input. $\blacksquare$
