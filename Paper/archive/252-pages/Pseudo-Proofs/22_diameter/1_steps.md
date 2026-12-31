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
  - ../21_separation/6_small.md
---

# The possible steps

At each state we test growth before using a change of subgroup. A step only requires the query bound at its input. This allows estimates over prefixes ending at the first state where that bound might fail.

---

<a id="22_diameter/1_steps::def::steps"></a>`def::steps` << [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [12_states/3_disjoint::def::width](../12_states/3_disjoint.md#12_states/3_disjoint::def::width), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [11_residuals/2_quotients::def::limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit)

**Definition (A list of transitions).**
Use primes for the next state. All steps satisfy $H'\le H$. We have $\delta'\le\delta$ except where a separate bound is given. Write $t=r'/r$.

1. **Enlargement.** If $b<\log R$, keep the group data and $p$, put $t=R$ and take $A'=A^R$. We require $b'\ge\log R$.
2. **Growth.** When $b\ge\log R$, keep the group data and $p$. Either $1<t\le R^{1201}$ and $b'\ge1.001 b$, or $R\le t\le U_*$ and $b'\ge b\,t^{1/\ell}$.
3. **Width reduction.** For $\log R\le b<b_*$, decrease the width to at most half, with $\log t\le2 W^{.95}$.
4. **Subgroup certificate.** Carry a subgroup certificate at the input or at an intermediate layer, with $t\le R^{1201}$ and $b'\ge b/(4M^3)$.
5. **Centralizer.** Use a transition with a loss parameter as in [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), with $t\le R^{1201}$.
6. **Contraction.** For $b\ge b_*$ take

   $$
       t=R^{1/3-m},\qquad b'\ge b/(2M),\qquad
       \delta'\le\delta+r R^{1155}.
   $$

We call types 4 and 5 strict steps. Each comes with a strict witness. For every type the output is required to be a state, with $b'\ge\log 2$. Only transitions constructed below are used. Thus type 5 ranges over a fixed finite list of collections with the stated loss property.

---

<a id="22_diameter/1_steps::lem::first"></a>`lem::first` << [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient)

**Lemma (Initial state).**
There is a state with $H=U=G$, $Q=G$, $p=v_*$, $r=1$, $A=S$ and $\delta=0$, satisfying the query bound.

**Proof.**
By [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality) the residual is $G$, with trivial centralizer by simplicity. The generators $S$ have original length at most one. The cutoff is nonnegative with generator displacements at most one by [mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother). For the trivial kernel we have $\mathcal R_{1,1}v_*=v_*$, so these data form a state<sup>[state](../12_states/1_state.md#12_states/1_state::def::state)</sup>. Use $U_*=P^{o(1)}$ from [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) for the query bound. $\blacksquare$

---

<a id="22_diameter/1_steps::lem::elementary"></a>`lem::elementary` << [def::steps](#22_diameter/1_steps::def::steps), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready)

**Lemma (Enlargement and growth on a fixed quotient).**
Every input with $b<\log R$ admits type 1. For any $1\le t\le U_*$ one may keep the group data and $p$, use radius $rt$ and take $A'=D_t$, or $A'=A^t$. These give type 2 whenever its numerical conditions hold.

**Proof.**
Both tables generate $Q$ and have displacement at most $rt$ at $p$, since $A\subseteq D_1$ and displacement is subadditive<sup>[displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)</sup>. They are symmetric and contain $1$. For enlargement, if $A^R=Q$ then $Q=D_R$ and [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) bounds all its original lengths by $2P^5$. This contradicts [exclusion](../11_residuals/3_normal.md#11_residuals/3_normal::thm::exclusion). A shortest path in the generators $A$ to an element outside $A^R$ has at least $R+1$ distinct vertices in $A^R$, giving $h(A^R)\ge\log R$. $\blacksquare$

---

<a id="22_diameter/1_steps::prop::successor"></a>`prop::successor` << [def::steps](#22_diameter/1_steps::def::steps), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [12_states/3_disjoint::def::disjoint](../12_states/3_disjoint.md#12_states/3_disjoint::def::disjoint)

**Proposition (Existence of a step).**
For all sufficiently large indices, every state satisfying the query bound has a successor of one of the six types.

**Proof.**
Use [elementary](#22_diameter/1_steps::lem::elementary) if $b<\log R$. Henceforth $b\ge\log R$.

**Small tables.** Suppose $b<b_*$. If $h(A^R)>2b$, take growth with $t=R$. Otherwise [low](../15_windows/1_scales.md#15_windows/1_scales::as::low) holds. Choose $L$ as in [candidates](../15_windows/1_scales.md#15_windows/1_scales::def::candidates). By [room](../15_windows/1_scales.md#15_windows/1_scales::lem::room) we have $R<L<L+2b_0\le U_*$ and $\log(L+2b_0)\le2 W^{.95}$. If $h(A^L)>bL^{1/\ell}$, take growth with $t=L$ and $A'=A^L$.

If $A^L$ contains a disjoint pair in $Q$, apply [width_drop](../12_states/3_disjoint.md#12_states/3_disjoint::lem::width_drop) with $a=L$, giving type 3. Otherwise [windows](../15_windows/1_scales.md#15_windows/1_scales::as::windows) holds, so [low_step](../15_windows/4_step.md#15_windows/4_step::prop::low_step) gives type 5.

**Large tables.** Suppose $b\ge b_*$. Use $A_0=D_1$ as the generating table for all tests at this input. This is allowed by [elementary](#22_diameter/1_steps::lem::elementary) with $t=1$. It is part of the construction of a single step. Replacing $b$ in a lower bound by $f=h(A_0)\ge b$ only strengthens that bound. Likewise a loss parameter controlling $\log^+(f/b')$ controls $\log^+(b/b')$, with the same family, since we leave all quotient data unchanged.

If $h(D_{R^{1200}})>1.001 f$, take growth to that ball. If $h(D_t)>ft^{1/\ell}$ for any $R^{1200}\le t\le U_*$, take growth to one such ball. These tests are within range by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Otherwise the table $A_0$ satisfies the two volume bounds in [large](../19_paths/5_setting.md#19_paths/5_setting::as::large).

Suppose there are disjoint elements $x,y$ in $Q$ with $x\in D_{R^{1200}}$ and $|y|\le P^6$. Apply [one_near](../12_states/3_disjoint.md#12_states/3_disjoint::prop::one_near) to $A_0,x,y$, using [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) for $A_0,x$. Each entry of the resulting table $T$ has displacement at $v$ at most

$$
         R^{1200}+2M+2+4b_0\le R^{1201}\le U_* ,
$$

since $M=O(W)$ and $b_0=\lceil W^5\rceil$ by [radii](../11_residuals/4_tests.md#11_residuals/4_tests::def::radii). This calculation uses only $x$ and $A_0$. Thus $T$ has representatives of original length at most $2P^5$. The image of $T$ has log size at least $f/(2M)$, so [projection](../12_states/1_state.md#12_states/1_state::lem::projection) and [transfer](../12_states/1_state.md#12_states/1_state::lem::transfer) with $w=v$ and $t=R^{1201}$ give a state. The subgroup certificate gives type 4.

In the absence of such a pair, the path from [unsaturated](../19_paths/5_setting.md#19_paths/5_setting::lem::unsaturated) satisfies [active](../19_paths/5_setting.md#19_paths/5_setting::as::active). If no segment separates<sup>[separation](../19_paths/3_rank.md#19_paths/3_rank::def::separation)</sup>, apply [contraction](../20_conjugates/5_contraction.md#20_conjugates/5_contraction::prop::contraction) to obtain type 4 or 6.

Otherwise fix a separating segment<sup>[separated](../21_separation/1_states.md#21_separation/1_states::as::separated)</sup>. Let $\Gamma_a$ be the maximum log size of a centralizer intersection on $D_{R^a}$, testing nonidentity elements of that ball, and let $\eta=1/(\ell\sqrt j)$ as in [intersections](../21_separation/1_states.md#21_separation/1_states::def::intersections).

- For $\Gamma_{.08}\ge .1 f$ use [large](../21_separation/2_large.md#21_separation/2_large::prop::large).
- For $\Gamma_{.08}<.1 f$ and $\Gamma_{.04}\ge\eta f$ use [medium](../21_separation/3_plateau.md#21_separation/3_plateau::prop::medium).
- For $\Gamma_{.08}<.1 f$ and $\Gamma_{.04}<\eta f$ use [small_step](../21_separation/6_small.md#21_separation/6_small::prop::small_step).

All three give type 5. These and the small table transition are the promised fixed list of collections. The constructions use the query bound only for the input. $\blacksquare$
