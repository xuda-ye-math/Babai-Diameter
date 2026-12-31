---
namespace: 22_diameter/3_prefix
imports:
  - ../10_scales/1_parameters.md
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - ../12_states/3_disjoint.md
  - ../13_charges/6_decreases.md
  - 1_steps.md
  - 2_totals.md
---

# Radius, length and center of a prefix

Growth increases the table and width reduction decreases the number of commuting subgroups. Including both quantities in the potential bounds the sum of the radii as well as each individual radius.

---

<a id="22_diameter/3_prefix::def::potential"></a>`def::potential` << [22_diameter/2_totals::def::prefix](2_totals.md#22_diameter/2_totals::def::prefix), [22_diameter/1_steps::def::steps](1_steps.md#22_diameter/1_steps::def::steps), [12_states/1_state::def::slow](../12_states/1_state.md#12_states/1_state::def::slow), [12_states/3_disjoint::def::width](../12_states/3_disjoint.md#12_states/3_disjoint::def::width), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Definition (Potential and cost).**
For a prefix put $\omega_i=\omega(D_i)$, the width of its $i$th residual. With $L_g=10^8\log R$ from [slow](../12_states/1_state.md#12_states/1_state::def::slow), define

$$
   \Phi_i=\log r_i-L_g\log\frac{b_i}{\log2}
                  +10W^{.95}\log\omega_i,\qquad
   c_i=\begin{cases}
     1+\log^+(b_i/b_{i+1})&\text{at a strict step},\\
     0&\text{otherwise}.
   \end{cases}
$$

The potential is defined at all states, including the last, since $b_i\ge\log 2$ and $\omega_i\ge1$ by [range](../12_states/3_disjoint.md#12_states/3_disjoint::lem::range). The cost is defined only at the inputs of steps.

---

<a id="22_diameter/3_prefix::lem::balance"></a>`lem::balance` << [def::potential](#22_diameter/3_prefix::def::potential), [22_diameter/2_totals::def::prefix](2_totals.md#22_diameter/2_totals::def::prefix), [22_diameter/1_steps::def::steps](1_steps.md#22_diameter/1_steps::def::steps), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Lemma (The radius and the number of steps).**
There is an absolute constant $C_1$ such that for all sufficiently large indices every prefix of length $n$ satisfies

$$
                \log r_n+n\le C_1 jW\ell .
$$

**Proof.**
For each step we claim that $\Phi_{i+1}-\Phi_i+1\le L_gc_i$. Write $t=r_{i+1}/r_i$. The left side is

$$
    1+\log t+L_g\log\frac{b_i}{b_{i+1}}
         +10W^{.95}\log\frac{\omega_{i+1}}{\omega_i}.
$$

The last term is nonpositive by [range](../12_states/3_disjoint.md#12_states/3_disjoint::lem::range). Check the transitions in [steps](1_steps.md#22_diameter/1_steps::def::steps).

- **Growth.** The growth test bounds the first three terms together by zero, including at $t=1$.
- **Width reduction.** Since $b_i<b_*=(\log2)W^{\sqrt j}$, $b_{i+1}\ge\log2$ and $\omega_{i+1}\le\omega_i/2$, the expression is at most

  $$
     1+2W^{.95}+L_g\sqrt j\,\ell-10(\log2)W^{.95}<0 .
  $$

  Indeed $L_g\asymp j\ell$ and $j\le\sqrt{\log\ell}$ by [scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales).

- **Strict steps.** For either kind we have $1+\log t\le1+1201\log R\le L_g$. Taking the positive part of the log loss gives the claim.
- **Contraction.** The expression is at most

  $$
       1-(m-1/3)\log R+L_g\log(2M)<0 .
  $$

  Here $\log(2M)=O(\ell)$ by [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit), while $m/\ell\sim\sqrt j\to\infty$.

Sum over the prefix. The initial state has $r_0=1$ by [first](1_steps.md#22_diameter/1_steps::lem::first). Also $h(S)\ge\log2$, $1\le\omega_n\le\omega_0<M$ and $b_n\le h(G)<Y$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Therefore

$$
 \begin{aligned}
 \log r_n+n
 &\le L_g\left(\sum_{i<n}c_i+\log\frac{Y}{\log2}\right)
        +10W^{.95}\log M\\
 &\ll jW\ell ,
 \end{aligned}
$$

since [totals](2_totals.md#22_diameter/2_totals::prop::totals) gives $\sum_{i<n}c_i=O(W)$ and $\log Y=W\log2$. This uses no query bound at the final state. $\blacksquare$

---

<a id="22_diameter/3_prefix::prop::legal"></a>`prop::legal` << [22_diameter/2_totals::def::prefix](2_totals.md#22_diameter/2_totals::def::prefix), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [22_diameter/1_steps::def::steps](1_steps.md#22_diameter/1_steps::def::steps), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Proposition (Query bound including the last state).**
Put $H_{\mathrm{bd}}=C_1jW\ell$ with the constant of [balance](#22_diameter/3_prefix::lem::balance). Every prefix of length $n$ satisfies

$$
       \delta_n\le 2R^{1155}e^{H_{\mathrm{bd}}},\qquad
       \max\{r_nU_*,1\}+2\delta_n\le 5U_*e^{H_{\mathrm{bd}}}=P^{o(1)}<P^2 .
$$

In particular the last state satisfies the query bound.

**Proof.**
Every initial part of a prefix is itself a prefix, so [balance](#22_diameter/3_prefix::lem::balance) gives $r_i\le e^{H_{\mathrm{bd}}-i}$ for $0\le i\le n$. We have $\delta_0=0$ by [first](1_steps.md#22_diameter/1_steps::lem::first), and every transition in [steps](1_steps.md#22_diameter/1_steps::def::steps) has $\delta_{i+1}\le\delta_i+r_iR^{1155}$. Consequently

$$
       \delta_n\le R^{1155}e^{H_{\mathrm{bd}}}\sum_{i<n}e^{-i}
                   \le 2R^{1155}e^{H_{\mathrm{bd}}}.
$$

Use $R^{1155}\le U_*$, $\log U_*\sim W\ell$ and $H_{\mathrm{bd}}=o(\log P)$ from [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) to finish. $\blacksquare$
