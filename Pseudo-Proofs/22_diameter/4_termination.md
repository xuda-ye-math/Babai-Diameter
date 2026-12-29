---
namespace: 22_diameter/4_termination
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../10_scales/1_parameters.md
  - ../10_scales/2_mother.md
  - ../11_residuals/2_quotients.md
  - ../11_residuals/3_normal.md
  - ../12_states/1_state.md
  - 1_steps.md
  - 2_totals.md
  - 3_prefix.md
---

# Termination and the classical families

The lower bound on the radius in this section depends on the individual finite group. That suffices, since all prefixes for this one instance will have a common finite length bound.

---

<a id="22_diameter/4_termination::lem::finite"></a>`lem::finite` << [22_diameter/2_totals::def::prefix](2_totals.md#22_diameter/2_totals::def::prefix), [22_diameter/3_prefix::def::potential](3_prefix.md#22_diameter/3_prefix::def::potential), [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state)

**Lemma (A bound for the length of a prefix).**
Fix a sufficiently large index of the sequence. Every prefix ending at a state of radius $r_n$ has $r_n\ge1/|G|$. In particular the number of contractions satisfies

$$
            s_n\le\frac{C_1 j W\ell+\log |G|}{\Lambda}.
$$

All prefixes at this index have bounded length.

**Proof.**
Suppose $r_n<1/|G|$. In the final state write $Q,p,A,\delta$ for the quotient, vector, generating table and distance to the projected cutoff. Every element of $Q$ is represented by a word of length at most $|Q|-1$ in $A$, since a shortest path has no repeated vertices. As each letter moves $p$ by at most $r_n$, subadditivity in [displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement) gives

$$
           \ell_p(x)\le(|Q|-1)r_n<1\qquad(x\in Q).
$$

By [legal](3_prefix.md#22_diameter/3_prefix::prop::legal), $1+2\delta<P^2$. Hence [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) supplies a lift of original length at most $2P^5$ for every $x\in Q$. This contradicts [exclusion](../11_residuals/3_normal.md#11_residuals/3_normal::thm::exclusion) applied to the nontrivial group $Q$ as a normal subgroup of itself. The radius bound and [balance](3_prefix.md#22_diameter/3_prefix::lem::balance) give the stated contraction bound.

By [counts](2_totals.md#22_diameter/2_totals::lem::counts), all steps other than growth and contractions have bounded total count. There are thus boundedly many consecutive runs of growth. On a growth step, [steps](1_steps.md#22_diameter/1_steps::def::steps) gives $b_{i+1}\ge1.001 b_i$, since in the second case $R^{1/\ell}\to\infty$. Every state satisfies $\log 2\le b_i\le\log|G|$. Each run therefore has length at most

$$
                    \frac{\log(\log|G|/\log2)}{\log(1.001)} .
$$

This bounds the length of the whole prefix. $\blacksquare$

---

<a id="22_diameter/4_termination::thm::classical"></a>`thm::classical` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/3_classical::def::classical](../1_foundations/3_classical.md#1_foundations/3_classical::def::classical)

**Theorem (Large natural dimensions).**
There are absolute constants $n_0,C$ such that for every finite simple classical group $G$ of natural dimension at least $n_0$, with $X=\lceil\log|G|\rceil$,

$$
                         \Delta(G)\le X^{C\log\log X}.
$$

**Proof.**
If there were no such constants, for each integer $i$ we could choose a group of natural dimension at least $i$ and a generating set $S$ with

$$
                  \log\Delta(G,S)> i\,\log X\log\log X .
$$

We may include inverses and the identity by [diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter). The order bound in [classical](../1_foundations/3_classical.md#1_foundations/3_classical::def::classical) gives $X\to\infty$. Then $W=\lceil\log_2(2X)\rceil\asymp\log X$ and $\ell=\log W\sim\log\log X$, giving precisely the sequence of [scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales).

Choose the fixed data of [ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient) by [prepayment](../10_scales/2_mother.md#10_scales/2_mother::prop::prepayment). Fix one index sufficiently large for the uniform prefix estimates and the step constructions. A prefix of length zero exists by [first](1_steps.md#22_diameter/1_steps::lem::first). By [finite](#22_diameter/4_termination::lem::finite) there is a prefix of maximum length. Its last state satisfies the query bound by [legal](3_prefix.md#22_diameter/3_prefix::prop::legal), so [successor](1_steps.md#22_diameter/1_steps::prop::successor) extends the prefix by one step. This contradiction proves the theorem. $\blacksquare$
