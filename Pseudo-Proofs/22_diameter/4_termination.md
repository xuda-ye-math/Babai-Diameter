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

<a id="22_diameter/4_termination::lem::finite"></a>`lem::finite` << [22_diameter/2_totals::def::prefix](2_totals.md#22_diameter/2_totals::def::prefix), [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Lemma (A bound for the length of a prefix).**
Fix a sufficiently large index of the sequence. For every prefix of length $n$,

$$
          r_n\ge |G|^{-1},\qquad n\le C_1jW\ell+\log|G|
$$

with $C_1$ from [balance](3_prefix.md#22_diameter/3_prefix::lem::balance).

**Proof.**
Suppose $r_n<1/|G|$. In the final state write $Q,p,A,\delta$ for the quotient, vector, generating table and distance to the projected cutoff. Every element of $Q$ is represented by a word of length at most $|Q|-1$ in $A$, since a shortest path has no repeated vertices. As each letter moves $p$ by at most $r_n$, subadditivity in [displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement) gives

$$
           \ell_p(x)\le(|Q|-1)r_n<1\qquad(x\in Q).
$$

By [legal](3_prefix.md#22_diameter/3_prefix::prop::legal), $1+2\delta<P^2$. Hence [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) supplies a lift of original length at most $2P^5$ for every $x\in Q$. This contradicts [exclusion](../11_residuals/3_normal.md#11_residuals/3_normal::thm::exclusion) applied to the nontrivial group $Q$ as a normal subgroup of itself. Hence $\log r_n\ge-\log|G|$. Substitution in [balance](3_prefix.md#22_diameter/3_prefix::lem::balance) proves the bound on $n$. $\blacksquare$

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

Choose the common model by [prepayment](../10_scales/2_mother.md#10_scales/2_mother::prop::prepayment) as in [ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient). Fix one index sufficiently large for all step constructions and prefix estimates. A prefix of length zero exists by [first](1_steps.md#22_diameter/1_steps::lem::first). Every such finite prefix ends at a state satisfying the query bound by [legal](3_prefix.md#22_diameter/3_prefix::prop::legal), so [successor](1_steps.md#22_diameter/1_steps::prop::successor) extends it by one step. Induction gives a prefix of any prescribed finite length, contradicting [finite](#22_diameter/4_termination::lem::finite). $\blacksquare$
