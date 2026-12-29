---
namespace: 22_diameter/2_totals
imports:
  - ../10_scales/1_parameters.md
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
  - ../12_states/3_disjoint.md
  - ../13_charges/3_powers.md
  - ../13_charges/5_commuting.md
  - ../13_charges/6_decreases.md
  - 1_steps.md
---

# Total loss at strict steps

---

<a id="22_diameter/2_totals::def::prefix"></a>`def::prefix` << [22_diameter/1_steps::def::steps](1_steps.md#22_diameter/1_steps::def::steps), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient)

**Definition (The last state is unrestricted).**
Start at the state of [first](1_steps.md#22_diameter/1_steps::lem::first). A prefix of length $n\ge0$ consists of states indexed by $0,\ldots,n$ with the transitions of [successor](1_steps.md#22_diameter/1_steps::prop::successor), using the same original model and cutoff throughout. We require the query bound at indices $0,\ldots,n-1$. At index $n$ we require only the state conditions. Write $b_i,r_i,\delta_i,H_i,D_i$ for the log size, radius, distance to the projected cutoff, subgroup and residual at index $i$. Thus here $D_i$ denotes a subgroup of $G$, with the index referring to the sequence of states.

---

<a id="22_diameter/2_totals::lem::counts"></a>`lem::counts` << [def::prefix](#22_diameter/2_totals::def::prefix), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [12_states/3_disjoint::def::width](../12_states/3_disjoint.md#12_states/3_disjoint::def::width), [11_residuals/2_quotients::def::limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit)

**Lemma (Strict steps, width reductions and enlargements).**
There are fewer than $M$ strict steps and at most $\log_2 M$ width reductions in any prefix. The number of enlargements is at most one plus the sum of these two counts.

**Proof.**
At each strict step there is a strict witness by [certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate) and [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). Since the $H_i$ are nested, [strict](../12_states/2_fibres.md#12_states/2_fibres::lem::strict) gives the first bound. The width never increases and stays in $[1,M)$ by [range](../12_states/3_disjoint.md#12_states/3_disjoint::lem::range), so each halving contributes to the second bound.

By [steps](1_steps.md#22_diameter/1_steps::def::steps), an enlargement outputs $b'\ge\log R$ and growth cannot reduce $b$. A contraction outputs $b'\ge b_* /(2M)>\log R$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Thus an enlargement must occur initially or immediately after a strict step or width reduction. $\blacksquare$

---

<a id="22_diameter/2_totals::lem::uniform"></a>`lem::uniform` << [def::prefix](#22_diameter/2_totals::def::prefix), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), [13_charges/3_powers::def::family](../13_charges/3_powers.md#13_charges/3_powers::def::family)

**Lemma (Uniform families on a selection of large losses).**
For one fixed collection of centralizer steps from [successor](1_steps.md#22_diameter/1_steps::prop::successor), the sum of the parameters $\beta$ over the steps in this collection in any prefix is $O(W)$, uniformly over all such prefixes.

**Proof.**
Suppose on a subsequence we can choose prefixes with

$$
                      E=\frac1W\sum\beta\longrightarrow\infty .
$$

There are $O(W)$ selected steps by [counts](#22_diameter/2_totals::lem::counts). Drop those with $\beta<\sqrt E$. Their sum is $O(W\sqrt E)$, leaving a nonempty list of total at least $EW/2$ eventually.

Choose an absolute $c>0$ for the lower bound $\log k\ge c\beta$ in [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost) for this collection. For each remaining step consider all families for its actual table satisfying this bound. With the notation of [family](../13_charges/3_powers.md#13_charges/3_powers::def::family) measure each by

$$
     \frac{\log k}{\log P}
       +\frac{w^2+w\Gamma+h(V_{w^6})-F}{F}.
$$

These numbers are nonnegative, with $F>0$ by the family conditions. The maximum, over the remaining steps, of the infimum for that step tends to zero. Indeed take the infimum to be infinity if the set is empty. If the assertion failed, a further subsequence with one step chosen at each index would have its infimum bounded below by a positive constant. Since $\beta\ge\sqrt E$ this would contradict the existence assertion in [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost).

Choose a family within $1/W$ of the infimum at each remaining step. This gives uniform little-oh estimates for the list, including $\max k=P^{o(1)}$, and $\min\log k\ge c\sqrt E\to\infty$. As the subgroups are nested, the input to each later chosen step lies in the full inverse image of the subgroup generated by the preceding chosen table. The original model is fixed. Thus [powers](../13_charges/3_powers.md#13_charges/3_powers::prop::powers) applies to this ordered list and gives

$$
                  c EW/2\le\sum\log k\ll W ,
$$

a contradiction. $\blacksquare$

---

<a id="22_diameter/2_totals::prop::totals"></a>`prop::totals` << [def::prefix](#22_diameter/2_totals::def::prefix), [22_diameter/1_steps::def::steps](1_steps.md#22_diameter/1_steps::def::steps), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost)

**Proposition (Logarithmic losses in a prefix).**
Uniformly over all prefixes, the number of steps with a subgroup certificate is $O(W/\ell)$ and

$$
               \sum_{i\ \mathrm{strict}}\log^+(b_i/b_{i+1})\ll W .
$$

Here the count refers to steps of type 4.

**Proof.**
Take the steps of type 4 in order. For each of them use the pair consisting of the group at the layer of its certificate and the output group. These pairs are nested in the required order because each intermediate group is contained in the input group and contains the output group. There are $O(W)$ pairs by [counts](#22_diameter/2_totals::lem::counts). By [certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), the conditions on the subgroup and its generators in [commuting](../13_charges/5_commuting.md#13_charges/5_commuting::prop::commuting) hold, including for certificates in an intermediate quotient. By [steps](1_steps.md#22_diameter/1_steps::def::steps) the ratio of output to input log size is at least $1/(4M^3)$. Thus [commuting](../13_charges/5_commuting.md#13_charges/5_commuting::prop::commuting) gives both the count and a sum $O(W)$ on this part.

For steps of type 5, use the bound $\log^+(b_i/b_{i+1})\ll1+\beta_i$ from [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). Sum over the fixed finite list of collections using [uniform](#22_diameter/2_totals::lem::uniform) and [counts](#22_diameter/2_totals::lem::counts). This gives the same bound for the second part. $\blacksquare$
