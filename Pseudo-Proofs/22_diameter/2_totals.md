---
namespace: 22_diameter/2_totals
imports:
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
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

<a id="22_diameter/2_totals::lem::counts"></a>`lem::counts` << [def::prefix](#22_diameter/2_totals::def::prefix), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), [11_residuals/2_quotients::def::limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit)

**Lemma (Number of strict steps).**
Every prefix has fewer than $M$ strict steps.

**Proof.**
Each has a strict witness by [certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate) and [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). The subgroups $H_i$ are nested by [steps](1_steps.md#22_diameter/1_steps::def::steps), so [strict](../12_states/2_fibres.md#12_states/2_fibres::lem::strict) applies. $\blacksquare$

---

<a id="22_diameter/2_totals::lem::uniform"></a>`lem::uniform` << [def::prefix](#22_diameter/2_totals::def::prefix), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), [13_charges/3_powers::def::family](../13_charges/3_powers.md#13_charges/3_powers::def::family), [11_residuals/2_quotients::def::limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit)

**Lemma (Total loss parameter in one collection).**
Fix one collection of centralizer steps from [successor](1_steps.md#22_diameter/1_steps::prop::successor). Uniformly over all prefixes, the sum of the parameters $\beta$ for its steps is $O(W)$.

**Proof.**
For a [family](../13_charges/3_powers.md#13_charges/3_powers::def::family) with $w=10\log k$ and $F=h(V_1)>0$ define the nonnegative error

$$
 \epsilon=\frac{\log k}{\log P}
       +\frac{w^2+w\Gamma+h(V_{w^6})-F}{F}.
$$

First fix an integer $A_0\ge2$ so that eventually every list of fewer than $M$ families, nested as in [powers](../13_charges/3_powers.md#13_charges/3_powers::prop::powers) and using our common original model, satisfies

$$
 \left(\log k_i\ge A_0,\ \epsilon_i\le1/A_0\ \text{for every }i\right)
          \quad\Longrightarrow\quad \sum_i\log k_i\le A_0W .
$$

Such an $A_0$ exists. Otherwise for successive integers $a\to\infty$ choose strictly increasing indices with lists violating the implication for $A_0=a$. Their lengths are $O(W)$ by [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit). The lower bound on $\log k_i$ and the upper bound on $\epsilon_i$ give all the uniform limits in [powers](../13_charges/3_powers.md#13_charges/3_powers::prop::powers), contradicting $\sum_i\log k_i>aW$.

Now take the uniform constant $c>0$ in $\log k\ge c\beta$ from [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). For some fixed $B_0$, eventually every step of the collection with $\beta\ge B_0$ admits a family for its actual table $T$ with

$$
             \log k\ge\max\{A_0,c\beta\},\qquad \epsilon\le1/A_0 .
$$

Failure would supply a subsequence with one counterexample at each index and $\beta\to\infty$, contrary to [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost).

In a prefix choose such a family for each of these steps, keeping their order. The input group of the next selected step lies in the preceding output group $q^{-1}(\langle T\rangle)$, even when we skip steps. There are fewer than $M$ entries by [counts](#22_diameter/2_totals::lem::counts). The remaining steps of this collection have $\beta<B_0$. Thus

$$
             \sum\beta\le B_0 M+c^{-1}A_0W=O(W).
             \qquad\blacksquare
$$

---

<a id="22_diameter/2_totals::prop::totals"></a>`prop::totals` << [def::prefix](#22_diameter/2_totals::def::prefix), [22_diameter/1_steps::def::steps](1_steps.md#22_diameter/1_steps::def::steps), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost)

**Proposition (Total cost of strict steps).**
Uniformly over all prefixes there are $O(W/\ell)$ subgroup certificate steps, and

$$
          \sum_{i\ \mathrm{strict}}\left(1+\log^+(b_i/b_{i+1})\right)\ll W .
$$

**Proof.**
The unit terms total $O(W)$ by [counts](#22_diameter/2_totals::lem::counts) and [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit). Take the subgroup certificates in order, pairing the group at the layer of each certificate with the output group. Even at an intermediate layer the first group lies between the input and output groups, so the pairs are nested. The subgroup, its generators and the centralization condition are exactly those of [certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate). By [steps](1_steps.md#22_diameter/1_steps::def::steps) the size bound is $b_{i+1}\ge b_i/(4M^3)$ across the entire step. Thus [commuting](../13_charges/5_commuting.md#13_charges/5_commuting::prop::commuting) gives both the certificate count and a sum of logarithmic losses $O(W)$ for these steps.

For centralizer steps we have $\log^+(b_i/b_{i+1})=O(1+\beta_i)$ by [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). Apply [uniform](#22_diameter/2_totals::lem::uniform) to each of the fixed finite number of collections. $\blacksquare$
