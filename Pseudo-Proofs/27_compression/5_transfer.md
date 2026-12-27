---
namespace: 27_compression/5_transfer
imports:
  - 2_radius.md
  - 3_probes.md
  - 4_layers.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/5_perfect.md
  - ../25_comparison/7_flags.md
  - ../26_ranks/1_actions.md
  - ../26_ranks/7_trials.md
---

# Passage between consecutive rank levels

A large orbit supplies many letters of low rank even after conjugation. When all orbits are small, a single fiber centralizes every probe in the action on the selected factors. We give the passage for arbitrary stable subgroups obtained from the indicated letters, so that a separate argument can choose the subgroup with enough surviving labels.

---

<a id="27_compression/5_transfer::thm::passage"></a>`thm::passage` << [27_compression/2_radius::def::flat](2_radius.md#27_compression/2_radius::def::flat), [27_compression/3_probes::def::probes](3_probes.md#27_compression/3_probes::def::probes), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [26_ranks/7_trials::def::reduced](../26_ranks/7_trials.md#26_ranks/7_trials::def::reduced), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action)

**Theorem (A sample with forward and reverse estimates).**
Consider a reduction of the test at level $j<J_*$, with a flat interval. Assume either the labels of $H$ are inner or $K e^w=o(b/\lambda^2)$. There is a sample of elements $\mathcal A\subseteq Z^{6s}$ with distinct labels in the product of inner groups $A_0$ of the action of $H$, with

$$
                       \log|\mathcal A|\ge b/(2\lambda^2).
$$

For every current action on a stable $J\le\langle\mathcal A\rangle$ there is a family $\mathscr E'$ giving an input at level $j+1$. Write $\mathscr E$ for the original family at level $j$. For every $\widehat x\in\widehat P_J$ with

$$
             q_J(x)\ne1,\qquad |\widehat x|_Z\le DX^{-9R}
$$

there exists $\widehat y\in\widehat P_H$ with

$$
 \begin{gathered}
      q_H(y)\ne1,\qquad |\widehat y|_Z+1\le X^{30000}(|\widehat x|_Z+1),\\
      r_{\mathscr E}(\widehat y)\ll r_{\mathscr E'}(\widehat x)+n K^{-10}.
 \end{gathered}
$$

The output also belongs to the perfect subgroup on the cover at the start of the level and is nontrivial in its radical quotient.

**Proof.**
Choose the probes of [tested](3_probes.md#27_compression/3_probes::lem::tested) using the original generators $Z$ of $H$. Consider the orbits of their labels under conjugation by $\Sigma^s$. For each of the two cases below we retain a set of words of $Z$-length at most $3s$ and then take the largest class in the quotient of the label group by $A_0$. The loss of log size in taking this class is zero for inner labels and otherwise $O(K e^w)$, by [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size) and [Kohl](../references.md#references::ref::Kohl). Left divide by a fixed word of the class to obtain $\mathcal A$. This makes every label inner, preserves distinctness, and uses length at most $6s$.

1. **Some orbit has log size at least $b/\lambda^2$.** Choose one actual conjugate per orbit element. These words have length at most $2s+\lceil K^{300}\rceil\le3s$. On the $D_\nu$ the weighted rank after subtracting the identity is at most $\kappa\rho/8$, since the probe has length less than $M$, the step was low and conjugation preserves rank. Use [exact](2_radius.md#27_compression/2_radius::lem::exact) and retain its output $\mathcal E$. After taking the class the stated sample size follows, and $\ell_i(y)=o(\rho_{j+1})$ on $\langle\mathcal A\rangle$.

   Use $\mathscr E'=\mathscr F$ from [refined](4_layers.md#27_compression/4_layers::lem::refined) restricted to $J$. Total weighted dimension is unchanged and all weights are at least $n^{-15j}$. The individual dimensions and module conditions follow by [modules](../26_ranks/1_actions.md#26_ranks/1_actions::lem::modules). The side algebras for $J$ are contained in the respective image algebras before the step. The first inequality of [refined](4_layers.md#27_compression/4_layers::lem::refined) gives a bound $o(\rho_{j+1})$ on the weighted sum of their maxima for every element of $J$. This gives the input. Take $\widehat x_1=\widehat x$ for the reverse argument, using [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal).

2. **Every orbit has smaller log size.** Take one word per label in $\Sigma^s$ and retain a largest fiber of the list of conjugated probe labels. Its log size is at least $b-O(b/\lambda)$, so the sample size follows again. The labels of the differences centralize all the probes' labels. Use $\mathscr E'=\mathscr D$ of [tested](3_probes.md#27_compression/3_probes::lem::tested), applied first to $\langle\mathcal A\rangle$ for the commutations and then to $J$ by restriction. Indeed the commutations with the action hold on the generators $\mathcal A$, and lifts of the probes centralize $\widehat P_{\langle\mathcal A\rangle}$ even if that group of generators is not stable, by [commute](../25_comparison/5_perfect.md#25_comparison/5_perfect::cor::commute).

   The weights satisfy the required lower bound by [trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial). Twice the total weighted dimension bounds the sum of the two side estimates on all of $J$. Hence [tested](3_probes.md#27_compression/3_probes::lem::tested) gives the input. Use [lift](4_layers.md#27_compression/4_layers::lem::lift) with $\langle\mathcal A\rangle$ to obtain $\widehat x_1$. This is valid for $\widehat x$ by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal), and its rank on the list is unchanged on restriction to $J$.

In both cases $\widehat x_1\in\widehat P_H$ has $q_H(x_1)\ne1$, length at most $DX^{-8R}$ in $Z$, and

$$
         r_{\mathscr F}(\widehat x_1)
              \ll r_{\mathscr E'}(\widehat x)+nK^{-10}.
$$

All flags giving $\mathscr F$ are invariant under $\widehat H$ and have length $O(w)<K^{2/3}$. The original spaces have dimension at most $n^2\le X^2$. Apply [return](../25_comparison/7_flags.md#25_comparison/7_flags::lem::return) to $(H,Z)$, multiply its simultaneous estimates by the original weights, and sum. The length multiplier is at most $X^{20000+3}$. The final assertion follows by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). $\blacksquare$
