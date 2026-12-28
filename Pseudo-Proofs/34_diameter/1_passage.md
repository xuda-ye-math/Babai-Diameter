---
namespace: 34_diameter/1_passage
imports:
  - ../25_comparison/1_weight.md
  - ../25_comparison/3_records.md
  - ../25_comparison/5_perfect.md
  - ../25_comparison/7_flags.md
  - ../25_comparison/8_tower.md
  - ../26_ranks/1_actions.md
  - ../26_ranks/6_charge.md
  - ../26_ranks/7_trials.md
  - ../27_compression/2_radius.md
  - ../27_compression/3_probes.md
  - ../27_compression/5_transfer.md
  - ../29_support/1_classes.md
  - ../32_progress/1_transfer.md
  - ../33_coordinates/1_coordinate.md
---

# The two volume tests

The same pair of volume comparisons serves two purposes. At a rank test it gives a restriction. Once a low step stops the rank charges, the comparisons locate a sample for the next level while keeping the probes fixed.

---

<a id="34_diameter/1_passage::def::tests"></a>`def::tests` << [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [27_compression/2_radius::def::flat](../27_compression/2_radius.md#27_compression/2_radius::def::flat)

**Definition (An ordinary test and a sampling test).**
Use the constants of [passing](../29_support/1_classes.md#29_support/1_classes::def::passing). Put $R_+=R^{A_0+2}$. In a position $(\Gamma,N)$ where the table at radius $r$ generates, set

$$
            f(w)=h(\alpha_\Gamma Y(w)),\qquad f=f(r).
$$

For an ordinary test set $\eta=1$. At a sampling test use $\Gamma=H,\ N=N_H,\ r=s r_H$ as in [flat](../27_compression/2_radius.md#27_compression/2_radius::def::flat), and set $\eta=3$. Compare

$$
                f(\eta Tr)\le2f,\qquad
                f(\eta R_+ r)\le f\exp(K^{.108}).
$$

If either comparison fails, multiply the radius by the corresponding factor, choosing one failure if both fail. In a sampling test multiply $s$ alone, keeping $r_H$ unchanged. Use the whole table at the enlarged radius. A failure of type one or two increases $\log f$ by at least $\log2$ or $K^{.108}$ respectively. This convention will be used only when $f>0$ and all radii fit in $[1,X^2]$.

---

<a id="34_diameter/1_passage::lem::passing"></a>`lem::passing` << [def::tests](#34_diameter/1_passage::def::tests), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost)

**Lemma (Consequences of passing).**
Suppose $\log n>20a$, $k>K^{.524}$, $1\le r=X^{o(1)}$ and $f\ge h e^{-4L_-}$. If both comparisons hold, the table $Y(\eta r)$ is a passing table, of log label size $f_*$ between $f$ and $2f$.

**Proof.**
All the enlarged radii are $X^{o(1)}$. Quotient representatives have the stated bounds and radical images are injective on the quotient ball by [representatives](../25_comparison/8_tower.md#25_comparison/8_tower::lem::representatives). The table at $\eta r$ generates. Monotonicity and the first comparison give the bounds on $f_*$.

By [volume](../25_comparison/8_tower.md#25_comparison/8_tower::lem::volume) at the two larger radii,

$$
 \begin{aligned}
 h\big((\alpha_\Gamma Y(\eta r))^T\big)&\le f(\eta Tr)\le2f_*,\\
 h(B_N(\eta R_+r))&\le f(\eta R_+r)+O(E)
                          \le f_*\exp(K^{.108})+O(E).
 \end{aligned}
$$

These are the two requirements of [passing](../29_support/1_classes.md#29_support/1_classes::def::passing). $\blacksquare$

---

<a id="34_diameter/1_passage::lem::restriction"></a>`lem::restriction` << [def::tests](#34_diameter/1_passage::def::tests), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [26_ranks/6_charge::def::test](../26_ranks/6_charge.md#26_ranks/6_charge::def::test), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [26_ranks/7_trials::def::reduced](../26_ranks/7_trials.md#26_ranks/7_trials::def::reduced), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position)

**Lemma (Restriction at a level).**
Use the hypotheses of [passing](#34_diameter/1_passage::lem::passing) and an input at level $j<J_*$ with its history of charges. If both ordinary comparisons pass, one can take a step with subgroup $H$ and generators $Z'$. The position on $H$ at radius $r_H=2Ur$ has log label size at least $f K^{-20}$. Either the restriction carries a charge greater than $\sigma\rho_j$ at the same level, or we have a low step with a reduction and can start sampling.

**Proof.**
Take the measured rank of [test](../26_ranks/6_charge.md#26_ranks/6_charge::def::test) based on the current history. It gives a trial by [invariant](../26_ranks/6_charge.md#26_ranks/6_charge::lem::invariant) and [trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial). The ordinary table is passing by [passing](#34_diameter/1_passage::lem::passing). Apply [progress](../33_coordinates/1_coordinate.md#33_coordinates/1_coordinate::prop::progress), then [reduce](../26_ranks/7_trials.md#26_ranks/7_trials::lem::reduce). The step has $1\in Y_N\subseteq Z'\subseteq Y^U$ and $h(\alpha_H Z')\ge f K^{-20}$. Form the new position using the old $N$ as its incoming soluble subgroup. By [representatives](../25_comparison/8_tower.md#25_comparison/8_tower::lem::representatives) its table generates $H$ and covers $\alpha_H Z'$ at radius $2Ur$.

With a charge, keep the family restricted to the new group, as allowed by [entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry) and [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). In the other case keep the low-step generators $Z'$ for the reduction, even after taking the new table. Their images have quotient displacement at most $r_H$. $\blacksquare$

---

<a id="34_diameter/1_passage::prop::change"></a>`prop::change` << [def::tests](#34_diameter/1_passage::def::tests), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [26_ranks/7_trials::def::reduced](../26_ranks/7_trials.md#26_ranks/7_trials::def::reduced), [27_compression/2_radius::def::flat](../27_compression/2_radius.md#27_compression/2_radius::def::flat), [27_compression/3_probes::def::probes](../27_compression/3_probes.md#27_compression/3_probes::def::probes), [25_comparison/7_flags::def::length](../25_comparison/7_flags.md#25_comparison/7_flags::def::length)

**Proposition (Changing the level).**
After a reduction fix the generators $Z'$ and the probes. At a sampling radius $r=sr_H$ with integer $s\ge s_0=\lceil Z^{1000(J_*+1)}\rceil$, write $b=f(r)$. Assume the hypotheses of [passing](#34_diameter/1_passage::lem::passing) for this radius. If both sampling comparisons pass, there is an input at level $j+1$ on a subgroup $J\le H$. The new generating set at radius $20sr_H$ has log label size at least $b/(4\lambda^2)$. The conclusion of [passage](../27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) holds for returning elements of $\widehat P_J$ to the family at the start of level $j$.

**Proof.**
The first comparison makes the interval flat, since $b\ge he^{-4L_-}>K^{1/2}$. The sampling probes in [tested](../27_compression/3_probes.md#27_compression/3_probes::lem::tested) use the original generators $Z'$. They remain fixed as $s$ increases. Use [passage](../27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) with the whole sampling table $Y_*=Y_H(3sr_H)$, obtaining $\mathcal A\subseteq Y_*$ with distinct $\alpha_H$ labels of log size at least $b/(2\lambda^2)$. It supplies the next family on

$$
       J=\langle Z_{\rm new}\rangle,\qquad
       Z_{\rm new}=\mathcal A^{-1}\mathcal A\cup Y_{N_H}
$$

and the claimed reverse estimate.

By [passing](#34_diameter/1_passage::lem::passing), $Y_*$ passes with log label size $b\le f_*\le2b$. Apply [retention](../32_progress/1_transfer.md#32_progress/1_transfer::lem::retention) to the sample **in this table**. We obtain

$$
     h(\alpha_J Z_{\rm new})\ge
      b/(2\lambda^2)-2b/K^{.119}-O(E)\ge b/(4\lambda^2)
$$

by [cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost). The new generators lie in $Y_*^2$, including the kernel generators. Using $N_H$ as incoming subgroup, [representatives](../25_comparison/8_tower.md#25_comparison/8_tower::lem::representatives) gives generation and label coverage already at radius $12sr_H$. Enlarging to $20sr_H$ preserves both properties. The input rank bound holds throughout $J$ and thus survives this change of generators. $\blacksquare$
