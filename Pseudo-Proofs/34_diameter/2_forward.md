---
namespace: 34_diameter/2_forward
imports:
  - 1_passage.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/8_tower.md
  - ../26_ranks/1_actions.md
  - ../26_ranks/4_history.md
  - ../26_ranks/6_charge.md
  - ../27_compression/2_radius.md
  - ../28_start/9_growth.md
  - ../33_coordinates/2_small.md
---

# Reaching the final level

---

<a id="34_diameter/2_forward::def::procedure"></a>`def::procedure` << [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [26_ranks/4_history::def::history](../26_ranks/4_history.md#26_ranks/4_history::def::history), [26_ranks/6_charge::def::test](../26_ranks/6_charge.md#26_ranks/6_charge::def::test), [27_compression/2_radius::def::flat](../27_compression/2_radius.md#27_compression/2_radius::def::flat), [34_diameter/1_passage::def::tests](1_passage.md#34_diameter/1_passage::def::tests), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Definition (Iteration).**
Assume $\log n>20a$ and $k>K^{.524}$. Start at $\Gamma=P$, $N=1$ and radius $2$ with the natural module and weight one as in [entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry). Stop upon reaching level $J_*$. At any earlier level use the following rules.

* At an ordinary position, perform the comparisons in [tests](1_passage.md#34_diameter/1_passage::def::tests). On failure increase the radius there. On success take the restriction in [restriction](1_passage.md#34_diameter/1_passage::lem::restriction), using the current deterministic test. If charged, add the witness to the history, restrict the family and continue at radius $r_H$ in $H$.
* On a reduction, keep $Z'$, the test and its probes fixed. Go directly to sampling at $s=s_0$ and radius $sr_H$. On failure use the indicated larger $s$ for the same kernel. On success use [change](1_passage.md#34_diameter/1_passage::prop::change). Start the next level at radius $20sr_H$ with its new family and empty history.

The current volume parameter $f_{\rm cur}$ is the log label size of the standard table at the current radius, so it equals $b$ during sampling. Include both kinds of tests when counting failures of the first and second comparison, denoted by $g_1,g_2$.

---

<a id="34_diameter/2_forward::lem::prefix"></a>`lem::prefix` << [def::procedure](#34_diameter/2_forward::def::procedure), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [26_ranks/4_history::def::history](../26_ranks/4_history.md#26_ranks/4_history::def::history)

**Lemma (Cost of every prefix).**
Every completed prefix for which the local estimates have applied satisfies

$$
 k+g_1\log 2+g_2 K^{.108}-O_t(K^{.5001004}\log K)
                       \le\log f_{\rm cur}\le k+25L.
$$

Including all comparisons and the next possible update, the logarithm of the largest required quotient radius is

$$
       O_t\big(\log Z+K^{.9994}+K^{.9124}\big)=o(K/\sqrt\ell).
$$

**Proof.**
The initial table contains $S$ by [representatives](../25_comparison/8_tower.md#25_comparison/8_tower::lem::representatives), so $f_{\rm cur}\ge h$ there. At any subsequent position the actual table lies in $V_{X^{25}}$, whence $f_{\rm cur}\le H(X^{25})\le h e^{25L}$ by [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison).

Each charged restriction has a witness as in [history](../26_ranks/4_history.md#26_ranks/4_history::def::history), with measured rank above $\sigma\rho_j$. Enlarging the radius leaves the parent subgroup and both algebras unchanged. Thus [sum](../26_ranks/6_charge.md#26_ranks/6_charge::prop::sum) bounds the number of charged restrictions at a level by $O_t(K^{.5001004})$, uniformly for all prefixes. There are at most $J_*$ further restrictions giving reductions, and at most $J_*$ changes of level.

Every restriction loses at most $20\log K$ from the log of the volume parameter by [restriction](1_passage.md#34_diameter/1_passage::lem::restriction). Starting the sample at $s_0$ can only increase that parameter. A successful sample costs at most an additional $\log(4\lambda^2)$ by [change](1_passage.md#34_diameter/1_passage::prop::change). Summing with the failure gains proves the first display. In particular,

$$
          \log f_{\rm cur}\ge k-o(L_-),\qquad
          g_1\log2+g_2K^{.108}\le26L
$$

for sufficiently large $Z$, since $.5001004<.50025<.5004$.

The radii increase by at most $3T$ and $3R_+$ on failures, by $2U$ per restriction, and by $s_0$ and $20$ at entry to and exit from sampling. Include one extra factor of every kind for the next operation. Since $J_*$ is fixed, $\log s_0=O_t(\log Z)$ and $\log(2U)=O(K^{.499})$, the logarithm in question is bounded by a constant times

$$
   \log Z+(1+L+K^{.5001004})K^{.499}
                   +(1+L K^{-.108})K^{.52}.
$$

The two sums of exponents are bounded by $.5004+.499=.9994$ and $.5004-.108+.52=.9124$. This proves the claim by [weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight). $\blacksquare$

---

<a id="34_diameter/2_forward::prop::forward"></a>`prop::forward` << [def::procedure](#34_diameter/2_forward::def::procedure), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position)

**Proposition (Forward iteration).**
On the extremal sequence the iteration reaches an input at level $J_*$. There and at the start of each earlier level the generating set is a standard table of radius $X^{o(1)}$, and its log label size is at least $h e^{-4L_-}$. Every change of level comes with the return assertion of [change](1_passage.md#34_diameter/1_passage::prop::change).

**Proof.**
By [volume](../28_start/9_growth.md#28_start/9_growth::cor::volume) and [small](../33_coordinates/2_small.md#33_coordinates/2_small::prop::small) we may assume the two initial inequalities. The action of $P$ on itself by conjugation is faithful. Thus $Y(2)$ generates and has log label size at least $h$. The natural family is an input by [entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry).

For any completed prefix, [prefix](#34_diameter/2_forward::lem::prefix) gives $f_{\rm cur}\ge h e^{-o(L_-)}$ and puts all radii needed for the next step in $[1,X^{o(1)}]$. Enlarging a table preserves generation. On restriction or change the new table generates by [representatives](../25_comparison/8_tower.md#25_comparison/8_tower::lem::representatives), using the generators constructed before applying the volume bounds at the new position. Thus the next tests and the indicated operation on success are justified, including the lower bound for the next log label size by the same prefix estimate. In particular the sample and its parent table satisfy the hypotheses of [change](1_passage.md#34_diameter/1_passage::prop::change) whenever that operation is used.

These estimates apply uniformly to the iteration. Otherwise choose one first invalid operation for each member of a subsequence. The bounds of [prefix](#34_diameter/2_forward::lem::prefix) on the preceding prefixes put those operations within the asymptotic hypotheses of the local results, a contradiction. Finally for each sufficiently large $Z$ the prefix bounds limit the number of failures of either kind and the number of charges. There is at most one reduction at each of the $J_*$ nonterminal levels. Every nonterminal position therefore has a successor, and the iteration must terminate. $\blacksquare$
