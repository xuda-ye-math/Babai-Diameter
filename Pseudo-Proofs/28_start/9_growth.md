---
namespace: 28_start/9_growth
imports:
  - 1_data.md
  - 2_chains.md
  - 8_tests.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../25_comparison/1_weight.md
---

# The starting volume

A transfer may return to the low range. Counting all transfers by a single chain allows the growth tests to be repeated regardless of the current range.

---

<a id="28_start/9_growth::prop::initial"></a>`prop::initial` << [28_start/1_data::def::setup](1_data.md#28_start/1_data::def::setup), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Proposition (Polynomial starting radius).**
There is an absolute integer $C$ such that for every sufficiently large integer $X$, every nonabelian finite simple group $G$ of log order at most $X$ and every symmetric generating set $S$ containing $1$,

$$
            \Delta(G,S)\le X^C
          \qquad\text{or}\qquad
            \log h(S^{X^C})\ge(\log X)^{.525}.
$$

**Proof.**
Choose $C$ as in [setup](1_data.md#28_start/1_data::def::setup) and assume [failure](1_data.md#28_start/1_data::as::failure). Start at $(G,S)$ with $f=h(S)$ since $G$ is large by [parent](1_data.md#28_start/1_data::lem::parent) and its inner action is faithful. Apply the tests in [trial](1_data.md#28_start/1_data::def::trial).

* If a test fails, replace $Y$ by the tested power, leaving $H$ and the action unchanged. The respective multipliers of $f$ exceed $2$ and $\exp(K^{.085})$.
* If both tests pass, use [transfer](8_tests.md#28_start/8_tests::lem::transfer) and replace the pair by the transferred pair.

Count the two types of failure by $g_1,g_2$ and the transfers by $m$. The product of the length multipliers bounds the $S$-length of every current letter. In any prefix with product at most $X$, part 2 of [chains](2_chains.md#28_start/2_chains::lem::chains) gives $m=O(K^{.525})$. Since $f\le h(S^{X^C})$ we have

$$
 \log h(S)+g_1\log2+g_2K^{.085}-3m\log K
                    \le\log f\le K^{.525}.
$$

Here $|S|\ge3$, so $\log h(S)>0$. Thus $g_1=O(K^{.525}\log K)$ and $g_2=O(K^{.440}\log K)$. Even including one further step the logarithm of the product is at most

$$
 \begin{aligned}
   &(m+1)\log e(.24)+(g_1+1)\log U+(g_2+1)C_R\log M\\
   &\hspace{3em}=O\big((K^{.765}+K^{.999}+K^{.970})\log K\big)=o(K).
 \end{aligned}
$$

Hence there is no first step taking the product beyond $X$. All pairs remain current pairs and every step preserves $f>0$. The estimates are uniform since a sequence of failing pairs at arbitrarily large $X$ would contradict the preceding local lemmas on that sequence. Every step admits a successor, contrary to the bounds on the three counts. $\blacksquare$

---

<a id="28_start/9_growth::cor::volume"></a>`cor::volume` << [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Corollary (Initial range at the extremum).**
For a violating extremal pair,

$$
                   K^{.524}< k\le\log Z=o(K).
$$

**Proof.**
Return to the scales of [scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales). By [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size) and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison), $\Delta(P,S)$ exceeds every fixed power of $X$. The group has log order at most $Z\le X$. Therefore [initial](#28_start/9_growth::prop::initial) and part 3 of [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) give

$$
        K^{.525}\le\log h(S^{X^C})
                  \le\log H(X^C)\le k+CL .
$$

Since $L=K^{.5004}$ we obtain the lower bound. The upper bound follows from $h(S)\le Z$. $\blacksquare$
