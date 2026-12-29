---
namespace: 33_coordinates/2_small
imports:
  - ../1_foundations/3_classical.md
  - ../3_support/1_subspaces.md
  - ../3_support/2_counting.md
  - ../12_coordinates/1_modules.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/3_records.md
  - ../29_support/1_classes.md
  - ../30_models/9_cosets.md
  - ../31_screen/1_obstruction.md
---

# The case of small natural dimension

---

<a id="33_coordinates/2_small::prop::small"></a>`prop::small` << [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing)

**Proposition (Excluding small natural dimension).**
An extremal sequence with $k>K^{.524}$ must have $\log n>20a$ eventually.

**Proof.**
Pass to a subsequence with $\log n\le20a$. Use the original letters $Y=S$ and the identity action on $P$, with $N=1$ and $f=h$. This table passes by [classes](../29_support/1_classes.md#29_support/1_classes::lem::classes). Indeed, [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) bounds the increase in the log of the log size up to radius $r$ by $L\log(r)/K$. At $r=T$ this is $O(K^{-.0006})$, and at $r=R^{A_0+2}$ it is $O(K^{.0204})=o(K^{.108})$. There is only one source, giving an active representative of a retained block. Its action is faithful, and we identify it with $P$.

**Large support.** Put $s=e(.46)$ and $\delta=2^{-32}$. If $p(x)\ge\delta n$, take any nonempty subset $C$ of $C_P(x)\cap S^{s^5}$ and put $H=\langle C\rangle$. The alphabet $C\cup C^{-1}\cup\{1\}$ lies in the mother ball of radius $X$, since $s^5=X^{o(1)}$. Each large socle factor of $H$ modulo its radical has dimension at most $(1-\delta)n$ by [central_dimension](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::central_dimension). By [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) any such factor meeting the relative density condition has diameter at most $D_1$. The large diameter alternative of [record](../25_comparison/3_records.md#25_comparison/3_records::lem::record) is therefore impossible. This gives

$$
       h(q_H C)=O(E)=o(h/K^2),\qquad
       h(C)\le h(q_H C)+h/K^{.119}<h/K^{.116}.
$$

The second estimate uses [cosets](../30_models/9_cosets.md#30_models/9_cosets::thm::cosets) on each radical fiber, since $s^5<e(.492)$. The error estimate follows from [cost](../29_support/1_classes.md#29_support/1_classes::lem::cost).

**Amplifying a small support.** Suppose $S^{s^2}$ contains some $1\ne y$ with $p(y)\le\delta n$. In the notation of [natural](../3_support/1_subspaces.md#3_support/1_subspaces::as::natural) the walk length is $t_0=40(2n^2+1)n^2$. We have $n(1+2t_0)<s$ because $\log n\le20K^{.20}$. Apply [amplify](../3_support/1_subspaces.md#3_support/1_subspaces::lem::amplify) with alphabet $S^{s^2}$ to obtain an $x\in S^{s^3}$ with

$$
                         \delta n<p(x)\le2\delta n .
$$

For $g\in S^{s^3}$ the commutator $[x,g]$ lies in $S^{4s^3}$ and has support at most $2p(x)<2^{-16}n$ by [support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support). Apply [count](../3_support/2_counting.md#3_support/2_counting::thm::count) with the original alphabet $S$ and then [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison). The resulting bound is

$$
 \begin{aligned}
    h(\{[x,g]:g\in S^{s^3}\})
       &\le2+\tfrac34 h(S^{12s^3+6t_0})\\
       &\le2+\tfrac34 h\exp(O(K^{-.0396}))
        =(\tfrac34+o(1))h .
 \end{aligned}
$$

A largest fiber has log size at least $h/5$ because $S^{s^3}$ contains $S$. Its left differences centralize $x$ and have length at most $2s^3\le s^5$, contradicting the large support estimate.

**Applying the two moments.** Now every nonidentity element of $S^{s^2}$ has large support. Set $V'_b=S^{\lfloor b\rfloor}$, so $V'_b\subseteq\Omega_1^{\lfloor b\rfloor}$ by [classes](../29_support/1_classes.md#29_support/1_classes::def::classes). With $z=1$ and $q'=s$ we have $h(V'_b)\sim h$ uniformly for $1\le b\le e(.4)$, by the same growth bound. The large support estimates hold for all the required centralizer intersections. This contradicts [obstruction](../31_screen/1_obstruction.md#31_screen/1_obstruction::lem::obstruction). $\blacksquare$
