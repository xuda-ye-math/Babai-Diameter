---
namespace: 21_separation/5_order
imports:
  - ../1_foundations/1_notation.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - ../14_orders/2_pair.md
  - ../14_orders/4_retained.md
  - ../19_paths/5_setting.md
  - 1_states.md
  - 4_smoothing.md
---

# A centralizer with the required order bound

---

<a id="21_separation/5_order::lem::probabilities"></a>`lem::probabilities` << [21_separation/4_smoothing::as::small](4_smoothing.md#21_separation/4_smoothing::as::small), [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Lemma (Order distribution in the common interval).**
Take the ball and state of [common](4_smoothing.md#21_separation/4_smoothing::lem::common). For independent uniform $a,b_1\in V_1$ we have, for an absolute $c>0$,

$$
 \Pr(\operatorname{ord}(a^{-1}b_1)=t)\le e^{-c F/t}
                                \qquad(2\le t\le W).
$$

**Proof.**
Use [pair](../14_orders/2_pair.md#14_orders/2_pair::prop::pair) with $K=W$, the true representation $U$, $E=\Pi$ and the given $\sigma$. We verify its conditions for $\tau=2$. By [large](../19_paths/5_setting.md#19_paths/5_setting::as::large) and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), $F\ge f\ge b_*$ exceeds every fixed power of $W$ eventually. The volume increment is $o(F)$ by [common](4_smoothing.md#21_separation/4_smoothing::lem::common). Since $V_{W^{300}}\subseteq D_{R^{.001}}$, all centralizer intersections in that ball for its nonidentity elements have log size at most $\eta f=o(F)$ by [small](4_smoothing.md#21_separation/4_smoothing::as::small).

By [compression](1_states.md#21_separation/1_states::lem::compression), $d\ll f/(j\ell)$, so $d\log W=o(F)$ and $\log(2d)=O(W)$ by $f\le h(Q)<Y$. The bound on $\log(2d\|\sigma\|)$ follows from $\|\sigma\|\le1$. On the whole ball the leakage is $O(R^{-149})=o(W^{-1000})$ and the nonidentity coefficients are at most $3e^{-w}=o(W^{-60})$ by [common](4_smoothing.md#21_separation/4_smoothing::lem::common) and $w/\ell=j^{1/4}\to\infty$. This proves the stated estimate. $\blacksquare$

---

<a id="21_separation/5_order::lem::label"></a>`lem::label` << [21_separation/4_smoothing::as::small](4_smoothing.md#21_separation/4_smoothing::as::small), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready)

**Lemma (The same difference supplies a table and powers).**
For $V_z,F$ from [common](4_smoothing.md#21_separation/4_smoothing::lem::common) there is $1\ne x\in V_2$ such that for

$$
          k=\min(W,\operatorname{ord}x),\qquad
          T=C_Q(x)\cap V_{W^9}
$$

we have $h(T)\gg F/k$ and $k\gg1/\eta$.

**Proof.**
Here we use a second model to select a difference. The ball $V_{W^{22}}\subseteq D_{R^{.001}}$ has representatives of original length at most $2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Restrict the model of [amplification](../11_residuals/2_quotients.md#11_residuals/2_quotients::cor::amplification) to this ball and let its dimension be $d_1$. Then $w_1=\log(2d_1)=O(W)$ and the operator error $P^{-10000}$ is less than $e^{-100w_1}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). This gives the same bound on the normalized Hilbert–Schmidt error. The absolute trace gap is at least $1/2$. By [matrix_packing](../1_foundations/1_notation.md#1_foundations/1_notation::lem::matrix_packing) with $B=V_1$ and $\alpha=1$ we have $F\ll d_1^2$. Thus $w_1\to\infty$.

All the remaining volume and size hypotheses of [retained](../14_orders/4_retained.md#14_orders/4_retained::prop::retained) follow from [common](4_smoothing.md#21_separation/4_smoothing::lem::common) and $F\ge f\ge b_*$. Its last assertion, with the probabilities from [probabilities](#21_separation/5_order::lem::probabilities), gives a single retained $x$ with $h(T)\gg F/k$. Here $\lceil W^9\rceil=W^9$. As $V_{W^9}\subseteq D_{R^{.04}}$, we have $h(T)\le\Gamma_{.04}<\eta f\le\eta F$ by [small](4_smoothing.md#21_separation/4_smoothing::as::small). This forces $k\gg1/\eta$. $\blacksquare$
