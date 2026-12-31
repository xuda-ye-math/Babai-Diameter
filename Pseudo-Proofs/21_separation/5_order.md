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

**Lemma (Order distribution in the initial ball).**
For independent uniform $a,b_1\in D_1$ we have, for an absolute $c>0$,

$$
 \Pr(\operatorname{ord}(a^{-1}b_1)=t)\le e^{-c f/t}
                                \qquad(2\le t\le W).
$$

**Proof.**
Use [extraction](../14_orders/2_pair.md#14_orders/2_pair::lem::extraction) with $V_t=D_t$, $K=W$, the exact action $U$, $E=\Pi$ and $\sigma$ from [common](4_smoothing.md#21_separation/4_smoothing::lem::common). By [compression](1_states.md#21_separation/1_states::lem::compression) and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack),

$$
      d\log W\ll f/j=o(f),\qquad
      \log(2d\|\sigma\|)\le\log(2d)=O(W)
$$

since $f\le h(Q)<Y$. On $D_{W^{300}}$ the leakage is $O(R^{-149})=o(W^{-1000})$ and the nonidentity coefficients are at most $3W^{-1000}$. We obtain a projection of rank $r_0\le d$ and a state satisfying the bounds of [pair](../14_orders/2_pair.md#14_orders/2_pair::prop::pair), since $W r_0\le W^2 r_0$. The ball hypotheses hold as well. Indeed $f\ge b_*\gg W^{12}$ by [large](../19_paths/5_setting.md#19_paths/5_setting::as::large), $h(D_2)=f+o(f)$ by [common](4_smoothing.md#21_separation/4_smoothing::lem::common) and $\Gamma(W^2)\le\Gamma_{.04}<\eta f=o(f)$ by [small](4_smoothing.md#21_separation/4_smoothing::as::small). This gives the claim. $\blacksquare$

---

<a id="21_separation/5_order::lem::label"></a>`lem::label` << [21_separation/4_smoothing::as::small](4_smoothing.md#21_separation/4_smoothing::as::small), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready)

**Lemma (The same difference supplies a table and powers).**
There is $1\ne x\in D_2$ such that for

$$
          k=\min(W,\operatorname{ord}x),\qquad
          T=C_Q(x)\cap D_{W^9}
$$

we have $h(T)\gg f/k$ and $k\gg1/\eta$.

**Proof.**
To select the difference, use the auxiliary model of [amplification](../11_residuals/2_quotients.md#11_residuals/2_quotients::cor::amplification) on $D_{W^{22}}\subseteq D_{R^{.001}}$. This is possible by [common](4_smoothing.md#21_separation/4_smoothing::lem::common) and [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives), which give representatives of original length at most $2P^5$. For its dimension $d_1$ we have $w_1=\log(2d_1)=O(W)$, and $w_1\to\infty$ since [matrix_packing](../1_foundations/1_notation.md#1_foundations/1_notation::lem::matrix_packing) with $B=D_1$ and $\alpha=1$ gives $f\ll d_1^2$. Its absolute trace gap is at least $1/2$ and its normalized Hilbert–Schmidt error is bounded by the operator error $P^{-10000}<e^{-100w_1}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack).

Apply [retained](../14_orders/4_retained.md#14_orders/4_retained::prop::retained) to $V_t=D_t$ with $F=f$. We have $W^2=o(f)$, the volume bound from [common](4_smoothing.md#21_separation/4_smoothing::lem::common) and the difference probabilities from [probabilities](#21_separation/5_order::lem::probabilities). This gives a single retained $x$ with $h(T)\gg f/k$. Since $D_{W^9}\subseteq D_{R^{.04}}$, we have $h(T)\le\Gamma_{.04}<\eta f$ by [small](4_smoothing.md#21_separation/4_smoothing::as::small), proving the lower bound on $k$. $\blacksquare$
