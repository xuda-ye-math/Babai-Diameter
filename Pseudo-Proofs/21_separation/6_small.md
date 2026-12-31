---
namespace: 21_separation/6_small
imports:
  - ../10_scales/1_parameters.md
  - ../12_states/1_state.md
  - ../13_charges/6_decreases.md
  - ../17_packing/4_small.md
  - ../19_paths/5_setting.md
  - 2_large.md
  - 4_smoothing.md
  - 5_order.md
---

# The transition for small intersections

---

<a id="21_separation/6_small::prop::small_step"></a>`prop::small_step` << [21_separation/4_smoothing::as::small](4_smoothing.md#21_separation/4_smoothing::as::small), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready)

**Proposition (Keeping the same table for the power family).**
In the small intersection range there is a transition by one full inverse image with a loss parameter and

$$
                r'=rR^{.003},\qquad \delta'\le\delta .
$$

More precisely, one can take $\beta=\log k$ for $k$ in [label](5_order.md#21_separation/5_order::lem::label) and keep $b'\gg f/k$.

**Proof.**
Take $\sigma$ from [common](4_smoothing.md#21_separation/4_smoothing::lem::common) and $x,k,T$ from [label](5_order.md#21_separation/5_order::lem::label). In the setting of [window](2_large.md#21_separation/2_large::lem::window) this same state satisfies

$$
       \sigma\preceq C R^{200}\Pi/f,\qquad
       |\operatorname{tr}(\sigma U_z)|\le3W^{-1000}\le W^{-40}
                                   \quad(1\ne z\in D_{R^{.01}}).
$$

Since $T\subseteq D_{W^9}\subseteq D_{R^{.003}}$, [small_loss](../17_packing/4_small.md#17_packing/4_small::prop::small_loss) gives

$$
          h(\rho_{\langle T\rangle}(T))\ge h(T)-o(f/W)\gg f/k
$$

by $h(T)\gg f/k$ and $k\le W$. The symmetric table $T$ contains $1$ and $x\in D_2$ has length at most $2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Apply [centralizer](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer) at $R^{.003}$. This gives the state, strict witness and size bound, hence $\log^+(b/b')=O(1+\log k)$.

Apply [rescale](../13_charges/6_decreases.md#13_charges/6_decreases::lem::rescale) to $D_t$ between $W^9$ and $W^{300}$. We have $1/\eta\ll k\le W=P^{o(1)}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), so $k\to\infty$. With $w_H=10\log k$,

$$
   10 k W^9 w_H^6\le W^{300},\qquad
   w_H^2+w_H\Gamma(W^{300})\le100\ell^2+10\ell\eta f=o(f)
$$

by [small](4_smoothing.md#21_separation/4_smoothing::as::small) and $f\ge b_*$ from [large](../19_paths/5_setting.md#19_paths/5_setting::as::large). By [common](4_smoothing.md#21_separation/4_smoothing::lem::common) the upper ball has log size $f+o(f)$ and lies in $D_{R^{.001}}$, so [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) supplies short representatives. Finally $\operatorname{ord}x\ge k$, so the first $k$ powers starting at $1$ are distinct and centralize the actual table $T$. This verifies [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). $\blacksquare$
