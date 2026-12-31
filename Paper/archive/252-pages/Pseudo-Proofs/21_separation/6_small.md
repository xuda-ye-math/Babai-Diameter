---
namespace: 21_separation/6_small
imports:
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
Take $u,V_z,F,\sigma$ from [common](4_smoothing.md#21_separation/4_smoothing::lem::common) and $x,k,T$ from [label](5_order.md#21_separation/5_order::lem::label). Use the original projection in [window](2_large.md#21_separation/2_large::lem::window). The very same $\sigma$ satisfies

$$
       \sigma\preceq C R^{200}\Pi/f,\qquad
       |\operatorname{tr}(\sigma U_z)|\le3e^{-w}\le W^{-40}
                                   \quad(1\ne z\in D_{R^{.01}})
$$

by $\nu=fR^{-200}$ and $w/\ell\to\infty$. Also $T\subseteq V_{W^9}\subseteq D_{R^{.003}}$. Thus [small_loss](../17_packing/4_small.md#17_packing/4_small::prop::small_loss) gives

$$
          h(\rho_{\langle T\rangle}(T))\ge h(T)-o(f/W)\gg f/k
$$

since $h(T)\gg F/k$, $F\ge f$ and $k\le W$. The element $x\in V_2$ has original length at most $2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Use [centralizer](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer) with $t=R^{.003}$. This gives the state, strict witness and size bound, hence $\log^+(b/b')=O(1+\log k)$.

Apply [rescale](../13_charges/6_decreases.md#13_charges/6_decreases::lem::rescale) to $V_z$ with lower radius $W^9$ and upper radius $W^{300}$. Indeed $k\gg1/\eta\to\infty$ and $k\le W=P^{o(1)}$, and for $w_H=10\log k$,

$$
                  10 k W^9 w_H^6\le W^{300}.
$$

The upper ball is contained in $D_{R^{.001}}$ and so has short representatives by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Its log size differs from that of the lower ball by $o(F)$ by [common](4_smoothing.md#21_separation/4_smoothing::lem::common). The maximum log size of a centralizer intersection in the upper ball, allowing every nonidentity element of that ball as a test, is at most $\Gamma_{.04}$. Thus

$$
         w_H^2+w_H\Gamma_{.04}
              \le100\ell^2+10\ell\eta f=o(F).
$$

Here $\ell\eta=1/\sqrt j$ and $f\ge b_*$ by [small](4_smoothing.md#21_separation/4_smoothing::as::small) and [large](../19_paths/5_setting.md#19_paths/5_setting::as::large). This provides the family for the actual $T$ and verifies [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). $\blacksquare$
