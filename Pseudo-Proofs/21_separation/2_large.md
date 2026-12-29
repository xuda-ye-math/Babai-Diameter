---
namespace: 21_separation/2_large
imports:
  - ../1_foundations/1_notation.md
  - ../10_scales/1_parameters.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
  - ../13_charges/6_decreases.md
  - ../17_packing/3_bounds.md
  - ../19_paths/5_setting.md
  - 1_states.md
---

# Centralizer tables after projection

The two displacement estimates give different bounds on the loss in the projection of a table. We first use the larger ball. In the other range a uniform estimate over an interval of radii lets us choose a radius, fix a maximizing element and then test its order.

---

<a id="21_separation/2_large::lem::window"></a>`lem::window` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [17_packing/3_bounds::as::window](../17_packing/3_bounds.md#17_packing/3_bounds::as::window)

**Lemma (The projection for packing).**
For a separating segment as in [separated](1_states.md#21_separation/1_states::as::separated), the original projection $\Pi$ of that segment and the exact action satisfy [window](../17_packing/3_bounds.md#17_packing/3_bounds::as::window).

**Proof.**
The query bound, $f\ge b_*$ and both growth bounds hold by [large](../19_paths/5_setting.md#19_paths/5_setting::as::large). By [compression](1_states.md#21_separation/1_states::lem::compression),

$$
    1\le d\ll\frac f{j\ell},\qquad
    \|\Pi U_g-U_g\Pi\|_2\le R^{-249}\sqrt f
                      \quad(g\in D_{R^{.1}}\subseteq D_R).
$$

In particular the commutator bound applies on the entire required domain. $\blacksquare$

---

<a id="21_separation/2_large::prop::large"></a>`prop::large` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections), [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost)

**Proposition (A large centralizer intersection).**
Suppose $\Gamma_{.08}\ge .1 f$. Choose $1\ne y\in D_{R^{.08}}$ attaining this maximum. With

$$
     T=C_Q(y)\cap D_{R^{.08}},\qquad L=\langle T\rangle,
$$

there is a transition to a state on $H'=H_L$ with strict witness $y$ at $H$ and

$$
       A'=\rho_L(T),\qquad b'\ge .05 f,\qquad
       r'=rR^{.08},\qquad \delta'\le\delta .
$$

These transitions have loss parameter $\beta=0$.

**Proof.**
The maximum is attained since $Q$ is finite and $\Gamma_{.08}>0$. Take the matrix state $\omega$ of [weak](1_states.md#21_separation/1_states::lem::weak). Its admissibility means $\omega\preceq R^{200}\Pi/f$. Its displacement is at least $W^{-2}$ on $D_{R^{.1}}\setminus\{1\}$. Together with [window](#21_separation/2_large::lem::window), these are the hypotheses of part 1 of [separated_loss](../17_packing/3_bounds.md#17_packing/3_bounds::prop::separated_loss). Applied to the nonempty table $T$ this gives

$$
       h(\rho_L(T))\ge h(T)-o(f)=\Gamma_{.08}-o(f)\ge .05 f
$$

eventually. The table is symmetric and contains the identity by the definition of [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls). We have $R^{.08}<U_*$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), so $|y|\le2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Now [centralizer](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer) gives the transition and witness. Since $b=f$, the logarithmic loss $\log^+(b/b')$ is at most $\log20$, as required in [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). $\blacksquare$

---

<a id="21_separation/2_large::lem::retention"></a>`lem::retention` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage)

**Lemma (Projection at intermediate radii).**
Suppose $\Gamma_{.08}<.1 f$. Uniformly for nonempty $T\subseteq D_{R^{.041}}$ and $L=\langle T\rangle$,

$$
                 h(\rho_L(T))\ge h(T)-o(\eta f).
$$

If $\Gamma_{.04}\ge\eta f$ and $R^{.04}\le u\le R^{.041}$, then for any $1\ne y\in D_u$ attaining $\Gamma(u)$ the table $T=C_Q(y)\cap D_u$ satisfies $h(\rho_L(T))\ge\Gamma(u)/2$.

**Proof.**
The state $\omega_0$ of [strong](1_states.md#21_separation/1_states::lem::strong) satisfies $\omega_0\preceq R^{200}\Pi/f$ and its displacement is at least $1/8$ on $D_{R^{.05}}\setminus\{1\}$. Thus [window](#21_separation/2_large::lem::window) and part 2 of [separated_loss](../17_packing/3_bounds.md#17_packing/3_bounds::prop::separated_loss) give the uniform bound, with $\eta f=f/(\ell\sqrt j)$. For the indicated centralizer table,

$$
         h(T)=\Gamma(u)\ge\Gamma_{.04}\ge\eta f
$$

by [intersections](1_states.md#21_separation/1_states::def::intersections). Hence the loss is at most $h(T)/2$ for all sufficiently large indices. $\blacksquare$
