---
namespace: 21_separation/3_plateau
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../10_scales/1_parameters.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
  - ../13_charges/6_decreases.md
  - ../14_orders/1_Gaussian.md
  - ../14_orders/2_pair.md
  - ../14_orders/3_single.md
  - ../19_paths/5_setting.md
  - 1_states.md
  - 2_large.md
---

# The order of a centralizer test

We select the table at the lower endpoint of one interval of displacement radii. The upper endpoint controls the distribution of orders and supplies short representatives for the powers.

---

<a id="21_separation/3_plateau::lem::plateau"></a>`lem::plateau` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections)

**Lemma (A common interval at intermediate radii).**
Suppose $\Gamma_{.08}<.1 f$ and $\Gamma_{.04}\ge\eta f$. With $z=1/\eta=\ell\sqrt j$, there are endpoints $u,u_+$ as in [centralizer_interval](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval) for $V_t=D_t$, $a=R^{.04}$ and $h_0=f$. In particular

$$
 \begin{gathered}
     R^{.04}\le u<u_+=u z^{100}\le R^{.041},\qquad
     f/z\le g=\Gamma(u)<.1f,\\
     \Gamma(u_+)\le2g,\qquad h(D_{u_+})-h(D_u)\le f/\sqrt z .
 \end{gathered}
$$

**Proof.**
By [scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales) and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), $z\to\infty$, $z^2=o(b_*)$, $\log z=o(\log P)$ and $100\lceil2\sqrt z\rceil\log z=o(\log R)$. The entire grid lies below $R^{.041}$ and the increasing balls of [displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement) have log sizes between $f\ge b_*$ and $1.001f$ there by [large](../19_paths/5_setting.md#19_paths/5_setting::as::large). Apply part 1 of [centralizer_interval](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval) and use monotonicity in [intersections](1_states.md#21_separation/1_states::def::intersections) for the bounds on $g$. $\blacksquare$

---

<a id="21_separation/3_plateau::lem::order"></a>`lem::order` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Order of the chosen test).**
Take $z,u,u_+,g$ from [plateau](#21_separation/3_plateau::lem::plateau) and any $1\ne y\in D_u$ attaining $g$. Along every subsequence with $\beta=\log(2f/g)\to\infty$ we have

$$
   \operatorname{ord}y>k,\qquad k=\lfloor e^{\beta/10^5}\rfloor
$$

eventually.

**Proof.**

1. **A state on the separating segment.** Put $w_0=2000\log k$. By part 2 of [centralizer_interval](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval), $k\to\infty$, $k\ll z^{1/10^5}$, $k^{12}=o(f)$ and

   $$
     4uk^{300}w_0^6\le u_+,\qquad
     h(D_{u_+})-h(D_u)+\Gamma(u_+)=o(f/k).
   $$

   Hence $w_0=o(\log R)$, $w_0^2=o(f)$ and $w_0\Gamma(uw_0^6)=o(f)$. Apply [coefficients](1_states.md#21_separation/1_states::lem::coefficients) at $t=u$ with this width. The resulting state $\sigma$ on $\Pi$ has norm $\ll R^{200}/f$, nonidentity coefficients bounded by $3k^{-2000}$ on $D_{R^{.05}}$ and leakage $\ll R^{-149}$ on $D_R$.

2. **A projection in a direct sum.** Use the entropy estimate [plateau](../14_orders/1_Gaussian.md#14_orders/1_Gaussian::lem::plateau) on $D_t$ with $E=\Pi$ and

   $$
        a=4uk^2,\qquad J_1=\lceil z^4\rceil,\qquad
        L=R^{201},\qquad \epsilon=R^{-148}.
   $$

   Indeed $(2J_1+1)a\le u z^{100}=u_+$ and $d\|\sigma\|\le L$ by [compression](1_states.md#21_separation/1_states::lem::compression). Since $\log R\sim j\ell\le z^2$ and $R$ exceeds every fixed power of $z$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack),

   $$
        \frac{\log L}{J_1}+\epsilon\log(2L/\epsilon)
           \ll z^{-2}=o(k^{-800}).
   $$

   We obtain a state $\omega$ of rank at most $d$ with $\|\sqrt\omega U_x-U_x\sqrt\omega\|_2\ll k^{-400}$ on $D_a$ and nonidentity coefficients at most $3k^{-2000}+4\epsilon$ there. Apply [copies](../14_orders/3_single.md#14_orders/3_single::lem::copies) with $N=\lceil d k^{600}\rceil$ to obtain $P_0$ of rank $r_0\in[N-d,N]$ in $\widehat U=U^{\oplus N}$. Set $\rho=P_0/r_0$. On $D_a$ we have

   $$
     \begin{aligned}
       \|P_0\widehat U_x-\widehat U_xP_0\|_2^2&\ll d+Nk^{-400}\ll r_0 k^{-400},\\
       |\operatorname{tr}(\rho\widehat U_x)|&\le3k^{-2000}+4\epsilon+2d/N
                                          \ll k^{-600}\quad(x\ne1).
     \end{aligned}
   $$

   Also $d\ll f/(j\ell)$, so $r_0\log k/f\ll z^{.006}\log z/(j\ell)=o(1)$.

3. **Comparing the two order bounds.** Use [pair](../14_orders/2_pair.md#14_orders/2_pair::prop::pair) with $V_t=D_{4ut}$, $F=h(D_{4u})\asymp f$ and $K=k$. Indeed $V_{k^2}=D_a$, so step 1 gives $h(V_2)-F=o(F)$ and $\Gamma(a)=o(F)$, while step 2 supplies the projection and state. Finally

   $$
      2(F-h(D_u))+h(C_Q(y)\cap D_{2u})
        \le 2\big(h(D_{u_+})-h(D_u)\big)+\Gamma(u_+)=o(F/k).
   $$

   Apply [single](../14_orders/3_single.md#14_orders/3_single::prop::single) at $s=u$ to conclude. $\blacksquare$

---

<a id="21_separation/3_plateau::prop::medium"></a>`prop::medium` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections), [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost)

**Proposition (An intermediate centralizer intersection).**
Suppose $\Gamma_{.08}<.1 f$ and $\Gamma_{.04}\ge\eta f$. Take the endpoints and $g$ of [plateau](#21_separation/3_plateau::lem::plateau) and any $1\ne y\in D_u$ attaining $g$. Put

$$
      T=C_Q(y)\cap D_u,\qquad L=\langle T\rangle,\qquad
      \beta=\log(2f/g).
$$

There is a transition to a state on $H'=H_L$ with strict witness $y$ at $H$ and

$$
      A'=\rho_L(T),\qquad b'\ge f e^{-\beta},\qquad
      r'=ru\le rR^{.041},\qquad \delta'\le\delta .
$$

These transitions have loss parameter $\beta$.

**Proof.**
The maximum is attained since $g>0$ and $Q$ is finite. The table is symmetric and contains $1$ by [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls). By [retention](2_large.md#21_separation/2_large::lem::retention), $h(\rho_L(T))\ge g/2=f e^{-\beta}>0$. We have $u_+\le R^{.041}<U_*$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), so all elements of $D_{u_+}$ have length at most $2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Apply [centralizer](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer) at $u$. Since $b=f$, the loss $\log^+(b/b')$ is at most $\beta$.

On any subsequence with $\beta\to\infty$, [order](#21_separation/3_plateau::lem::order) gives $\operatorname{ord}y>\lfloor e^{\beta/10^5}\rfloor$ for the very element defining $T$. Part 3 of [centralizer_interval](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer_interval) now supplies the family for this table required by [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). $\blacksquare$
