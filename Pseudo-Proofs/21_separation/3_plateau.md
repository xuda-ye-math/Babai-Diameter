---
namespace: 21_separation/3_plateau
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
  - ../13_charges/3_powers.md
  - ../13_charges/6_decreases.md
  - ../14_orders/3_single.md
  - ../19_paths/5_setting.md
  - 1_states.md
  - 2_large.md
---

# A centralizer plateau and the order of its test element

We choose the table at the start of an interval on which a bound for centralizer intersections persists. When its logarithmic size is a vanishing fraction of $f$, two separate volume estimates inside that interval give enough distinct powers of the selected test element to account for the loss.

---

<a id="21_separation/3_plateau::lem::plateau"></a>`lem::plateau` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections)

**Lemma (Persistence of an intersection bound).**
Suppose $\Gamma_{.08}<.1 f$ and $\Gamma_{.04}\ge\eta f$. There is a radius $u$ such that, writing $u_+=u\exp(\sqrt\ell)$ and $\beta=\log(f/\Gamma(u))$,

$$
 \begin{gathered}
       R^{.04}\le u<u_+\le R^{.041},\qquad
       \log10<\beta\le2\log\ell,\\
       \Gamma(u_+)\le f e^{-\beta/2}.
 \end{gathered}
$$

**Proof.**
Let

$$
     n=\lceil\log_2(2\log\ell)\rceil,\qquad
     u_i=R^{.04}\exp(i\sqrt\ell)\quad(0\le i\le n).
$$

Since $n\sqrt\ell=o(\log R)$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), $u_n\le R^{.041}$ eventually. By monotonicity in [intersections](1_states.md#21_separation/1_states::def::intersections) and the bound $j\le\sqrt{\log\ell}$ from [scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales),

$$
    \log10<\beta_i=\log(f/\Gamma(u_i))\le\log(\ell\sqrt j)\le2\log\ell .
$$

If $\beta_{i+1}<\beta_i/2$ for every $i<n$, then $\beta_n<2^{-n}\cdot2\log\ell\le1$, impossible. Take $u=u_i$ at the first $i$ with $\beta_{i+1}\ge\beta_i/2$. $\blacksquare$

---

<a id="21_separation/3_plateau::lem::order"></a>`lem::order` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (The selected element and a second interval).**
Assume $\Gamma_{.08}<.1 f$ and $\Gamma_{.04}\ge\eta f$. Along a subsequence take $u,u_+,\beta$ satisfying the conclusions of [plateau](#21_separation/3_plateau::lem::plateau) with $\beta\to\infty$. Put

$$
          k=\left\lfloor e^{\beta/10^5}\right\rfloor,\qquad
          w=10\log k .
$$

Eventually every nonidentity $y\in D_u$ has order greater than $k$. Moreover there exist $t,c$ with

$$
 \begin{gathered}
      u\le t,\qquad 10ktw^6\le c\le u_+,\\
      h(D_c)-h(D_t)=o(f),\qquad
      w^2+w\Gamma(c)=o(f).
 \end{gathered}
$$

**Proof.**

1. **The two volume increments.**
   The choice of $k$ gives

   $$
       k\to\infty,\qquad k\le\ell^{.00002},\qquad
       \Gamma(u_+)\le f k^{-50000}.
   $$

   Indeed $\log k\le\beta/10^5\le .00002\log\ell$ and $50000\log k\le\beta/2$. By [large](../19_paths/5_setting.md#19_paths/5_setting::as::large), the increments of $h(D_z)$ over consecutive intervals in $[u,u_+]$ sum to at most $h(D_{R^{1200}})-h(D_1)\le .001 f$. Also $f\ge b_*$, so $k^C=o(f)$ for every fixed $C>0$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack).

   Starting at $u$ and multiplying by four until the next endpoint would exceed $u\exp(.1\sqrt\ell)$ gives $\lfloor .1\sqrt\ell/\log4\rfloor$ complete intervals. Some interval $[s,4s]$ satisfies

   $$
          h(D_{4s})-h(D_s)=O(f/\sqrt\ell)=o(f/k).
   $$

   Next put $w_0=2000\log k$ and $B=10k w_0^6$. Starting at $u\exp(.2\sqrt\ell)$ and multiplying by $B$ up to $u\exp(.4\sqrt\ell)$ gives $\lfloor .2\sqrt\ell/\log B\rfloor$ complete intervals. This number tends to infinity because $\log B=O(\log\ell)$. Thus for some interval $[t,c]$ in this second collection,

   $$
      c=Bt,\qquad h(D_c)-h(D_t)=o(f),\qquad
      w_0^2+w_0\Gamma(c)\le w_0^2+w_0 f k^{-50000}=o(f).
   $$

   Since $w\le w_0$, these are the asserted bounds for the second interval.

2. **Coefficients for the order estimate.**
   Apply [coefficients](1_states.md#21_separation/1_states::lem::coefficients) with width $w_0$ and with all three of its radii equal to $t$. Indeed $w_0=O(\log\ell)=o(\log R)$ and both $tw_0^6$ and $4t$ are at most $c\le R^{.041}$. Step 1 gives

   $$
     \begin{aligned}
        h(D_{tw_0^6})-h(D_t)+w_0\Gamma(tw_0^6)&=o(f),\\
        h(D_{4t})-h(D_t)+\Gamma(4t)&=o(f)\le f/4
     \end{aligned}
   $$

   eventually. We obtain a state $\sigma=\Pi\sigma\Pi$ with

   $$
    \begin{aligned}
      \|\sigma\|&\ll R^{200}/f,\\
      |\operatorname{tr}(\sigma U_z)|&\le3k^{-2000}
                                  &&(1\ne z\in D_t),\\
      \|(I-\Pi)U_z\sqrt\sigma\|_2&\ll R^{-149}
                                  &&(z\in D_R).
    \end{aligned}
   $$

3. **Testing order at the first interval.**
   Use the increasing balls $D_z$ of [displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement) in [single](../14_orders/3_single.md#14_orders/3_single::prop::single) with $K=k$, $F=f$, $E=\Pi$ and the radius $s$ of step 1. We have $h(D_s)\ge f\gg k^{12}$. Since $s\le u\exp(.1\sqrt\ell)$ and $\log k=O(\log\ell)$, both $ks$ and $4s$ lie below $u_+$. Hence

   $$
     \Gamma(ks)\le f k^{-50000}\le f/3,\qquad
     h(D_{4s})-h(D_s)+\Gamma(4s)=o(f/k).
   $$

   For the remaining parameters put

   $$
        a=100ks,\qquad J_1=\lceil\ell^4\rceil,\qquad
        L=R^{201},\qquad \epsilon=R^{-148},
   $$

   taking $J_1$ for the integer in the order estimate. Since $s/t\le\exp(-.1\sqrt\ell)$,

   $$
       (2J_1+1)a/t\le100(2J_1+1)k\exp(-.1\sqrt\ell)=o(1).
   $$

   Thus $D_{(2J_1+1)a}\subseteq D_t$. On this domain the nonidentity coefficients in step 2 are at most $3k^{-2000}\le k^{-40}$ and $\|(I-\Pi)U_z\sqrt\sigma\|_2\le\epsilon<1/16$ eventually.

   By [compression](1_states.md#21_separation/1_states::lem::compression), $1\le d\ll f/(j\ell)$. In particular $d\|\sigma\|\le C R^{200}\le L$ eventually for an absolute constant $C$. Also

   $$
       \frac{dk^{600}\log k}{f}
           \ll \frac{\ell^{.012}\log\ell}{j\ell}=o(1).
   $$

   With this $L$ the logarithm in the entropy estimate is of order $\log R$. Using $k^{800}\le\ell^{.016}$ and $j\le\sqrt{\log\ell}$, we obtain

   $$
       \frac{\log(2L)}{J_1}+\epsilon\log(2L/\epsilon)
        \ll \frac{j}{\ell^3}+R^{-148}\log R=o(k^{-800}).
   $$

   This checks all hypotheses of [single](../14_orders/3_single.md#14_orders/3_single::prop::single) for the exact action. It gives order greater than $k$ for every nonidentity element of $D_s$, in particular for every such element of $D_u$. $\blacksquare$

---

<a id="21_separation/3_plateau::prop::medium"></a>`prop::medium` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections), [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost)

**Proposition (An intermediate centralizer intersection).**
Suppose $\Gamma_{.08}<.1 f$ and $\Gamma_{.04}\ge\eta f$. Choose $u$ as in [plateau](#21_separation/3_plateau::lem::plateau) and any $1\ne y\in D_u$ attaining $\Gamma(u)$. Put

$$
      T=C_Q(y)\cap D_u,\qquad L=\langle T\rangle,\qquad
      \beta=\log(f/\Gamma(u)).
$$

There is a transition to a state on $H'=H_L$ with strict witness $y$ at $H$ and

$$
      A'=\rho_L(T),\qquad b'\ge\tfrac12 f e^{-\beta},\qquad
      r'=ru\le rR^{.041},\qquad \delta'\le\delta .
$$

These transitions have loss parameter $\beta$.

**Proof.**
The maximum is attained since the group is finite and $D_u$ contains $D_1$ of positive logarithmic size. The table is symmetric and contains $1$ by [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls). By [retention](2_large.md#21_separation/2_large::lem::retention),

$$
            h(\rho_L(T))\ge\tfrac12\Gamma(u)=\tfrac12 f e^{-\beta}>0 .
$$

We have $u\le R^{.041}<U_*$ by [plateau](#21_separation/3_plateau::lem::plateau) and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Thus $|y|\le2P^5$ by [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). Apply [centralizer](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer) to obtain the asserted transition with witness $y$. As $b=f$ we have $\log^+(b/b')\le\beta+\log2$.

It remains to verify the family condition of [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). Take any subsequence with one such transition at each index and $\beta\to\infty$. Keep the selected $y$ and the actual table $T$. By [order](#21_separation/3_plateau::lem::order), the integer $k=\lfloor e^{\beta/10^5}\rfloor$ is eventually less than the order of $y$. It satisfies

$$
         \log k\ge\beta/10^5-\log2\gg\beta,\qquad
         k\le\ell^{.00002}=P^{o(1)}.
$$

Here the last estimate uses [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Use the radii $t,c$ given by [order](#21_separation/3_plateau::lem::order), write $w=10\log k$, and take $F_0=h(D_t)\ge f$. Since $c\le u_+<U_*$, [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) gives in the notation of [quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient)

$$
     D_c\subseteq q(\Omega_{2P^5})\subseteq q(\Omega_{P^{100}}).
$$

Also $y\in D_t$, $c\ge10ktw^6$, $h(D_c)=F_0+o(F_0)$ and $w^2+w\Gamma(c)=o(F_0)$. Hence [rescale](../13_charges/6_decreases.md#13_charges/6_decreases::lem::rescale) with $B'_z=D_z$ and $a=t$ gives a [family](../13_charges/3_powers.md#13_charges/3_powers::def::family) on $V_z=D_{10ktz}$ with the required volume and centralizer bounds. Its distinct labels $1,y,\ldots,y^{k-1}$ centralize $T$ elementwise by the choice of this table. This proves the family condition on every such subsequence. $\blacksquare$
