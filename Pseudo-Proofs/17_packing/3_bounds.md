---
namespace: 17_packing/3_bounds
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../3_sections/1_setup.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
  - ../16_depth/5_depth.md
  - 1_clusters.md
  - 2_phases.md
---

# Projection losses under displacement bounds

A change of quotient may identify entries in a short table. We estimate a largest fibre before requiring anything of the new quotient. The projection and the density matrices here are on the exact representation of the current quotient.

---

<a id="17_packing/3_bounds::as::window"></a>`as::window` << [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Assumption (A projection on a large displacement ball).**
Take the iteration data of [state](../12_states/1_state.md#12_states/1_state::def::state) with the query bound [ready](../12_states/1_state.md#12_states/1_state::as::ready). With $f=h(D_1)$ assume

$$
          f\ge b_*,\qquad
          h(D_v)\le f v^{1/\ell}\qquad(R^{1200}\le v\le U_*).
$$

Use the complexification of the exact orthogonal action $U_x$ of $Q$ in the state. Let $\Pi$ be an orthogonal projection there, of rank $d$, with

$$
           1\le d\ll\frac f{j\ell},\qquad
           \|\Pi U_g-U_g\Pi\|_2\ll R^{-249}\sqrt f
                               \qquad(g\in D_{R^{.1}}).
$$

All bounds are uniform for fixed constants in these hypotheses.

---

<a id="17_packing/3_bounds::def::loss"></a>`def::loss` << [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Definition (Loss on a table).**
For a nonempty $T\subseteq Q$, set $L=\langle T\rangle$ and use the map $\rho_L$ from [passage](../12_states/1_state.md#12_states/1_state::def::passage). Put

$$
            \kappa(T)=\max_{a\in\rho_L(T)}
                          h(T\cap\rho_L^{-1}(a)).
$$

Summing the fibre sizes gives $0\le h(T)-h(\rho_L(T))\le\kappa(T)$. This includes the case of a trivial target.

---

<a id="17_packing/3_bounds::lem::reduction"></a>`lem::reduction` << [as::window](#17_packing/3_bounds::as::window), [def::loss](#17_packing/3_bounds::def::loss), [11_residuals/2_quotients::def::limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (A single table of bounded derived length).**
Assume [window](#17_packing/3_bounds::as::window). Uniformly for nonempty $T\subseteq D_{R^{.08}}$ there is a nonempty $E\subseteq T$ with

$$
         \operatorname{dl}\langle E^{-1}E\rangle\le10^7\ell,
         \qquad \kappa(T)\le 2h(E)+o(f/W).
$$

Also, starting from any subset of $D_{R^{.1}}$ and intersecting successively with centralizers of elements of that ball gives fewer than $M$ strict decreases.

**Proof.**
By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) we have $R^{.1}<U_*$, so [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) gives original length at most $2P^5$ on $D_{R^{.1}}$. The bound for centralizer chains follows directly from [chains](../11_residuals/2_quotients.md#11_residuals/2_quotients::lem::chains) in the current quotient, with $M$ from [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit).

Take a largest fibre $T_0$ of $\rho_L$ on $T$. Keep $L=\langle T\rangle$ fixed and apply [fibres](../12_states/2_fibres.md#12_states/2_fibres::lem::fibres) to $T_0\subseteq L$. Since $h(\rho_L(T_0))=0$, this gives $B\subseteq T_0$ with soluble group $\langle B^{-1}B\rangle$ and

$$
         h(B)\ge\kappa(T)-O(W^2\log(2W)),\qquad
         |x|\le4P^5\le P^6\quad(x\in B^{-1}B)
$$

in original length<sup>[quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient)</sup>. By the product property of the displacement balls<sup>[displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)</sup>,

$$
                     B^{-1}B\subseteq D_{2R^{.08}}\subseteq D_{R^{1170}} .
$$

By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) and $f\ge b_*$, $W^2\log(2W)+f/W^5=o(f/W)$. If $h(B)<f/W^5$, we may take any singleton in $B$ for $E$. Otherwise the full growth interval of [window](#17_packing/3_bounds::as::window) and the bounds on the left differences allow [table_depth](../16_depth/5_depth.md#16_depth/5_depth::prop::table_depth) in $Q$. We obtain $E\subseteq B$ with the asserted derived length and

$$
               h(E)\ge(1-(\log P)^{-6})h(B)\ge h(B)/2 .
$$

This proves the estimate with a uniform error in both cases. $\blacksquare$

---

<a id="17_packing/3_bounds::lem::gap_bound"></a>`lem::gap_bound` << [as::window](#17_packing/3_bounds::as::window), [def::loss](#17_packing/3_bounds::def::loss), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Lemma (Dependence on the displacement gap).**
Assume [window](#17_packing/3_bounds::as::window). Take $0\le\alpha\le .08$, $\alpha+.009\le\tau\le .1$ and $W^{-2}\le\varepsilon\le1$. Suppose there is a state $\omega$ on the representation space with

$$
   \omega\preceq C R^{200}\Pi/f,\qquad
   \|(U_x-I)\sqrt\omega\|_2\ge\varepsilon
                  \qquad(1\ne x\in D_{R^\tau}),
$$

where $C$ is fixed. Then for every nonempty $T\subseteq D_{R^\alpha}$,

$$
                \kappa(T)\le O\big(d(1+\log(1/\varepsilon))\big)+o(f/W).
$$

**Proof.**
Choose $E$ as in [reduction](#17_packing/3_bounds::lem::reduction). For the local parameters of [short](1_clusters.md#17_packing/1_clusters::as::short) use $k=W$, $\Gamma=\langle E^{-1}E\rangle$, $M_0=M$ and the increasing balls

$$
                           V_s=D_{R^\alpha s}.
$$

In particular $E\subseteq V_1$. We may fix $c_0$ independently of the state and table. Indeed $\operatorname{dl}\Gamma\le10^7\ell$, $M=O(W)$ by [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit), and $\log(4d)=O(W)$ by the rank bound and $f\le h(Q)<Y$ from [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). The resulting local radius $\mathcal R$ of [short](1_clusters.md#17_packing/1_clusters::as::short) is a fixed power of $W$. Thus $\mathcal R=R^{o(1)}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), and

$$
                  V_{\mathcal R}\subseteq D_{R^\tau}\subseteq D_{R^{.1}} .
$$

This also verifies the centralizer chain hypothesis by [reduction](#17_packing/3_bounds::lem::reduction). The density inequality implies $\Pi\sqrt\omega=\sqrt\omega$ and $\|\sqrt\omega\|\le\sqrt C R^{100}/\sqrt f$. For $g\in V_{\mathcal R}$ we have

$$
 \begin{aligned}
   \|(I-\Pi)U_g\sqrt\omega\|_2
      &\le\|U_g\Pi-\Pi U_g\|_2\|\sqrt\omega\|\\
      &\ll R^{-149}=o(\mathcal R^{-1})
 \end{aligned}
$$

so the leakage is at most $\mathcal R^{-1}$ for all sufficiently large indices. Hence [packing](2_phases.md#17_packing/2_phases::prop::packing) applies with its gap equal to $\varepsilon$. It gives $h(E)\ll d(1+\log(1/\varepsilon))$. Substituting into [reduction](#17_packing/3_bounds::lem::reduction) proves the claim. $\blacksquare$

---

<a id="17_packing/3_bounds::prop::separated_loss"></a>`prop::separated_loss` << [as::window](#17_packing/3_bounds::as::window), [def::loss](#17_packing/3_bounds::def::loss), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Proposition (Loss under weak or strong separation).**
Assume [window](#17_packing/3_bounds::as::window) and let $\omega$ be a state with $\omega\preceq C R^{200}\Pi/f$ for a fixed $C$. For each nonempty table $T$ put $L=\langle T\rangle$. The following bounds are uniform.

1. If $\|(U_x-I)\sqrt\omega\|_2\ge W^{-2}$ for $1\ne x\in D_{R^{.1}}$, then

   $$
             h(T)-h(\rho_L(T))\le\kappa(T)=o(f)
                                 \qquad(T\subseteq D_{R^{.08}}).
   $$

2. If $\|(U_x-I)\sqrt\omega\|_2\ge1/8$ for $1\ne x\in D_{R^{.05}}$, then

   $$
             h(T)-h(\rho_L(T))\le\kappa(T)=o\left(\frac{f}{\ell\sqrt j}\right)
                                 \qquad(T\subseteq D_{R^{.041}}).
   $$

**Proof.**

1. **Weak separation.**
   Apply [gap_bound](#17_packing/3_bounds::lem::gap_bound) with $(\alpha,\tau,\varepsilon)=(.08,.1,W^{-2})$. By [window](#17_packing/3_bounds::as::window), $d(1+2\ell)\ll f/j=o(f)$ since $j\to\infty$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). The assertion follows by [loss](#17_packing/3_bounds::def::loss).

2. **Strong separation.**
   Use [gap_bound](#17_packing/3_bounds::lem::gap_bound) with $(\alpha,\tau,\varepsilon)=(.041,.05,1/8)$. Now $d(1+\log8)\ll f/(j\ell)$ by [window](#17_packing/3_bounds::as::window). Both $1/(j\ell)$ and $1/W$ are $o(1/(\ell\sqrt j))$ by [scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales) and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Again apply [loss](#17_packing/3_bounds::def::loss). $\blacksquare$
