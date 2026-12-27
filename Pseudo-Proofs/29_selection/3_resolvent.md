---
namespace: 29_selection/3_resolvent
imports:
  - 1_data.md
  - ../1_foundations/1_notation.md
  - ../9_commuting/3_information.md
  - ../22_caps/10_translates.md
---

# A distribution for two simultaneous averages

The group words used here are differences of independent samples from one distribution. The resolvent estimates in [sampling](../22_caps/10_translates.md#22_caps/10_translates::lem::sampling) give control of the conditional means of one projection. The same distribution also averages each tensor used in the choice of a measurement.

---

<a id="29_selection/3_resolvent::def::random_product"></a>`def::random_product` << [29_selection/1_data::def::selection_data](1_data.md#29_selection/1_data::def::selection_data), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Definition (Group word of a sampled product).**
Take $N=\lceil\exp(6E)\rceil$ and a radius $r_0\le\lceil e^W\rceil\rho$. For a probability law $\mu$ on $V_{r_0}$, let $g_i,h_i$ for $1\le i\le N$ be independent with law $\mu$. Form

$$
               G=\prod_{i=1}^N\pi(g_i)^*\pi(h_i),\qquad
               g(G)=\prod_{i=1}^N g_i^{-1}h_i .
$$

A draw includes all the factors, so $g(G)$ is recorded even if distinct draws give the same matrix. The element $g(G)$ belongs to $V_{2Nr_0}$. For every fixed $C$,

$$
             k^C(4Nr_0+2\rho)<R_*,
$$

because $\log k+W+\log\rho=o(E)$ and $E=o(\log R_*)$. In particular $\|G-\pi(g(G))\|\le 2NP^{-D}$.

---

<a id="29_selection/3_resolvent::lem::law"></a>`lem::law` << [29_selection/1_data::def::selection_data](1_data.md#29_selection/1_data::def::selection_data), [29_selection/1_data::def::selected](1_data.md#29_selection/1_data::def::selected), [9_commuting/3_information::def::information](../9_commuting/3_information.md#9_commuting/3_information::def::information), [def::random_product](#29_selection/3_resolvent::def::random_product)

**Lemma (A law with simultaneous control).**
For any orthogonal projection $\Pi$ on $\mathcal H$ and any fixed $c_0\ge1$ one can choose $r_0,\mu$ with the following properties.

1. Put $Q_0=\mathbb E G^*\Pi G$. There is $\ell_0\ge1$ with $\log\ell_0=O_{c_0}(W)$ such that for any finite random variable $C$ on the sampling space, allowing auxiliary randomness,

   $$
       \mathbb E\|\mathbb E(G^*\Pi G\mid C)-Q_0\|_2
               \le e^{-c_0 W}\sqrt d+\sqrt{2\ell_0\mathsf H(C)} .
   $$

2. For any positive contraction $\mathcal T_0$ on $\mathcal H\otimes\overline{\mathcal H}$ with partial traces at most $I$, form $\mathcal T=\mathbb E\mathcal R(G)\mathcal T_0\mathcal R(G)^*$. For every nonempty $A\subseteq V_\rho$ some subset $A'\subseteq A$ has

   $$
    h(A')\ge h(A)-h_*,\qquad
    \|[\mathcal T,\mathcal R(\pi(u))]_{\rm add}\|_2
                    \le e^{-2E}\sqrt d\qquad(u\in\partial A')
   $$

   with $h_*=O_{C_*}(fe^{-W}+1)=o(f/k^C)$ for each fixed $C>0$.

**Proof.**

1. **The projection.** By summing the increments of $h(V_s)$ at multiples of $\rho$, there is an $r_0$ among $\rho,2\rho,\ldots,\lceil e^W\rceil\rho$ with

   $$
                    h(V_{r_0+\rho})-h(V_{r_0})\le C_* f e^{-W}.
   $$

   Apply [sampling](../22_caps/10_translates.md#22_caps/10_translates::lem::sampling) to $V_{r_0}$ and $\Pi$ with parameter $l=c_0W$. The bound $\log(2+N)\le e^l$ follows from $E=o(k)$ and $\log k=o(W)$. Take the other parameter $\ell=\exp(C_1 W)$ for a sufficiently large fixed $C_1$ depending on $c_0$. As $\log(2+d/f)=o(W)$, the resulting relative entropy from the uniform law is at most $fe^{-W}$.

   The inverse has the same law. Thus $G^*\Pi G=Q_0+Y+Z$ with $\mathbb E\|Z\|_2^2\le e^{-2l}d$ and

   $$
           \mathbb E\exp(\operatorname{Re}\operatorname{tr}(U^*Y))
                    \le \exp(\ell_0\|U\|_2^2/2)
   $$

   for all matrices $U$, where $\log\ell_0=O_{c_0}(W)$. One can use the decomposition on the reversed list of factors for the inverse.

   On a class of $C$ of probability $p>0$, Jensen's inequality gives

   $$
        \operatorname{Re}\operatorname{tr}\big(U^*\mathbb E(Y\mid C)\big)
                  \le\log(1/p)+\ell_0\|U\|_2^2/2 .
   $$

   Taking $U$ equal to the conditional mean divided by $\ell_0$ bounds its norm, before division, by $\sqrt{2\ell_0\log(1/p)}$. Average over the classes and use Cauchy–Schwarz, including on the conditional mean of $Z$. This proves the first assertion.

2. **The tensor.** On matrices on the tensor product use $V_g$ acting by conjugation by $\mathcal R(\pi(g))$. Since $\|\mathcal T_0\|_2^2\le\operatorname{tr}\mathcal T_0\le d$, the other action in [sampling](../22_caps/10_translates.md#22_caps/10_translates::lem::sampling) gives

   $$
        \mathbb E_{g,h\sim\mu}
             \|(V_g^*V_h-I)\mathcal T\|_2^2
                         \le 2d/(2N+1)
   $$

   for independent $g,h$. Thus for some fixed $g$ a set $B\subseteq V_{r_0}$ of $\mu$-mass at least $1/2$ satisfies
   $\|V_h\mathcal T-V_g\mathcal T\|_2\le e^{-2E}\sqrt d/4$ for every $h\in B$. This follows by the second moment bound since $N\ge e^{6E}$.

   By [translate](../22_caps/10_translates.md#22_caps/10_translates::lem::translate) we can retain $A'\subseteq A$ at the stated cost with $zA'\subseteq B$ for a common $z\in V_{r_0+\rho}$. For $x,y\in A'$ the unitary $\pi(zx)^*\pi(zy)$ is within $P^{-D}$ of $\pi(x^{-1}y)$. Replacing the corresponding conjugation action by that of $\mathcal R(\pi(x^{-1}y))$ therefore costs at most $4P^{-D}\sqrt d$ on $\mathcal T$. By the triangle inequality through $V_g\mathcal T$, the total norm of the change to $\mathcal T$ is at most

   $$
                 e^{-2E}\sqrt d/2+4P^{-D}\sqrt d
                          \le e^{-2E}\sqrt d.
   $$

   This is exactly the required commutator bound by unitary invariance. The cost is uniform since $fe^{-W}+1=o(f/k^C)$ by [prepare](1_data.md#29_selection/1_data::lem::prepare). $\blacksquare$
