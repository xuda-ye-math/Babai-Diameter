---
namespace: 29_selection/5_concentration
imports:
  - 1_data.md
  - 2_spectral.md
  - 4_measurements.md
  - 3_resolvent.md
  - ../9_commuting/3_information.md
---

# Concentration on the visible blocks

Call the ranges of the projections $\Pi_l$ the visible blocks. We can measure any union of them by putting zero on the other blocks. No estimate on the action on the orthogonal complement is assumed at the selection step below.

---

<a id="29_selection/5_concentration::lem::concentrate"></a>`lem::concentrate` << [29_selection/1_data::def::selection_data](1_data.md#29_selection/1_data::def::selection_data), [29_selection/1_data::def::selected](1_data.md#29_selection/1_data::def::selected), [29_selection/2_spectral::def::moment](2_spectral.md#29_selection/2_spectral::def::moment)

**Lemma (Concentration for a table of unitaries).**
Let $\mathcal A\subseteq V_\rho$ have $b'=h(\mathcal A)\ge c f/J$ for some fixed $c>0$. Suppose for each $x\in\mathcal A$ there is a unitary $D_x$ preserving the blocks $\Pi_l$, with

$$
             \|D_x-\pi(x)\|\le P^{-30},\qquad
             \operatorname{rank}\Pi_l\le e^{7W}.
$$

For any fixed $C_s\ge1$ there are spectral data $R,Q,E_{\rm hi},F$ satisfying the arbitrary-set restriction property in [selected](1_data.md#29_selection/1_data::def::selected), and $\mathcal A_0\subseteq\mathcal A$ with $h(\mathcal A_0)\ge b'/2$. For $S=\partial\mathcal A_0$, all elements $u$ of $S^{\lceil\exp(C_s W)\rceil}$ satisfy

$$
      \mathcal C(\pi(u))\le e^{-E/100}\sqrt d,\qquad
      \|\Pi(\pi(u)-I)F\|_2=o(\sqrt d).
$$

**Proof.**

1. **Parameters.** Use the independent positions of [sequence](4_measurements.md#29_selection/4_measurements::def::sequence), with
   $r=e^{7W}$ and

   $$
    \begin{gathered}
      n=\lceil(10 C_*+10)J/c\rceil,\qquad
      c_1=4(C_s+2),\qquad c_0=10(c_1+1),\\
      \tau=e^{-c_0 W},\qquad
      \ell=\ell_0 e^{4c_0 W},\qquad \nu=e^{3W}.
    \end{gathered}
   $$

   The law of the draws is determined by [law](3_resolvent.md#29_selection/3_resolvent::lem::law) with $\Pi,c_0$. In this notation,

   $$
    n(h_\ell+d/\nu)=o(f),\qquad
    \delta=O(\tau),\qquad
    \log b_{n+1}=O(n W)=o(\log\Lambda).
   $$

   Indeed $n$ is at most polynomial in $k$, $\log(2+d)=O(k)$ and $d/f\le e^{o(W)}$. Thus $\sqrt{2\ell_0 h_\ell/d}=O(\sqrt k e^{-2c_0W})$, and all other bounds follow from $\log k=o(W)$ and $JW=o(\log\Lambda)$.

   For $\epsilon\le P^{-25}$ the expected squared error in [estimate](4_measurements.md#29_selection/4_measurements::lem::estimate) is $o(d e^{-2c_1 W})$ uniformly in the positions. For the first term use $n^2\tau=o(e^{-2c_1W})$. For the other two use $\log(r+2)+\log(\ell+1)=O_{c_1}(W)$, $W=o(\log\Lambda)$ and $\log\Lambda=o(k)$.

2. **Choosing labels in order.** At position $i$ the earlier distributions determine $\mathcal T_i^0$ in [estimate](4_measurements.md#29_selection/4_measurements::lem::estimate). Form $\mathcal T_i$ and take its cuts by [cuts](2_spectral.md#29_selection/2_spectral::lem::cuts). The arbitrary-set restriction property holds for these cuts by part 2 of [law](3_resolvent.md#29_selection/3_resolvent::lem::law). In particular, applying that part to $\mathcal A$ gives a set $\mathcal A'\subseteq\mathcal A$ of log size at least $b'-h_*$ such that

   $$
      \|[\mathcal T_i,\mathcal R(\pi(u))]_{\rm add}\|_2
                            \le e^{-2E}\sqrt d\qquad (u\in\partial\mathcal A').
   $$

   Fix $x_*\in\mathcal A'$ and set $D(x)=D_{x_*}^*D_x$. Its distance from $\pi(x_*^{-1}x)$ is at most $3P^{-30}$. Consider the signals $\mathcal L(F_i)D(x)$ for $x\in\mathcal A'$.

   Stop if some Hilbert–Schmidt ball of radius $\alpha=e^{-c_1W}\sqrt d$ in signal space contains a set $\mathcal A_0$ of labels of log size at least $b'/2$. Otherwise, a maximal family of signals at pairwise distances greater than $\alpha$ has at least $\exp(b'/2-h_*)$ members by the covering property. This exceeds $m=\lfloor\exp(b'/3)\rfloor$, since $h_*=o(b')$. Use $m$ of their labels at position $i$ and draw $x_i$ uniformly from these labels independently of all other draws. Take $D_i=D(x_i)$ and continue. These choices of sets and anchors use only the earlier distributions and are fixed before any sampling.

3. **Entropy of the product.** Suppose we reach $n$ selected sets of $m$ labels. Use $x_{*,i}$ for the anchor at position $i$ and let $M$ be the model matrix of the group word

   $$
              \prod_{i=1}^n g(G_i)^{-1}x_{*,i}^{-1}x_i g(G_i).
   $$

   It belongs to the model image of $V_{R_*}$ by [random_product](3_resolvent.md#29_selection/3_resolvent::def::random_product). In particular $\mathsf H(M)\le C_* f$. The distance in operator norm from $A_1\cdots A_n$ is $O(n(NP^{-D}+P^{-30}))\le P^{-25}$. This uses the local product bound for the factors of the displayed word, including the factors of $g(G_i)$, since all prefixes are in $V_{R_*}$.

   With the common observation $\mathsf U$ of [estimate](4_measurements.md#29_selection/4_measurements::lem::estimate), the estimator at each position identifies its label with error probability $o(1)$ given the true suffix. Indeed use a nearest signal and the second moment bound from step 1 at distance $\alpha/2$. By [calculus](../9_commuting/3_information.md#9_commuting/3_information::lem::calculus), applied in reverse order,

   $$
        \mathsf H(\mathbf x\mid\mathbf G,M,\mathsf U)
                        \le n(\log 2+o(1)\log m)=o(n b').
   $$

   The labels are independent of the draws $\mathbf G$. Hence

   $$
     \begin{aligned}
        n\log m-o(n b')
          &\le\mathsf I(\mathbf x;M,\mathsf U\mid\mathbf G)\\
          &\le C_* f+n(h_\ell+d/\nu)=C_* f+o(f).
     \end{aligned}
   $$

   But $\log m=(1/3+o(1))b'$ and $nb'\ge(10C_*+10)f$. This proves that the construction must stop.

4. **Differences and products of labels.** At the stopping position use the cuts just chosen and write $F=F_i$. For $x,y\in\mathcal A_0$ put $U=D(x)$ and $U'=D(y)$. By the identity of [measurement](2_spectral.md#29_selection/2_spectral::lem::measurement) and Cauchy–Schwarz,

   $$
      \|F\Pi(U-U')\|_2^2\le
              2\sqrt d\|\mathcal L(F)(U-U')\|_2\le4\sqrt d\,\alpha .
   $$

   Since $x_*\in\mathcal A'$, the cuts give
   $\|[F,U^*]_{\rm add}\|_2\le(e^{-E/100}+6P^{-30})\sqrt d$
   by the bound on $\pi(x_*^{-1}x)$. Commuting $U^*$ past $\Pi$ and then $F$, we obtain

   $$
   \begin{aligned}
     \|\Pi(U^*U'-I)F\|_2
          &=\|F\Pi(U^*-U'^*)\|_2\\
          &=\|F\Pi U^*(U'-U)U'^*\|_2\\
          &\le\|F\Pi(U'-U)\|_2+2\|[F,U^*]_{\rm add}\|_2\\
          &\le 3e^{-c_1W/2}\sqrt d .
   \end{aligned}
   $$

   The first equality takes adjoints and uses unitarity and commutation with $\Pi$. No commutation between $F$ and $\Pi$ is required.

   For a word $u$ of length $L\le\lceil\exp(C_s W)\rceil$ in $S$, the product of its factors $U^*U'=D_x^*D_y$ approximates $\pi(u)$ within $4LP^{-30}$. Every prefix preserves $\Pi$. Telescoping in the displayed estimate therefore bounds $\|\Pi(\pi(u)-I)F\|_2/\sqrt d$ by $3Le^{-c_1W/2}+4LP^{-30}=o(1)$.

   For the tensor use the bound of step 2 on the actual model differences. As $\|\mathcal T_i\|_2\le\sqrt d$, telescoping through the product and applying local multiplicativity gives

   $$
       \|[\mathcal T_i,\mathcal R(\pi(u))]_{\rm add}\|_2
                   \le L(e^{-2E}+4P^{-D})\sqrt d
                   \le e^{-E}\sqrt d .
   $$

   The word radii are at most $2L\rho=P^{o(1)}$. Applying [cuts](2_spectral.md#29_selection/2_spectral::lem::cuts) proves the assertion. $\blacksquare$
