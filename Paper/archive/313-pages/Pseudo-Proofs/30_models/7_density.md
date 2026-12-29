---
namespace: 30_models/7_density
imports:
  - 3_adaptive.md
  - 5_normal.md
  - 6_matching.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../29_support/1_classes.md
  - ../29_support/2_models.md
  - ../29_support/3_blocks.md
---

# Obtaining a fixed trace gap

We transfer the noncommutation estimate to the short quotient and vary the conjugator distribution with the height of a commutator tree. This produces a state whose density is bounded, which will be turned into a projection by taking copies in the genuine representation.

---

<a id="30_models/7_density::def::density"></a>`def::density` << [29_support/3_blocks::def::cover](../29_support/3_blocks.md#29_support/3_blocks::def::cover), [29_support/2_models::def::active](../29_support/2_models.md#29_support/2_models::def::active), [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Definition (Tests on the compression).**
Fix an active representative $i$ and write $\mathcal B_a=S_T^{\lfloor a\rfloor}$. Use $U,P_0,p$ from [separation](3_adaptive.md#30_models/3_adaptive::prop::separation). For $x\in\mathcal B_R$ let $\sigma(x)$ be a unitary polar factor of the compression of $U_x$ to $P_0$, chosen to preserve the identity and inverses. For involutions take the sign of the self-adjoint compression, with value one at zero. Set

$$
 \beta=.513,\quad b_1=.514,\quad b_2=.515,\quad b_3=.516,\quad b_4=.517,
 \qquad \eta=1/16 .
$$

All commutators of group elements or unitaries use $[x,y]=xyx^{-1}y^{-1}$, and $[A,B]_{\rm add}=AB-BA$ denotes an additive commutator.

---

<a id="30_models/7_density::lem::laws"></a>`lem::laws` << [def::density](#30_models/7_density::def::density), [30_models/5_normal::def::local](5_normal.md#30_models/5_normal::def::local)

**Lemma (Choosing the law at each radius).**
For any integer $1\le u\le R$ there is a distribution on $\mathcal B_{u e(.46)}$ such that simultaneously for every two nonidentity $x,y\in\mathcal B_u$,

$$
            \Pr_g([x^g,y]=1)\le \exp(-f K^{-20}\exp(-K^{.42})).
$$

**Proof.**
Use [conjugation](6_matching.md#30_models/6_matching::prop::conjugation) on $D_0=L_i$ with $\mathcal S=\Omega_i^u$. Here

$$
      f/K^{20}\le F=h(\mathcal S)\le h(\mathcal S^{e(.47)})
                       \le f\exp(K^{.11})\le F e(.15).
$$

Indeed the words lift to $G^\circ$ with displacement at most $r_N e(.51)u e(.47)$, so [passing](../29_support/1_classes.md#29_support/1_classes::def::passing) and [cost](../29_support/1_classes.md#29_support/1_classes::lem::cost) give the middle bound. Thus $K^{.524}/3\le\log F=o(K)$. The model of [orbit](../29_support/2_models.md#29_support/2_models::lem::orbit) covers the required domain since $u=X^{o(1)}$, and $\log(2+d_+/F)=O(L)\le K^{.506}$. Part 3 of [source](../29_support/2_models.md#29_support/2_models::lem::source) gives the bounded-index hypothesis. Lift the uniform law of [conjugation](6_matching.md#30_models/6_matching::prop::conjugation) letter by letter to the short quotient. Apply it with the projected $y$ as first argument and projected $x$ as second. Both are nonidentity by [injective](../29_support/3_blocks.md#29_support/3_blocks::lem::injective). $\blacksquare$

---

<a id="30_models/7_density::lem::state"></a>`lem::state` << [def::density](#30_models/7_density::def::density), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (A state of bounded density with uniform separation).**
There is a state $\rho_0$ on $P_0$ with $\|\rho_0\|\le R^{200}/f$ and

$$
        \|(\sigma(x)-\zeta I)\sqrt{\rho_0}\|_2^2\ge\eta
        \qquad (1\ne x\in\mathcal B_{e(b_4)},\ |\zeta|=1).
$$

**Proof.**
The compression satisfies

$$
                 \|U_gP_0-\sigma(g)P_0\|_2\le2R^{-250}\sqrt f
                              \qquad(g\in\mathcal B_R).
$$

Indeed the leakage is bounded by [separation](3_adaptive.md#30_models/3_adaptive::prop::separation), and the squared error inside $P_0$ is no greater than the squared leakage by $(1-s)^2\le1-s^2$ on each singular value $s$. For a product of $a$ such unitaries the error on $P_0$ is at most $a$ times this bound by replacing the factors from right to left.

The allowed states form a nonempty compact convex set since $p\ge fR^{-180}/4$. If no state works, the open sets where the individual inequalities fail admit a finite subcover. The compact convex set of test-value vectors for these finitely many tests is disjoint from the orthant with every coordinate at least $\eta$. Separate these two sets strictly. The separating coefficients with the orthant above the separating plane are nonnegative by unboundedness in the positive directions, and can be normalized to sum to one. Equivalently there is a finite distribution of pairs $(x,\zeta)$ for which

$$
      M=\mathbb E(\sigma(x)-\zeta I)(\sigma(x)-\zeta I)^*
$$

has expectation at most $\eta$ in every allowed state. Here $\sigma(x)-\zeta I$ is normal. The subspace of eigenvalues above $2\eta$ has dimension less than $fR^{-200}$, since otherwise its uniform state would be allowed. Thus

$$
       M\preceq I/8+A,\qquad A\succeq0,\qquad
                       \operatorname{tr} A\le4 fR^{-200}
$$

by $M\preceq4I$.

Use a full binary tree of depth $m=\lceil\log_2(400\log R)\rceil$. Set $u_0=e(b_4)$ and $u_{j+1}=10e(.46)u_j$. Then $\log u_m=O(K^{.517}+K^{.46}\log K)=o(\log R)$, so $u_m<R^{1/8}$. Each leaf independently carries $(x,\sigma(x),\zeta)$ from the finite distribution. Join two independent triples $(x,V,\zeta)$, $(y,W,\xi)$ at height $j$ with an independent conjugator $g$ from [laws](#30_models/7_density::lem::laws) at $u_j$, producing

$$
             \big([x^g,y],\ [\sigma(g)V\sigma(g)^*,W],\ 1\big).
$$

The group lengths are at most $u_{j+1}$ by $4u_j+4u_j e(.46)\le u_{j+1}$. The root is nonidentity with probability $1-o(1)$ by the union bound over fewer than $2^m$ joins, since $fK^{-20}\exp(-K^{.42})\gg K$.

For a height $j$ triple write $M_j=\mathbb E(V-\zeta I)(V-\zeta I)^*$. Given $M_j\preceq\eta_j I+A_j$ with $0\le\eta_j\le1$ and $A_j\succeq0$, put $D_1=\sigma(g)(V-\zeta I)\sigma(g)^*$, $D_2=W-\xi I$. These are independent, and their second moments have the same upper bounds with remainders $\mathbb E_g\sigma(g)A_j\sigma(g)^*$ and $A_j$ respectively. Subtracting identity from the unitary commutator gives $(D_1D_2-D_2D_1)$ times a unitary on the right. Its outer product is at most

$$
          2D_1D_2D_2^*D_1^*+2D_2D_1D_1^*D_2^* .
$$

Average first the inside pair in each term, then the outside pair, using $\|D_i\|\le2$ on remainders. We obtain $M_{j+1}\preceq4\eta_j^2 I+A_{j+1}$ with positive semidefinite remainder of trace at most $(16+4\eta_j)\operatorname{tr} A_j$. Starting with $\eta_0=1/8$, $A_0=A$ gives $\eta_j=2^{-2^j}/4$. For the root matrix $V_*$,

$$
       \mathbb E\|V_*-I\|_2^2
          \le (p/4)2^{-2^m}+4\cdot20^m fR^{-200}
          \le fR^{-190},
$$

since $p\le fR^{o(1)}$ and $20^m=(\log R)^{O(1)}$.

Choose an outcome with root $x_*\ne1$ and squared norm at most $2fR^{-190}$. The expansion uses $O(4^m)$ matrices $\sigma(g)$ on $\mathcal B_R$, including leaf matrices and inverses. By the product comparison the true displacement on $P_0$ is at most $\sqrt{2f}R^{-95}+R^{-240}\sqrt f<R^{-90}\sqrt f$, contradicting [separation](3_adaptive.md#30_models/3_adaptive::prop::separation). $\blacksquare$

---

<a id="30_models/7_density::lem::average"></a>`lem::average` << [def::density](#30_models/7_density::def::density), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Nearly invariant square root).**
There is a state $\rho$ supported in $P_0$ with

$$
 \begin{aligned}
 \|\rho\|&\le R^{200}/f,\\
 \|[\sqrt\rho,U_g]_{\rm add}\|_2&\le2\exp(-K^{b_2})
                                             &&(g\in\mathcal B_{e(\beta)}),\\
 \|(U_g-\zeta I)\sqrt\rho\|_2^2&\ge\eta/2
                &&(1\ne g\in\mathcal B_{e(\beta)},\ |\zeta|=1).
 \end{aligned}
$$

**Proof.**
Start at the state of [state](#30_models/7_density::lem::state). Whenever some $g\in\mathcal B_{e(\beta)}$ has $\|[\sqrt\rho,\sigma(g)]_{\rm add}\|_2>\exp(-K^{b_2})$, average $\rho$ with $\sigma(g)\rho\sigma(g)^*$ in equal proportions. This does not increase the operator norm. By [square_roots](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::square_roots) the entropy increases by at least $\exp(-2K^{b_2})/4$. Thus at most $4\exp(2K^{b_2})\log(2p)$ steps occur. Extend the final state by zero outside $P_0$. The compression estimate in [state](#30_models/7_density::lem::state) for $g,g^{-1}$ and $\|\sqrt\rho\|\le R^{100}/\sqrt f$ yield the asserted bound on the additive commutator.

The state is a convex combination of $H\rho_0H^*$, with $H$ a product of the compressed unitaries. Its corresponding group product $h$ has length at most $4e(\beta)\exp(2K^{b_2})\log(2p)<e(b_3)$ since $\log p=O(K)$. For $1\ne g\in\mathcal B_{e(\beta)}$, the nonidentity $h^{-1}gh$ belongs to $\mathcal B_{e(b_4)}$. Comparing both terms with $U_{gh}\sqrt{\rho_0}$ as in [state](#30_models/7_density::lem::state) gives

$$
       \|(U_g H-H\sigma(h^{-1}gh))\sqrt{\rho_0}\|_2
             \ll e(b_3)R^{-250}\sqrt f\|\sqrt{\rho_0}\|\le R^{-140}.
$$

Consequently $\|(U_g-\zeta I)H\sqrt{\rho_0}\|_2^2\ge\eta/2$. This squared quantity is linear in $H\rho_0H^*$, proving the last assertion after averaging. $\blacksquare$

---

<a id="30_models/7_density::prop::gap"></a>`prop::gap` << [def::density](#30_models/7_density::def::density), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Proposition (A projection with a fixed trace gap).**
In a direct sum $\widetilde U$ of copies of the genuine action $U$ there is an orthogonal projection $Q_0$ of rank $p\le d_0\le5p$ such that

$$
 \begin{aligned}
 \|[\widetilde U_g,Q_0]_{\rm add}\|_2
      &\le \exp(-K^\beta)\sqrt{d_0} &&(g\in\mathcal B_{e(\beta)}),\\
 |\operatorname{tr}(Q_0\widetilde U_g)|
      &\le (1-1/640)d_0 &&(1\ne g\in\mathcal B_{e(\beta)}).
 \end{aligned}
$$

**Proof.**
In an eigenbasis of $\rho$ on $P_0$ write its eigenvalues as $a_i$ and put $w_i=\sqrt{p a_i}$. For a parameter $\theta\in[0,1]$ set

$$
       n_i=1+\sum_{j\ge0}2^{j+1}\mathbf1_{\{p a_i\ge2^{j+\theta}\}}.
$$

Below the first threshold $n_i=1$, and if the last crossed threshold is $2^{j+\theta}$ then $n_i=2^{j+2}-1$. Hence $p a_i\le2n_i$ and $n_i\le1+4p a_i$. Take $N=\max_i n_i\le1+4pR^{200}/f$ copies of $U$. On the $i$-th eigenvector retain the first $n_i$ copies in $Q_0$ and use zero outside $P_0$. Thus $p\le d_0=\sum_i n_i\le5p$. By [average](#30_models/7_density::lem::average) for nonidentity inputs and all unit scalars,

$$
 d_0^{-1}\|(\widetilde U_g-\zeta I)Q_0\|_2^2\ge
            (p/(2d_0))\|(U_g-\zeta I)\sqrt\rho\|_2^2\ge\eta/20 .
$$

Taking the minimum in $\zeta$ proves the trace gap $\eta/40$.

Set $\epsilon=\exp(-K^{b_1})$. Call an index a boundary index if $a_i>0$ and $\log_2(p a_i)$ lies within $\epsilon$ of $\theta+\mathbb Z$. Averaging $\theta$ uniformly gives a choice with total boundary mass $\sum a_i\le2\epsilon$ over these indices. Extend the basis to the full space, with $n_i=0$ on the additional basis vectors. Then

$$
         \|[\widetilde U_g,Q_0]_{\rm add}\|_2^2
                   =\sum_{i,j}|(U_g)_{ij}|^2|n_i-n_j|,
$$

since $|n_i-n_j|$ counts the copies retaining exactly one index.

For pairs inside $P_0$ with different multiplicities, consider the larger $w_i,w_j$. If its index is a boundary index, use $|n_i-n_j|\le4\max(w_i,w_j)^2$ and the row and column square sums of one to bound their total contribution by $O(p\epsilon)$. Otherwise a threshold between the two gives $|w_i-w_j|\gg\epsilon\max(w_i,w_j)$, including when one of them vanishes. By [average](#30_models/7_density::lem::average) this part costs at most

$$
 O\left(\epsilon^{-2}\sum_{i,j\text{ in }P_0}|(U_g)_{ij}|^2
                 |w_i-w_j|^2\right)
                       \ll p\epsilon^{-2}\exp(-2K^{b_2}).
$$

Pairs crossing the boundary of $P_0$ cost at most $N fR^{-500}\le8pR^{-300}$ by [separation](3_adaptive.md#30_models/3_adaptive::prop::separation). The sum is at most $d_0\exp(-2K^\beta)$ uniformly in the required $g$, completing the proof. $\blacksquare$
