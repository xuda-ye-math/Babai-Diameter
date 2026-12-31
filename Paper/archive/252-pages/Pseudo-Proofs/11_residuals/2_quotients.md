---
namespace: 11_residuals/2_quotients
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../6_local/2_trace.md
  - ../6_local/3_chains.md
  - ../10_scales/1_parameters.md
  - ../10_scales/2_mother.md
  - 1_generation.md
---

# Models on centralizer quotients

Conjugation on the matrix space of the original model detects elements outside a centralizer. We discretize a state on this one space by spectral projections. We retain the embeddings of all the resulting summands to compare data from different groups.

---

<a id="11_residuals/2_quotients::as::ambient"></a>`as::ambient` << [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [10_scales/2_mother::def::mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother)

**Assumption (Fixed data of the original group).**
Under the sequence assumption use one original model and cutoff with $a=b=10^7$. Write $d=d_*$ when referring to its dimension, $\epsilon=P^{-10^7}$, and set $u_0=P^{100000}$. Write

$$
 \mathcal H=\operatorname{End}(\mathbb C^d),\qquad
 L_x A=\pi_*(x)A\pi_*(x)^*,\qquad v_x=d^{-1/2}\pi_*(x).
$$

Here $\mathcal H$ has the Hilbert–Schmidt inner product, $L_x$ is unitary and $v_x$ is a unit vector whenever $x$ is in the original domain. The operators $L_x$ have product error at most $2\epsilon$ by expanding the two outer factors. For $v\in\mathcal H$, the operator $vv^*$ on $\mathcal H$ sends $A$ to $v\langle v,A\rangle$.

---

<a id="11_residuals/2_quotients::def::quotient"></a>`def::quotient` << [as::ambient](#11_residuals/2_quotients::as::ambient), [11_residuals/1_generation::def::residual](1_generation.md#11_residuals/1_generation::def::residual), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Definition (Admissible quotients and original length).**
Let $U\le H\le G$. Put

$$
 D=\mathcal P(H),\qquad N=C_H(D),\qquad Q=H/N,\qquad q(x)=xN\quad(x\in H).
$$

Call these data admissible if

$$
 D=\mathcal P(U)\ne1,\qquad H=UN,\qquad
 U=\langle U\cap B_{P^6}\rangle .
$$

Write $\overline D=q(D)$. For $x\in H$ use $|x|=|x|_S$. For $\bar x\in Q$ put $|\bar x|=\min_{q(x)=\bar x}|x|$. Thus the balls are $\Omega_t=H\cap B_t$ and $q(\Omega_t)$ respectively. On a subgroup we restrict this length. Both families are increasing balls, by taking inverses and products of representatives. When discussing several quotients attach their group as a subscript. Throughout the following arguments in this section the quotient data are admissible.

---

<a id="11_residuals/2_quotients::lem::ensemble"></a>`lem::ensemble` << [as::ambient](#11_residuals/2_quotients::as::ambient), [def::quotient](#11_residuals/2_quotients::def::quotient), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Lemma (A state on the original matrix space).**
There is a probability law on $D\cap B_{P^{600000}}$ such that the state $\rho=\mathbb E_u v_u v_u^*$ has, for every $x\in\Omega_{3u_0}$, the following properties.

$$
\begin{aligned}
 \|L_x\rho L_x^*-\rho\|_1 &\le P^{-300000},\\
 \operatorname{tr}\rho (L_x-I)^*(L_x-I)&\le 4\epsilon^2
                   && (x\in N),\\
 |\operatorname{tr}(\rho L_x)|&\le 1-\gamma_*/2+3\epsilon
                   && (x\notin N).
\end{aligned}
$$

**Proof.**
By [generation](1_generation.md#11_residuals/1_generation::lem::generation) the group $D$ has generators in $B_{P^6 Y^{O(1)}}\subset B_{P^7}$, by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). We may choose $z_1,\ldots,z_l$ among them with $l<Y$, by part 1 of [short_closure](../1_foundations/1_notation.md#1_foundations/1_notation::lem::short_closure) and $h(G)<Y\log2$.

Give $z=z_1^{e_1}\cdots z_l^{e_l}$ independent fair bits $e_i$. For each $g\in H$ and $x\in H\setminus N$ there is a first index $i$ with $[x,z_i^g]\ne1$ since $D$ is normal in $H$. Condition on all bits other than $e_i$. The right difference of the two possible products $z^g$ is $z_i^g$ conjugated by a prefix commuting with $x$, up to inversion. They cannot both commute with $x$. Hence

$$
         \Pr_z([x,z^g]\ne1)\ge\tfrac12 .
$$

There is some $3u_0\le t\le P^{500000}$ with

$$
                |\Omega_{t+3u_0}|\le(1+P^{-350000})|\Omega_t|.
$$

Otherwise the increments of $h(\Omega_t)$ on successive multiples of $3u_0$ would sum to at least a constant times $P^{50000}$, contradicting $h(H)\le X\le Y=P^{o(1)}$. Take $g$ uniform on $\Omega_t$, independent of the bits, and put $u=z^g$. Its length is at most $2t+YP^7<P^{600000}$. This bound also leaves room for all the products below in the original model.

For $x\in\Omega_{3u_0}$, the laws of $xg$ and $g$ have $\ell^1$ distance at most $2P^{-350000}$ by containment of the two supports in $\Omega_{t+3u_0}$. Local multiplication gives

$$
       \|L_xv_u-v_{xux^{-1}}\|_2\le2\epsilon .
$$

Two unit vectors give rank-one projections at trace norm distance at most twice their distance by [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement). Replacing $xg$ by $g$ in law therefore gives the first bound. For $x\in N$ we have $xux^{-1}=u$, giving the second bound upon squaring and averaging. In the remaining case

$$
 \langle v_u,L_xv_u\rangle
   = d^{-1}\operatorname{tr}\pi_*(u^{-1}xux^{-1}) + e,\qquad |e|\le3\epsilon .
$$

At least half the probability mass gives a nonidentity argument of $\pi_*$. The absolute trace gap in [mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother) yields the last bound. $\blacksquare$

---

<a id="11_residuals/2_quotients::prop::quotient_model"></a>`prop::quotient_model` << [as::ambient](#11_residuals/2_quotients::as::ambient), [def::quotient](#11_residuals/2_quotients::def::quotient), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [6_local/2_trace::def::trace_gap](../6_local/2_trace.md#6_local/2_trace::def::trace_gap), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Proposition (A direct sum on the quotient).**
On $q(\Omega_{u_0})$ there is a local unitary model $\tau=\bigoplus_j\tau_j$ of dimension $p$, with

$$
       |p-d^6|\le d^2,\qquad
       \text{error}\le P^{-20000},\qquad
       \text{absolute trace gap}\ge\gamma_*/4.
$$

Each summand comes with an isometry $I_j$ into $\mathcal H$. For $\rho$ from [ensemble](#11_residuals/2_quotients::lem::ensemble) they satisfy

$$
 \left\|d^{-6}\sum_j I_j I_j^*-\rho\right\|_1\le d^{-4},\qquad
 \|L_x I_j-I_j\tau_j(qx)\|\le P^{-20000}
                     \quad(x\in\Omega_{u_0}).
$$

The latter inequality holds for every representative in the specified range.

**Proof.**

1. **Spectral projections.** Put $a=d^2$ and $B=a^3$. For $1\le j\le B$ choose $\theta_j$ in the middle third of $[(j-1)/B,j/B]$ at distance at least $1/(10Ba)$ from the spectrum of $\rho$. The excluded intervals have total length at most $1/(5B)$. Let $P_j$ project onto the spectral subspace of $\rho$ for eigenvalues at least $\theta_j$ and let $I_j$ be its inclusion. Omit zero summands. We have

   $$
     P_j\preceq3B\rho,\qquad
     \left\|B^{-1}\sum_j P_j-\rho\right\|_1\le a/B .
   $$

   Indeed $\theta_j\ge1/(3B)$ and every eigenvalue is rounded with error at most $1/B$. Taking traces gives the bound on $p=\sum_j\operatorname{rank}P_j$.

2. **Compression.** In an eigenbasis of $\rho$, each entry of $L_x$ across a cut is bounded by the corresponding absolute commutator entry divided by the spectral gap. By [ensemble](#11_residuals/2_quotients::lem::ensemble) and the norm bound by $a$ times the largest entry,

   $$
     \|[P_j,L_x]_{\rm add}\|
       \le 5Ba^2P^{-300000}\le P^{-200000}=:\zeta
                          \quad(x\in\Omega_{3u_0}).
   $$

   Here $[A,B]_{\rm add}=AB-BA$, and $d\le Y^2=P^{o(1)}$. By [polar](../1_foundations/1_notation.md#1_foundations/1_notation::lem::polar), the unitary polar factors $T_j(x)$ of $I_j^*L_x I_j$ have product error at most $2\epsilon+4\zeta^2$ on that domain. They preserve identity and inversion, and

   $$
      \|T_j(x)-I_j^*L_x I_j\|\le\zeta^2,\qquad
      \|L_x I_j-I_jT_j(x)\|\le \zeta+\zeta^2 .
   $$

   If $x\in N$, positivity and the kernel estimate in [ensemble](#11_residuals/2_quotients::lem::ensemble) give

   $$
     \|(L_x-I) I_j\|^2\le
       \operatorname{tr}P_j(L_x-I)^*(L_x-I)
                  \le12B\epsilon^2 .
   $$

   Thus $\|T_j(x)-I\|\le P^{-300000}$. For $x\notin N$ we have

   $$
    \left|p^{-1}\sum_j\operatorname{tr}T_j(x)
     -\frac Bp\operatorname{tr}(\rho L_x)\right|
                      \le\zeta^2+a/p.
   $$

   Since $d\ge W^{10}$, the normalized trace has modulus at most $1-\gamma_*/3$ for all sufficiently large indices.

3. **Descent.** Choose representatives $x\in\Omega_{u_0}$ for the quotient ball, taking $1$ at the identity and inverse representatives on inverse pairs of distinct elements. Use $T_j(x)$ on those elements. For a nontrivial involution we have $x^2\in N\cap\Omega_{2u_0}$, so

   $$
            \|T_j(x)^2-I\|\le 2P^{-300000}.
   $$

   Round each eigenvalue to the closer of $1,-1$ in each block. This changes the operator norm by at most $2P^{-300000}$, since $\min\{|z-1|,|z+1|\}\le |z^2-1|$ on the unit circle. Denote the resulting values by $\tau_j$.

   For representatives $x,y,v$ with $q(xy)=qv$, apply the product rule twice to $v^{-1}xy\in N\cap\Omega_{3u_0}$. Before rounding, $\|T_j(x)T_j(y)-T_j(v)\|\le P^{-300000}+2(2\epsilon+4\zeta^2)$. The three rounding costs still leave error at most $P^{-20000}$ and the trace gap remains at least $\gamma_*/4$. Applying the same argument to two lifts with the same image gives $\|\tau_j(qx)-T_j(x)\|\le 4P^{-300000}$ even for the unchosen lift $x$. This and the compression estimate imply the asserted approximate intertwining. $\blacksquare$

---

<a id="11_residuals/2_quotients::lem::embed"></a>`lem::embed` << [as::ambient](#11_residuals/2_quotients::as::ambient), [def::quotient](#11_residuals/2_quotients::def::quotient), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Transferring a state).**
Let $\omega\preceq CI/p$ be a state on the direct sum in [quotient_model](#11_residuals/2_quotients::prop::quotient_model). With its diagonal blocks $\omega_{jj}$ put

$$
                  \sigma=\sum_j I_j\omega_{jj} I_j^* .
$$

This is a state on $\mathcal H$ satisfying $\sigma\preceq 2C\rho+E$ for some $E\succeq0$ with $\operatorname{tr} E\le2Cd^{-4}$. If $x_1,\ldots,x_l\in\Omega_{u_0}$ and all partial products of the $q x_i$ lie in $q(\Omega_{u_0})$, then

$$
 \left|\operatorname{tr}(\sigma L_{x_1}\cdots L_{x_l})
        -\operatorname{tr}(\omega\tau(q(x_1\cdots x_l)))\right|
          \le 2lP^{-20000}.
$$

**Proof.**
The trace is the sum of the diagonal block traces, hence one, even if the images of the inclusions overlap. With $A=d^{-6}\sum_j I_jI_j^*$ we have $\sigma\preceq (Cd^6/p)A\preceq2CA$. Take $E=2C(A-\rho)_+$ and use the trace norm estimate in [quotient_model](#11_residuals/2_quotients::prop::quotient_model). For the word estimate move $I_j$ through the product one letter at a time. This costs at most $lP^{-20000}$ in operator norm, and multiplying the quotient matrices costs at most that much again. In the trace each bound is multiplied by $\operatorname{tr}\omega_{jj}$. The weights sum to one. $\blacksquare$

---

<a id="11_residuals/2_quotients::cor::amplification"></a>`cor::amplification` << [as::ambient](#11_residuals/2_quotients::as::ambient), [def::quotient](#11_residuals/2_quotients::def::quotient), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [6_local/2_trace::def::trace_gap](../6_local/2_trace.md#6_local/2_trace::def::trace_gap)

**Corollary (A separated auxiliary model).**
On $q(\Omega_{u_0})$ one can also take a model of dimension $d'\le Y^{C_d}$, error at most $P^{-10000}$ and absolute trace gap at least $1/2$, for an absolute integer $C_d$. Every nonidentity element in that ball has operator distance at least one from every unit scalar.

**Proof.**
Choose a fixed integer $k$ with $(1-\gamma_*/4)^k\le1/2$. Take the $k$-fold tensor power of a separate copy of the model in [quotient_model](#11_residuals/2_quotients::prop::quotient_model). Normalized traces multiply and the error is at most $kP^{-20000}$ by telescoping. Since $p\le 2Y^{12}$ we can take $C_d=13k$. For each unit scalar $\alpha$ and nonidentity image matrix $T$ the normalized squared Hilbert–Schmidt distance to $\alpha I$ is $2-2\operatorname{Re}(\bar\alpha\operatorname{tr}T)/d'\ge1$, which is at most the squared operator distance. $\blacksquare$

---

<a id="11_residuals/2_quotients::def::limit"></a>`def::limit` << [as::ambient](#11_residuals/2_quotients::as::ambient)

**Definition (A common chain bound).**
Write $\gamma=\gamma_*/4$ and fix

$$
              M=\left\lceil 10^6\gamma^{-2} W\right\rceil .
$$

All chain tests below use ordinary commutators in the group.

---

<a id="11_residuals/2_quotients::lem::chains"></a>`lem::chains` << [as::ambient](#11_residuals/2_quotients::as::ambient), [def::quotient](#11_residuals/2_quotients::def::quotient), [def::limit](#11_residuals/2_quotients::def::limit), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Uniform short centralizer chains).**
Work either in the original group or in any admissible quotient. Intersecting a subset of the original length ball of radius $P^{100}$ successively with centralizers of elements in that ball gives fewer than $M$ strict drops, in any order. The same statement holds upon restriction to subgroups.

**Proof.**
Use the original data or [quotient_model](#11_residuals/2_quotients::prop::quotient_model), in both cases with gap at least $\gamma$, error at most $P^{-20000}$ and dimension at most $2Y^{12}$. The first $M$ strict drops would have all needed products in length $(2+4M)P^{100}\le u_0$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Thus [short_chain](../6_local/3_chains.md#6_local/3_chains::lem::short_chain) gives

$$
                M\le256\gamma^{-2}\log(2Y^{12})< M ,
$$

a contradiction. Restriction amounts to reducing the sets of candidates and tests. $\blacksquare$
