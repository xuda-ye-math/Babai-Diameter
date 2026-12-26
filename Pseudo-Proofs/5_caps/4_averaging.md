---
namespace: 5_caps/4_averaging
imports:
  - 1_moments.md
  - 2_conjugacy.md
  - 3_posteriors.md
---

# Averaging over a family of caps

We use the same short test set for every translated vector. The averaging operator will almost fix a component of the vector and each short translate of that component. We first choose the cap separately for each distribution of translations.

---

<a id="5_caps/4_averaging::def::witness"></a>`def::witness` << [5_caps/3_posteriors::as::local_model](3_posteriors.md#5_caps/3_posteriors::as::local_model), [5_caps/3_posteriors::def::states](3_posteriors.md#5_caps/3_posteriors::def::states), [5_caps/2_conjugacy::def::test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets)

**Definition (A witness for each distribution).**
Under the local model assumption let $\gamma$ be a unit matrix vector, $t(\gamma)\le t\le 1$ and $p\ge2$ fixed. For a fixed $0<\zeta<1/100$, say that $(\gamma,t,p)$ satisfies the witness condition with tolerance $\zeta$ if for every probability $\sigma$ on $C_p$ some $x\in\mathcal X$ satisfies

$$
\left|\mathbb E_{g\in D} F_{\gamma^\sigma}(g^{-1}xg)\right|\ge(1-\zeta)t .
$$

Here $D=C_1$ has the uniform law. For every nonempty subset $E$ of a fixed ball $C_a$, put $M_E=|E|^{-1}\sum_{y\in E}\pi(y)$.

---

<a id="5_caps/4_averaging::lem::large_cap"></a>`lem::large_cap` << [def::witness](#5_caps/4_averaging::def::witness), [5_caps/3_posteriors::as::local_model](3_posteriors.md#5_caps/3_posteriors::as::local_model), [5_caps/3_posteriors::def::states](3_posteriors.md#5_caps/3_posteriors::def::states), [5_caps/2_conjugacy::def::test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets)

**Lemma (A large cap for a given translation law).**
For every fixed $0<\theta<1/100$ there exists $0<\zeta<1/100$ such that the following holds. Under the local model assumption and the witness condition with tolerance $\zeta$, for all sufficiently large $X$, each probability $\sigma$ on $C_p$ admits a set $E\subseteq C_3$ with

$$
|E|\ge e^{9h/10},\qquad
\|M_E\gamma^\sigma\|_2^2\ge(1-\theta)t .
$$

**Proof.**

1. **Many large inner products.**
   Choose $6\zeta<c_\theta$ from [two_moments](1_moments.md#5_caps/1_moments::lem::two_moments). Fix $\sigma$ and the corresponding $x$ in the witness condition. By [test_floor](3_posteriors.md#5_caps/3_posteriors::lem::test_floor), $t\ge e^{-2W}$. The fraction of $g\in D$ with $|F_{\gamma^\sigma}(g^{-1}xg)|\ge (1-2\zeta)t$ is at least $\zeta t$, by the bound one on absolute coefficients. This fraction is at least $X^{-20}$ for large $X$. By [test_bounds](2_conjugacy.md#5_caps/2_conjugacy::lem::test_bounds), some translate $Ak\subseteq C_3$ has the following property. For independent uniform $Y,Y'$ on it, write $U=\pi(Y)\gamma^\sigma$, $U'=\pi(Y')\gamma^\sigma$. One local multiplication gives

   $$
   \Pr\{|\langle U,U'\rangle|\ge (1-3\zeta)t\}\ge \exp(-o(h/W))=\exp(-o(m)).
   $$

   On the other hand, $|Ak|=e^h$, so [translated_moment](3_posteriors.md#5_caps/3_posteriors::lem::translated_moment) gives $\|\langle U,U'\rangle\|_{L^{2m}}\le t_0$, with $t_0=\min(1,(1+\zeta)t)$.

2. **Real directions.**
   Let $\omega$ be an independent uniform complex unit scalar and let $v$ be $\omega U$ viewed as a real vector, with the real part of the Hilbert–Schmidt inner product. For an independent copy $v'$, set $Z=\langle v,v'\rangle_{\mathbb R}$. Then $\|Z\|_{L^{2m}}\le t_0$ and integrating the phase gives

   $$
   \mathbb E Z^m
   =2^{-m}\binom{m}{m/2}\mathbb E|\langle U,U'\rangle|^m
   \ge \frac{((1-3\zeta)t)^m}{m+1}\exp(-o(m)).
   $$

   The equality follows by expanding the $m$th power of a cosine. The central binomial coefficient is the largest of the $m+1$ coefficients. Thus $\|Z\|_{L^m}\ge(1-6\zeta)t_0$ for large $X$. Apply [two_moments](1_moments.md#5_caps/1_moments::lem::two_moments) to get a real unit direction with squared projection exceeding $(1-\theta)t_0$ on probability greater than $e^{-m}$.

3. **Returning to group elements.**
   Fix a phase preserving this probability bound by averaging. Restrict to the more frequent sign of the projection. The retained indices $E\subseteq Ak$ have cardinality at least $e^{h-m}/2\ge e^{9h/10}$ since $m=o(h)$. Their mean has absolute projection at least $\sqrt{(1-\theta)t_0}$. Its squared norm equals $\|M_E\gamma^\sigma\|_2^2$, and $t_0\ge t$. $\blacksquare$

---

<a id="5_caps/4_averaging::lem::common_average"></a>`lem::common_average` << [def::witness](#5_caps/4_averaging::def::witness), [5_caps/3_posteriors::as::local_model](3_posteriors.md#5_caps/3_posteriors::as::local_model), [5_caps/3_posteriors::def::states](3_posteriors.md#5_caps/3_posteriors::def::states), [5_caps/2_conjugacy::def::test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets)

**Lemma (One average for every translate).**
Fix $0<\theta<1/100$ and use the corresponding $\zeta$ of [large_cap](#5_caps/4_averaging::lem::large_cap). Suppose the local model assumption and the witness condition for $(\gamma,t,p)$ with this $\zeta$ hold. For large $X$ there is a distribution on subsets $E\subseteq C_3$ of size at least $e^{9h/10}$ with the following properties. Put

$$
P=\mathbb E_E M_E^*M_E,\qquad P_k=\pi(k)^*P\pi(k),\qquad \gamma_1=P\gamma .
$$

Draw $E$ from this distribution, then take independent uniform $Y,Y'$ in $E$ and put $Z=Y^{-1}Y'$. We have $0\preceq P\preceq I$, $Z\in C_6$ and $\max_z\Pr(Z=z)\le e^{-9h/10}$. Uniformly for $k\in C_p$,

$$
\begin{aligned}
(1-\theta)t&\le\langle\gamma,P_k\gamma\rangle\le(1+o(1))t,\\
(1-4\theta)t&\le\|\gamma_1\|_2^2\le(1+o(1))t,\\
\|\gamma-\gamma_1\|_2^2&=1-t+O(\theta t),\\
\|P\pi(k)\gamma-\pi(k)\gamma_1\|_2^2+
\mathbb E\|(\pi(Z)-I)\pi(k)\gamma_1\|_2^2&\le 60\theta t .
\end{aligned}
$$

**Proof.**

1. **A distribution over sets.**
   Each eligible set $E$ defines a real vector indexed by $k\in C_p$, with entries $\|M_E\pi(k)\gamma\|_2^2$. Its scalar product with a probability $\sigma$ is $\|M_E\gamma^\sigma\|_2^2$. By [large_cap](#5_caps/4_averaging::lem::large_cap) the maximum of these scalar products is at least $(1-\theta)t$ for each $\sigma$.

   Hence the convex hull of these finitely many vectors contains a vector with all entries at least $(1-\theta)t$. To see this, if the hull and the closed upper orthant with that lower endpoint were disjoint, closest points $a$ in the hull and $b$ in the orthant would exist by compactness of the hull. The vector $b-a$ is nonnegative by coordinatewise nearest projection. Taking derivatives along segments from $a$ and $b$ shows that its maximum scalar product on the hull is attained at $a$, strictly below its minimum on the orthant at $b$. Normalizing the vector by the sum of its entries would contradict the probability bound.

   Use any convex combination representing the resulting vector for the law of $E$. This gives the lower bound for $\langle\gamma,P_k\gamma\rangle$. For the upper bound apply [translated_moment](3_posteriors.md#5_caps/3_posteriors::lem::translated_moment) to each $E$ with the point mass at $k$. The operator $P$ is a positive contraction since every $M_E$ is a contraction. The bound for the atoms of $Z$ follows by conditioning on $E,Y$. A single model multiplication also gives $\|\mathbb E\pi(Z)-P\|\le\epsilon$.

2. **Two observations of a common sample.**
   Fix two shifts $k_1,k_2\in C_p$, possibly equal. Independently of a uniform $U$ on $A$, draw two independent sets $E_1,E_2$ from the law just constructed and independent uniform $Y_i$ in $E_i$ given the sets. Observe

   $$
    \mathcal O=(E_1,E_2,L_1,L_2),\qquad L_i=Y_i k_i U^{-1}\in C_{4+p}.
   $$

   For prescribed sets, $U,L_1,L_2$ determine both $Y_i$. Each joint value of $U,L_1,L_2$ therefore has conditional probability at most $e^{-h-2(9h/10)}$. As in [translated_moment](3_posteriors.md#5_caps/3_posteriors::lem::translated_moment), summing this maximum over $L_1,L_2$ bounds the expected collision probability of two draws from the conditional law of $U$ given $\mathcal O$ by

   $$
    |C_{4+p}|^2 e^{-14h/5}\le e^{-4h/5+o(h)}\le e^{-h/2}.
   $$

   The expected squared norm of the conditional mean is the expected inner product for these draws. Hence [conditional_moment](3_posteriors.md#5_caps/3_posteriors::lem::conditional_moment) gives

   $$
    \xi=\mathbb E(\pi(U)\gamma\mid\mathcal O),\qquad
    \mathbb E\|\xi\|_2^2\le(1+o(1))t.
   $$

3. **Comparing the two estimates.**
   Put $B_i=\pi(L_i)^*M_{E_i}\pi(k_i)\gamma$ and $q_i=\langle\gamma,P_{k_i}\gamma\rangle$. Then

   $$
    \mathbb E\|B_i\|_2^2=q_i,\qquad
    \|\mathbb E(B_i\mid U)-\pi(U)P_{k_i}\gamma\|_2\le 2\epsilon.
   $$

   The first identity uses unitarity. For the second, replace $\pi(L_i)^*$ by $\pi(U)\pi(k_i)^*\pi(Y_i)^*$ and average $\pi(Y_i)^*M_{E_i}$ over $Y_i$ to obtain $M_{E_i}^*M_{E_i}$. Since $B_i$ is determined by $\mathcal O$,

   $$
    \mathbb E\langle\xi,B_i\rangle=\mathbb E\langle\pi(U)\gamma,B_i\rangle=q_i+O(\epsilon).
   $$

   Since $q_i\ge(1-\theta)t$ and $\epsilon=o(t)$ by [test_floor](3_posteriors.md#5_caps/3_posteriors::lem::test_floor), expanding the square and using the bound for the conditional mean gives

   $$
    \mathbb E\|B_i-\xi\|_2^2\le(\theta+o(1))t,\qquad
    \mathbb E\|B_1-B_2\|_2^2\le(4\theta+o(1))t.
   $$

   On the other hand, conditional independence given $U$ gives

   $$
    \mathbb E\|B_1-B_2\|_2^2
    =\|(P_{k_1}-P_{k_2})\gamma\|_2^2
      +\sum_{i=1}^2\bigl(q_i-\|P_{k_i}\gamma\|_2^2\bigr)+O(\epsilon).
   $$

   Each summand is nonnegative since $P_{k_i}$ is a positive contraction. Taking $k_1=k_2=k$ and then $k_1=1$, $k_2=k$ yields, for large $X$,

   $$
    0\le \langle\gamma,(P_k-P_k^2)\gamma\rangle\le 3\theta t,\qquad
    \|(P_k-P)\gamma\|_2^2\le 5\theta t.
   $$

4. **Uniform control of the component.**
   At $k=1$ the first bound gives $\|\gamma_1\|_2^2\ge(1-4\theta)t$. The upper bound follows from $\|\gamma_1\|_2^2\le\langle\gamma,P\gamma\rangle$. Expanding $\|\gamma-P\gamma\|_2^2$ gives the estimate for the remainder.

   Write $u=P\pi(k)\gamma$ and $v=\pi(k)\gamma_1$. Then $\|u-v\|_2^2\le5\theta t$. Since $P^2(I-P)\preceq P-P^2$, we also have

   $$
   \begin{aligned}
   \mathbb E\|(\pi(Z)-I)u\|_2^2
   &\le 2\langle u,(I-P)u\rangle+2\epsilon\|u\|_2^2\\
   &\le 2\langle\gamma,(P_k-P_k^2)\gamma\rangle+2\epsilon
   \le 7\theta t .
   \end{aligned}
   $$

   Replacing $u$ by $v$ gives at most $14\theta t+8\|u-v\|_2^2$ by the bound two on $\|\pi(Z)-I\|$. Adding the squared distance between $u$ and $v$ proves the claimed estimate. $\blacksquare$
