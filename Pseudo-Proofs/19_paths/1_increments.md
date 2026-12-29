---
namespace: 19_paths/1_increments
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
---

# A Gaussian comparison from one displacement increment

The group acts by exact orthogonal transformations. We average a small orbit neighborhood before comparing Gaussian densities. Counting the entire translated neighborhood in that comparison will give an estimate in terms of the logarithm of a ratio of two ball sizes.

---

<a id="19_paths/1_increments::as::increment"></a>`as::increment` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)

**Assumption (The scale and the action).**
Let $R\to\infty$ and let $1\le m\le R^{.001}$ be an integer. Let $Q$ be a finite group acting orthogonally by $g\mapsto U_g$ on a finite-dimensional real Euclidean space $E$. Use the same matrices on its complexification for spectral estimates, with the unnormalized Hilbert–Schmidt norm<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>. For $v\in E$ set

$$
 L_g=U_g-I,\qquad \ell_w(g)=\|L_gw\|,\qquad
 D_t=\{g\in Q:\ell_v(g)\le t\},\qquad f=h(D_1).
$$

Thus for a center $p$ and a physical radius $r>0$ we can take $v=p/r$, in which case $D_t$ is defined by $\ell_p(g)\le rt$. Write

$$
 S_0=D_{R^{1134}},\quad n_0=|S_0|,\quad D_+=D_{R^{1154}},\qquad
 J=h(D_+)-h(S_0).
$$

Assume $\log 2\le J\le .001f$. Throughout, all bounds hold for sufficiently large $R$ uniformly in these data, including the dimension of $E$ and the size of $v$. By the displacement identities<sup>[displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)</sup>, $\ell_w$ is subadditive and invariant under inversion. We also have $|\ell_w(g)-\ell_v(g)|\le 2\|w-v\|$ since $\|L_g\|\le 2$.

---

<a id="19_paths/1_increments::def::comparison"></a>`def::comparison` << [as::increment](#19_paths/1_increments::as::increment)

**Definition (Averaged orbit and comparison regions).**
Use the following parameters throughout the construction.

$$
 \rho=R^{1135},\qquad T=R^{1153},\qquad L=R^{1153.5},\qquad
 \Lambda=R^{2289},\qquad \xi=10^{-5}/m,\qquad c=1+\xi .
$$

A center $w\in E$ is eligible if

$$
 \|w-v\|\le T,\qquad \max_{h\in S_0}\ell_w(h)\le\rho .
$$

At such a center form the orbit average and the polytope

$$
 \begin{aligned}
 w^\circ &=n_0^{-1}\sum_{h\in S_0}U_hw,\qquad
 b_g=U_gw^\circ-w^\circ,\qquad A_u=\{g:\|b_g\|\le u\},\\
 \mathcal K&=\operatorname{conv}\{U_g w^\circ:g\in A_L\}.
 \end{aligned}
$$

We have $\|w^\circ-w\|\le\rho$ by averaging, and $\|b_h\|\le 3\rho$ for $h\in S_0$ by the center comparison in [increment](#19_paths/1_increments::as::increment). In particular $w^\circ\in\mathcal K$.

For $\tau\in\mathbb R$ define the closed convex region

$$
 \mathcal D_\tau=\{z\in E:\langle z,b_g\rangle
       \le e^\tau(\|b_g\|^2+\Lambda)\text{ for all }g\in A_L\}.
$$

It has $0$ in its interior since the constraints are finite and strict there. These regions increase with $\tau$ and satisfy $\mathcal D_\tau=e^\tau\mathcal D_0$. We use the interval of $\tau$ given by

$$
 a=e^\tau=\frac{\xi}{4c\sigma},\qquad
                 R^{1150}\le\sigma\sqrt J\le R^{1151}.
$$

Its length is $\log R$.

---

<a id="19_paths/1_increments::lem::gaussian"></a>`lem::gaussian` << [as::increment](#19_paths/1_increments::as::increment), [def::comparison](#19_paths/1_increments::def::comparison)

**Lemma (Simultaneous bounds for translated averages).**
At an eligible center $w$, for a standard real Gaussian $Z$ in $E$, set

$$
 \theta_{g,h}=\frac{\langle Z,U_gw-U_hw\rangle}{\|U_gw-U_hw\|},\qquad
 \mathcal W=\log\left(n_0^{-2}\sum_{g,h\in D_+} e^{\theta_{g,h}^2/4}\right)
$$

with zero ratio for coincident points. Then $\mathcal W\ge0$, $\mathbb E\mathcal W\ll J$, and $\Pr(\mathcal W>JR)\le e^{-JR/2}$. For every realization,

$$
 \begin{aligned}
 |\langle Z,b_g\rangle|
   &\le2\sqrt{\mathcal W}(\|b_g\|+4\rho) &&(g\in A_{L+3T}),\\
 |\langle Z,U_g b_h\rangle|
   &\le6\rho\sqrt{\mathcal W} &&(g\in A_T,\ h\in S_0).
 \end{aligned}
$$

**Proof.**
Each nonzero direction gives a standard one-dimensional Gaussian, so $\mathbb E \exp(\theta_{g,h}^2/4)=\sqrt2$ in that case by the Gaussian integral. Thus

$$
 \mathcal W\ge2J,\qquad
 \mathbb E e^{\mathcal W}\le \sqrt2 e^{2J}.
$$

Jensen's and Markov's inequalities give the claimed bounds since $J\ge\log 2$. If $B,C\subseteq D_+$ each have $n_0$ elements, Jensen's inequality on $B\times C$ gives

$$
 \frac1{n_0^2}\sum_{g\in B,\ h\in C}\theta_{g,h}^2\le4\mathcal W .
$$

By Cauchy–Schwarz the absolute inner product of $Z$ with the difference of the two orbit averages of $w$ is at most $2\sqrt{\mathcal W}$ times the maximum distance between points from the two sets. This is a pointwise estimate for all pairs of sets, allowing overlap and repeated orbit points with different labels.

For $g\in A_{L+3T}$ we have $\ell_v(g)\le \|b_g\|+2(T+\rho)$ by [increment](#19_paths/1_increments::as::increment) and [comparison](#19_paths/1_increments::def::comparison). Hence $gS_0^2\subseteq D_+$ since $L+10T<R^{1154}$. Take $B=gS_0$, $C=S_0$. The difference of averages is $b_g$, and every point in either set is within $2\rho$ of its respective average. This proves the first estimate.

For $g\in A_T$ and $h\in S_0$ take $B=ghS_0$, $C=gS_0$. The difference of averages is $U_g b_h$. Canceling $U_g$, the distances are bounded by $\ell_w(h)+\ell_w(k)+\ell_w(l)\le3\rho$ for $k,l\in S_0$. This proves the second estimate. $\blacksquare$

---

<a id="19_paths/1_increments::lem::likelihood"></a>`lem::likelihood` << [as::increment](#19_paths/1_increments::as::increment), [def::comparison](#19_paths/1_increments::def::comparison)

**Lemma (Gaussian mass with a tolerance).**
Let $Z$ be a standard Gaussian in $E$. At every eligible center and for every $\tau$ in the indicated interval,

$$
                     \Pr(Z\in\mathcal D_\tau)\ge e^{-2J}.
$$

**Proof.**

1. **The maximizing label.**
   Write $\varphi_g$ for the Gaussian density with mean $2aU_gw^\circ$ and covariance $I$, where $a=e^\tau$. For $Y=2aw^\circ+Z$ choose a maximizing label $q$ for $\varphi_q(Y)$ over $A_{3T}$, breaking ties by a fixed order. The equality of the lengths of the orbit points yields

   $$
   \log\frac{\varphi_g(Y)}{\varphi_1(Y)}
      =2a\langle Y,b_g\rangle
      =2a\big(\langle Z,b_g\rangle-a\|b_g\|^2\big).
   $$

   The range of $\sigma$ and $m\le R^{.001}$ give

   $$
      aT\ge \frac{10^{-5}}{4c}R^{1.999}\sqrt J
          \ge R^{1.99}\sqrt J,\qquad
      a^2\Lambda\le JR^{-11}.
   $$

   Call the observation good if $\mathcal W\le JR$ for the noise $Z=Y-2aw^\circ$. On this event, by [gaussian](#19_paths/1_increments::lem::gaussian), every $g\in A_L$ with $\|b_g\|>T$ satisfies

   $$
    \langle Z,b_g\rangle\le 2\sqrt{JR}(\|b_g\|+4\rho)<a\|b_g\|^2 .
   $$

   Consequently $q\in A_T$, since $3T\le L$ and the identity is a candidate. All constraints from $A_L\setminus A_T$ in [comparison](#19_paths/1_increments::def::comparison) hold on this event.

2. **Neighbors of the maximizer.**
   For $h\in S_0$ put $k=qh$. We have $k\in A_{2T}$ since $\|b_h\|\le3\rho$. Also

   $$
    |\langle w^\circ,U_q b_h\rangle|
    \le \|U_q^*w^\circ-w^\circ\|\|b_h\|+|\langle w^\circ,b_h\rangle|
    \le 3T\rho+9\rho^2/2.
   $$

   Here $2\langle w^\circ,b_h\rangle=-\|b_h\|^2$. On the same event the second estimate of [gaussian](#19_paths/1_increments::lem::gaussian) gives

   $$
    \begin{aligned}
    0\le\log\frac{\varphi_q(Y)}{\varphi_k(Y)}
     &=-2a\langle Y,U_q b_h\rangle\\
     &\le4a^2(3T\rho+9\rho^2/2)+12a\rho\sqrt{JR}
      \le 2a^2\Lambda .
    \end{aligned}
   $$

   For the last inequality divide by $a^2$ and use $T\rho=R^{2288}$ and $\rho\sqrt{JR}/a\le R^{2286.51}$. For every $g\in A_T$ we have $kg\in A_{3T}$ by subadditivity at $w^\circ$. Thus $\varphi_{kg}(Y)\le\varphi_q(Y)$, and

   $$
    2a\left(\langle U_k^*Y-2aw^\circ,b_g\rangle-a\|b_g\|^2\right)
      =\log\frac{\varphi_{kg}(Y)}{\varphi_k(Y)}\le2a^2\Lambda .
   $$

   This is the reason for the additive tolerance $\Lambda$ in the constraints.

3. **Integration over the rotated observations.**
   Let $p_T$ be the probability that standard noise satisfies all the constraints from $A_T$. Write $E_k$ for the set of observations $y$ for which $U_k^*y-2aw^\circ$ satisfies them. By orthogonal invariance $\int_{E_k}\varphi_k(y)\,dy=p_T$. At every good observation the $n_0$ distinct labels $k\in qS_0$ found above all contribute to

   $$
    \sum_{k\in A_{2T}}\mathbf1_{E_k}(Y)\varphi_k(Y)
      \ge n_0 e^{-2JR^{-11}}\varphi_1(Y),
   $$

   since $\varphi_q(Y)\ge\varphi_1(Y)$. Integration over the good set and the tail estimate of [gaussian](#19_paths/1_increments::lem::gaussian) give

   $$
     |A_{2T}|p_T\ge n_0 e^{-2JR^{-11}}(1-e^{-JR/2}).
   $$

   Now $A_{2T}\subseteq D_+$ by $\ell_v(g)\le\|b_g\|+2(T+\rho)$. Hence $|A_{2T}|\le n_0e^J$. The constraints from $A_L\setminus A_T$ fail with probability at most $e^{-JR/2}$ by step 1. We obtain

   $$
    \begin{aligned}
    \Pr(Z\in\mathcal D_\tau)
      &\ge e^{-J(1+2R^{-11})}(1-e^{-JR/2})-e^{-JR/2}\\
      &\ge e^{-5J/4}(1-e^{-6J}-e^{-19J/4})\ge e^{-2J}.
    \end{aligned}
   $$

   The final bound uses $J\ge\log 2$, so the parenthesis is at least $1-2^{-6}-2^{-19/4}>2^{-3/4}$. $\blacksquare$
