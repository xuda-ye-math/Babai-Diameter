---
namespace: 8_moments/2_mixture
imports:
  - ../4_caps/1_moments.md
  - 1_tests.md
---

# Reducing the coefficients while keeping the state density bounded

Start with a state having an absolute coefficient gap on the retained differences. If averaging its conjugates does not reduce the maximum coefficient sufficiently, first mix in a residual component. The relative increase in density is at most a constant times the current maximum coefficient. These costs are summable. The lemmas below hold for all sufficiently large indices, uniformly for each fixed density bound.

---

<a id="8_moments/2_mixture::def::averages"></a>`def::averages` << [8_moments/1_tests::as::screen](1_tests.md#8_moments/1_tests::as::screen), [8_moments/1_tests::def::density](1_tests.md#8_moments/1_tests::def::density), [8_moments/1_tests::def::retained](1_tests.md#8_moments/1_tests::def::retained)

**Definition (Admissible averages).**
Use the balls, map and moment order from [retained](1_tests.md#8_moments/1_tests::def::retained). A subset $E\subseteq C_3$ is admissible if $|E|\ge e^{H-p}/2$. Put

$$
           M_E=|E|^{-1}\sum_{y\in E}\pi(y),\qquad B_E=M_E^*M_E.
$$

Each $M_E$ is a contraction and each $B_E$ a positive semidefinite contraction. For a unit matrix vector $v$ let $\mathsf T(v)$ be the horizontal concatenation of $\pi(g)v/\sqrt{|D|}$ over $g\in D$. It is a unit matrix vector with

$$
 \mathsf T(v)\mathsf T(v)^*=\mathbb E_{g\in D}\pi(g)vv^*\pi(g)^*,
 \qquad \beta(\mathsf T(v))\le\beta(v).
$$

The expectation is uniform. The density estimate follows from convexity and unitary invariance of the operator norm.

For a fixed $0<c<1$ put $\delta=c^2/10^8$ and $\theta=\delta/100$. Fix $0<\zeta<\theta$ with $3\zeta<c_\theta$ from [two_moments](../4_caps/1_moments.md#4_caps/1_moments::lem::two_moments), and put $\eta=\zeta/4$.

---

<a id="8_moments/2_mixture::lem::cap"></a>`lem::cap` << [def::averages](#8_moments/2_mixture::def::averages), [8_moments/1_tests::as::screen](1_tests.md#8_moments/1_tests::as::screen), [8_moments/1_tests::def::density](1_tests.md#8_moments/1_tests::def::density), [8_moments/1_tests::def::retained](1_tests.md#8_moments/1_tests::def::retained), [8_moments/1_tests::as::fibers](1_tests.md#8_moments/1_tests::as::fibers)

**Lemma (An average for one vector).**
Assume the volume, error and fiber bounds. Suppose $e^{-2w}\le t\le1$ and $v$ is a unit matrix vector of bounded density. If $t(v)\le 10t/c$ and $t(\mathsf T(v))\ge(1-\eta)t$, some admissible $E$ satisfies

$$
                     \|M_E v\|_2^2\ge(1-2\theta)t .
$$

**Proof.**

1. **From conjugates to pairs.**
   Choose $x\in\mathcal X$ realizing $t(\mathsf T(v))$, which is positive. Expanding the concatenation in [averages](#8_moments/2_mixture::def::averages) gives

   $$
   \begin{aligned}
    (1-\eta)t
     &\le\left|\mathbb E_{g\in D}\langle v,\pi(g)^*\pi(x)\pi(g)v\rangle\right|\\
     &\le \left|\mathbb E_{g\in D} F_v(g^{-1}xg)\right|+O(\epsilon).
   \end{aligned}
   $$

   Indeed $x\in V_2$ and $g\in C_1$, so $xg$ and $g^{-1}xg$ lie in $C_4$. Apply [screen](1_tests.md#8_moments/1_tests::as::screen) first to $x,g$ and then to $g^{-1},xg$, each time on $v$. Since $\epsilon=o(t)$, the mean modulus of the coefficients is at least $(1-\zeta/3)t$. Each modulus is at most one. Hence a fraction at least $\zeta t/6\ge e^{-4w}$ of the $g$ have modulus at least $(1-\zeta/2)t$.

   Apply [test_probabilities](1_tests.md#8_moments/1_tests::lem::test_probabilities) to this subset. There is a translate $Ak\subseteq C_3$ on which independent uniform samples $Y,Y'$ give

   $$
   Z=|\langle\pi(Y)v,\pi(Y')v\rangle|,\qquad
                 \Pr\{Z\ge (1-2\zeta/3)t\}\ge e^{-o(p)} .
   $$

   Here $Y^{-1}Y'\in C_6$ and one multiplication on $v$ bounds the difference between $Z$ and $|F_v(Y^{-1}Y')|$ by $O(\epsilon)=o(t)$.

2. **Comparing two even moments.**
   Choose a fixed integer $J$ with $(1-\zeta)^{-J}>100/c$. Put $m_0=2\lfloor p/2^{J+1}\rfloor$, so $m_0\asymp p$ and $2^J m_0\le p$. The probability bound gives $\|Z\|_{L^{m_0}}\ge(1-2\zeta/3)t e^{-o(p)/m_0}\ge(1-\zeta)t$. Apply [translated](1_tests.md#8_moments/1_tests::lem::translated) with identity translation and $u=\max\{t(v),e^{-3w}\}$. The maximum point mass is $e^{-H}$. We obtain

   $$
     (1-\zeta)t\le\|Z\|_{L^{m_0}}\le\|Z\|_{L^{2^Jm_0}}
        \le\|Z\|_{L^p}\le (1+o(1))10t/c .
   $$

   At some $m=2^i m_0$, $0\le i<J$, we must have $\|Z\|_{L^m}\ge(1-\zeta)s$ with $s=\|Z\|_{L^{2m}}$. Otherwise the ratio of the last to the first norm in the doubling sequence would exceed $100/c$, although it is at most $(1+o(1))10/(c(1-\zeta))$.

3. **A cap and an average.**
   Multiply each sampled vector by an independent uniform complex phase and take the underlying real vectors, with the real part of the Hilbert–Schmidt inner product. Call their inner product $Z_0$. Its $2m$-norm is at most $s$. Integrating the cosine over the phase difference gives

   $$
   \mathbb E|Z_0|^m
      =\mathbb E Z^m\int_0^{2\pi}\left(\frac{e^{i\varphi}+e^{-i\varphi}}{2}\right)^m
                              \frac{\mathrm d\varphi}{2\pi}
      =2^{-m}\binom{m}{m/2}\mathbb E Z^m\ge\frac{\mathbb E Z^m}{m+1}.
   $$

   Only the constant term survives, and the middle binomial coefficient is the largest. Since $m\to\infty$, the $m$-norm is at least $(1-2\zeta)s$. Now $0<s\le1$ and $2\zeta<c_\theta$. By [two_moments](../4_caps/1_moments.md#4_caps/1_moments::lem::two_moments) some real unit direction has squared projection greater than $(1-\theta)s$ with probability greater than $e^{-m}$ for a single phased sample.

   Fix a phase for which this probability over $Y$ alone exceeds $e^{-m}$. Keep the more frequent sign of the projection among the successful samples. This gives $E\subseteq Ak$ with $|E|\ge e^{H-m}/2\ge e^{H-p}/2$. The component of the phased average in that direction has modulus at least $\sqrt{(1-\theta)s}$. Removing the common phase preserves the norm, giving $\|M_Ev\|_2^2\ge (1-\theta)s\ge(1-2\theta)t$. $\blacksquare$

---

<a id="8_moments/2_mixture::lem::agreement"></a>`lem::agreement` << [def::averages](#8_moments/2_mixture::def::averages), [8_moments/1_tests::as::screen](1_tests.md#8_moments/1_tests::as::screen), [8_moments/1_tests::def::density](1_tests.md#8_moments/1_tests::def::density), [8_moments/1_tests::def::retained](1_tests.md#8_moments/1_tests::def::retained), [8_moments/1_tests::as::fibers](1_tests.md#8_moments/1_tests::as::fibers)

**Lemma (Agreement at near equality).**
Assume the volume, error and fiber bounds. Let $\gamma$ be a unit matrix vector of bounded density and $t=t(\gamma)\ge e^{-2w}$. For admissible $E,F$ put $q_E=\|M_E\gamma\|_2^2$ and similarly for $F$. Uniformly for $k\in V_2$,

$$
            \|M_E\pi(k)\gamma\|_2^2\le (1+o(1))t.
$$

If $2\theta\le\lambda<1$ and $q_E,q_F\ge (1-\lambda)t$, then

$$
 \|(B_E-B_F)\gamma\|_2^2+
   (q_E-\|B_E\gamma\|_2^2)+(q_F-\|B_F\gamma\|_2^2)
       \le14\lambda t .
$$

**Proof.**
The first estimate is [translated](1_tests.md#8_moments/1_tests::lem::translated) for the uniform law on $E$ with $u=t$, since $2e^{-H+p}\le e^{-7H/8}$. For the second put $E_1=E$, $E_2=F$. Let $U,Y_1,Y_2$ be independent uniform samples on $A,E_1,E_2$ respectively. Observe $L_i=Y_i U^{-1}\in C_4$ for $i=1,2$. Fixing $U$ and both observations determines the $Y_i$, so

$$
 \begin{aligned}
 \mathbb E\max_a\Pr(U=a\mid L_1,L_2)
 &=\sum_{l_1,l_2}\max_a\Pr(U=a,L_1=l_1,L_2=l_2)\\
 &\le\frac{|C_4|^2}{|A||E||F|}
 \le 4e^{-H+2p+o(H)}\le e^{-3H/4}.
 \end{aligned}
$$

This bounds the mean conditional collision probability as well. Put $\xi_0=\mathbb E(\pi(U)\gamma\mid L_1,L_2)$. Its squared norm is the conditional expectation of the inner product for two independent draws from the conditional law. Averaging and using the $L^p$ bound of [posterior](1_tests.md#8_moments/1_tests::lem::posterior) gives $\mathbb E\|\xi_0\|_2^2\le(1+o(1))t$.

Set $W_i=\pi(L_i)^*M_{E_i}\gamma$. These vectors are functions of the observations and are independent given $U$. Since $L_i^{-1}=UY_i^{-1}$, [screen](1_tests.md#8_moments/1_tests::as::screen) with contraction $M_{E_i}$ gives

$$
 \|W_i-\pi(U)\pi(Y_i)^*M_{E_i}\gamma\|_2=O(\epsilon).
$$

Taking conditional expectations over $Y_i$ gives the second identity below. The third follows by first conditioning on both observations and then conditioning on $U$.

$$
 \begin{aligned}
   \mathbb E\|W_i\|_2^2&=q_{E_i},\\
   \mathbb E(W_i\mid U)&=\pi(U)B_{E_i}\gamma+O(\epsilon),\\
   \mathbb E\langle\xi_0,W_i\rangle
       &=\mathbb E\langle\pi(U)\gamma,W_i\rangle
         =\langle\gamma,B_{E_i}\gamma\rangle+O(\epsilon)
         =q_{E_i}+O(\epsilon).
 \end{aligned}
$$

The vector error is in Hilbert–Schmidt norm. Since $\lambda\ge2\theta$ and $\epsilon=o(t)$,

$$
 \mathbb E\|W_i-\xi_0\|_2^2\le(1+o(1))t-q_{E_i}+O(\epsilon)
     \le3\lambda t .
$$

Consequently $\mathbb E\|W_1-W_2\|_2^2\le12\lambda t$ by the squared triangle inequality. Conditional independence given $U$ expresses the mean cross term as the mean inner product of the two conditional means. These have norms at most one. Hence

$$
 \begin{aligned}
 q_E+q_F-2\operatorname{Re}\langle B_E\gamma,B_F\gamma\rangle
   &=\mathbb E\|W_1-W_2\|_2^2+O(\epsilon)\\
   &\le14\lambda t .
 \end{aligned}
$$

Completing the square gives the claimed sum. Its three terms are nonnegative since $B_E^2\preceq B_E$ and $B_F^2\preceq B_F$. $\blacksquare$

---

<a id="8_moments/2_mixture::lem::mixture"></a>`lem::mixture` << [8_moments/1_tests::as::screen](1_tests.md#8_moments/1_tests::as::screen), [8_moments/1_tests::def::density](1_tests.md#8_moments/1_tests::def::density), [8_moments/1_tests::def::retained](1_tests.md#8_moments/1_tests::def::retained), [8_moments/1_tests::as::fibers](1_tests.md#8_moments/1_tests::as::fibers)

**Lemma (Descent with bounded density).**
Assume the volume, error and fiber bounds. Fix $0<\alpha<1$. Suppose some unit matrix vector $\gamma_0$ satisfies $\beta(\gamma_0)\le1$ and $t(\gamma_0)\le1-\alpha$. For sufficiently large parameters there is a unit matrix vector $\gamma_*$ with

$$
         t(\gamma_*)<e^{-2w},\qquad \beta(\gamma_*)=O_\alpha(1).
$$

**Proof.**

1. **A residual vector.**
   Take $c=\alpha^2/4$ in [averages](#8_moments/2_mixture::def::averages). Choose its constants once as functions of $c$ and set $B_*=\exp(3\delta/(c\eta))$. Take the estimates in [cap](#8_moments/2_mixture::lem::cap) and [agreement](#8_moments/2_mixture::lem::agreement) uniformly up to density $B_*/c$, which is fixed. Consider a current vector $\gamma$ with $\beta(\gamma)\le B_*$ and $e^{-2w}\le t=t(\gamma)\le1-\alpha$.

   If $t(\mathsf T(\gamma))<(1-\eta)t$, take $\gamma'=\mathsf T(\gamma)$. Otherwise [cap](#8_moments/2_mixture::lem::cap) gives an admissible $E$ with $q_E=\|M_E\gamma\|_2^2\ge(1-2\theta)t$. By [agreement](#8_moments/2_mixture::lem::agreement) at $k=1$ we have $q_E\le(1+o(1))t\le1-\alpha/2$. Hence by Cauchy–Schwarz,

   $$
    b_0=\|(I-B_E)\gamma\|_2^2
          \ge (1-q_E)^2\ge c,\qquad
                 \xi=(I-B_E)\gamma/\sqrt{b_0}.
   $$

   Since $0\preceq B_E\preceq I$, we have $b_0\le1$ and $\beta(\xi)\le\beta(\gamma)/b_0$.

2. **Two bounds for the residual.**
   For every admissible $F$ write $q_F=\|M_F\gamma\|_2^2$. By contractivity and $\|B_E\gamma\|_2^2\le q_E$,

   $$
    \|M_F\xi\|_2^2\le \frac{2}{b_0}(q_F+\|B_E\gamma\|_2^2)
       \le10t/c ,
   $$

   using $q_F\le(1+o(1))t$ from [agreement](#8_moments/2_mixture::lem::agreement). If $q_F\ge(1-\lambda)t$ for $2\theta\le\lambda<1$, write $I-B_E=(I-B_F)+(B_F-B_E)$. On the spectrum $0\le s\le1$ of $B_F$, the inequality $s(1-s)^2\le s-s^2$ holds. Applying the second estimate of [agreement](#8_moments/2_mixture::lem::agreement), since $q_E\ge(1-\lambda)t$ also, gives

   $$
   \begin{aligned}
    b_0\|M_F\xi\|_2^2
       &\le 2\langle\gamma,B_F(I-B_F)^2\gamma\rangle
                   +2\|(B_F-B_E)\gamma\|_2^2\\
       &\le 2\big(q_F-\|B_F\gamma\|_2^2+\|(B_F-B_E)\gamma\|_2^2\big)
                   \le28\lambda t .
   \end{aligned}
   $$

   We also need $t(\xi)\le10t/c$. For $x\in\mathcal X$ the first estimate in [agreement](#8_moments/2_mixture::lem::agreement) gives

   $$
      |\langle B_E\gamma,\pi(x)\gamma\rangle|
        \le\sqrt{q_E}\|M_E\pi(x)\gamma\|_2\le (1+o(1))t .
   $$

   For the other cross term, take the conjugate and use the same estimate at $x^{-1}\in V_2$. The term with $B_E\gamma$ on both sides has modulus at most $q_E$. Expanding $b_0 F_\xi(x)$ thus gives modulus at most $t+(3+o(1))t$, proving the bound.

3. **Strict decrease after mixing.**
   Concatenate $\sqrt{1-\delta}\,\gamma$ and $\sqrt\delta\,\xi$ horizontally to form $y$. Its state is $(1-\delta)\gamma\gamma^*+\delta\xi\xi^*$, so it is a unit matrix vector with

   $$
      t(y)\le10t/c,\qquad
      \beta(y)\le(1-\delta+\delta/b_0)\beta(\gamma)\le B_*/c.
   $$

   If $t(\mathsf T(y))\ge(1-\eta)t$, by [cap](#8_moments/2_mixture::lem::cap) some admissible $F$ satisfies

   $$
          (1-\delta)q_F+\delta\|M_F\xi\|_2^2\ge(1-2\theta)t .
   $$

   The first residual bound gives $q_F\ge(1-2\theta-10\delta/c)t\ge(1-\lambda)t$ with $\lambda=20\delta/c$. Since $2\theta\le\lambda<1$, the second bound yields

   $$
       \|M_F\xi\|_2^2\le28\lambda t/c=560t/10^8<t/10 .
   $$

   Together with $q_F\le(1+o(1))t$ this makes the weighted sum at most $(1-9\delta/10+o(1))t$, a contradiction since $2\theta=\delta/50$. Thus in this case we can take $\gamma'=\mathsf T(y)$.

4. **A uniform bound through the iteration.**
   In the mixed case $1-b_0=2q_E-\|B_E\gamma\|_2^2\le3t$, so $\delta(1/b_0-1)\le 3\delta t/c$. Conjugate averaging does not increase density by [averages](#8_moments/2_mixture::def::averages). Both choices of $\gamma'$ therefore give

   $$
     t(\gamma')<(1-\eta)t,\qquad
     \beta(\gamma')\le(1+3\delta t/c)\beta(\gamma).
   $$

   Starting with $\gamma_0$, stop as soon as $t<e^{-2w}$. For every finite prefix of steps the sum of the starting values of $t$ is at most $\sum_{i\ge0}(1-\eta)^i=1/\eta$. The product of the density factors is at most $\exp(3\delta/(c\eta))=B_*$, since $1+s\le e^s$. Thus the density hypothesis for the next step holds inductively. Within $O_\alpha(w)$ steps the geometric decrease forces termination. The domain and the retained differences stay fixed throughout. $\blacksquare$
