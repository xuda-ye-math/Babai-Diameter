---
namespace: 19_paths/2_bridge
imports:
  - ../1_foundations/1_notation.md
  - 1_increments.md
---

# Gaussian conditioning and a smooth local map

We use a coupling of a conditioned Gaussian walk with a free Gaussian to control the mean squared distance to a convex set. We then choose a translation, a smoothing variance and a regularization parameter at each eligible center<sup>[comparison](1_increments.md#19_paths/1_increments::def::comparison)</sup>. All derivatives here are real derivatives. We use the matrix norms of [norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms).

---

<a id="19_paths/2_bridge::lem::truncation"></a>`lem::truncation` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Distance to a convex conditioning set).**
Let $B\subseteq\mathbb R^d$ be closed and convex with nonempty interior and let $Z$ be standard Gaussian. Let $\mu,V$ denote the mean and covariance of $Z$ conditioned on $Z\in B$. Then

$$
 0\preceq V\preceq I,\qquad
 \mathbb E\operatorname{dist}(Z,B)^2\le d-\operatorname{tr}V+\|\mu\|^2.
$$

Here the distance expectation uses the unconditioned Gaussian. For every $t>0$ the function $x\mapsto\Pr(x+\sqrt t Z\in B)$ is log-concave.

**Proof.**

1. **Conditional means.**
   Write $p_t(x)=\Pr(x+\sqrt t Z\in B)$. To prove log concavity, replace the indicator of $B$ by $\exp(-b\operatorname{dist}(z,B)^2)$ for $b>0$ and multiply by the density of $\mathcal N(x,tI)$ at $z$. The product is jointly log-concave in $x,z$. Indeed the distance to $B$ is convex by taking convex combinations of approximating nearest points, and its square is convex because distance is nonnegative.

   Integrate out one coordinate of $z$ at a time. To justify each integration, let $f_0,f_1$ be the positive continuous slices in that coordinate at two values of all remaining variables, and $f_\alpha$ the slice at their convex combination with weights $1-\alpha,\alpha$. Put $I_j=\int_\mathbb R f_j$ for $j=0,1$. The normalized cumulative distribution functions are strictly increasing with positive derivatives. Equating them gives a differentiable increasing bijection $T_0$ of the line with

   $$
    T_0'(s)=\frac{f_0(s)I_1}{f_1(T_0(s))I_0}.
   $$

   Changing variables by $s\mapsto (1-\alpha)s+\alpha T_0(s)$, another increasing bijection, gives for $0<\alpha<1$

   $$
    \begin{aligned}
    \int f_\alpha
     &\ge\int f_0(s)^{1-\alpha}f_1(T_0(s))^\alpha
                          (1-\alpha+\alpha T_0'(s))\,ds\\
     &\ge\int f_0(s)^{1-\alpha}f_1(T_0(s))^\alpha T_0'(s)^\alpha\,ds
       =I_0^{1-\alpha}I_1^\alpha .
    \end{aligned}
   $$

   The Gaussian upper bound gives integrable slices and preserves continuity by local dominated convergence after each integration. Thus integration in all the $z$ coordinates preserves log concavity. Letting $b\to\infty$ by dominated convergence yields the assertion for $p_t$.

   Denote the mean and covariance of $\mathcal N(x,tI)$ conditioned on $B$ by $m_t(x),V_t(x)$. The denominator $p_t(x)$ is positive. Gaussian differentiation gives

   $$
    \nabla\log p_t(x)=\frac{m_t(x)-x}{t},\qquad
    Dm_t(x)=\frac{V_t(x)}t=I+t\nabla^2\log p_t(x).
   $$

   In fact, the density derivative in coordinate $j$ multiplies it by $(z_j-x_j)/t$ and differentiating a conditional expectation subtracts the mean of this multiplier. All integrals with these polynomial factors converge locally uniformly. Thus $0\preceq Dm_t\preceq I$ by log concavity, proving the covariance bound at $t=1$, $x=0$. For any $x,y$ we obtain

   $$
      \|m_t(x)-m_t(y)\|^2\le\langle m_t(x)-m_t(y),x-y\rangle .
   $$

   Indeed, integrate $Dm_t$ on the segment, apply Jensen to the squared norm and use $(Dm_t)^2\preceq Dm_t$ pointwise. This also gives the Lipschitz bound one, and both inequalities persist for the convention $m_0(x)=x$.

2. **A coupling of walks.**
   Consider $n$ independent steps of law $\mathcal N(0,I/n)$ starting at zero, conditioned on having endpoint in $B$. We realize their partial sums $P_i$ as follows. Put $P_0=0$. Given all draws up to step $i-1$, put $k=n-i+1$ and draw $X_i$ from $\mathcal N(P_{i-1},(k/n)I)$ conditioned on $B$. Independently draw a fresh standard Gaussian $Z_i$. Set

   $$
    \kappa_i=\sqrt{1-1/k},\qquad
    P_i=P_{i-1}+(X_i-P_{i-1})/k+\kappa_i Z_i/\sqrt n.
   $$

   Given the sum of $k$ free Gaussian increments, the first increment has mean that sum divided by $k$ and covariance $(1-1/k)I/n$. Indeed, subtracting the average from the first increment gives a centered Gaussian uncorrelated with the sum, hence independent of it. Conditioning the endpoint to lie in $B$ and then integrating over its possible values gives exactly the displayed transition. Future draws use the past only through $P_i$. Thus with $\mathcal H_i$ the history of all draws through step $i$,

   $$
      M_i=m_{1-i/n}(P_i)=\mathbb E(P_n\mid\mathcal H_i)
   $$

   is a martingale. Here the conditional endpoint law for $i<n$ is obtained by starting the same conditioned transition rule from $P_i$ with $n-i$ increments left. We have $M_0=\mu$ and $M_n=P_n$ of covariance $V$.

3. **The distance estimate.**
   Condition on $\mathcal H_{i-1}$ and $X_i$, and write $\mathbb E_*$ for this conditional expectation. Use a second independent $Z_i'$ to define $M_i'$ with the same conditional law. The inequality of step 1 at the two inputs yields

   $$
    \begin{aligned}
    \mathbb E_*\|M_i-\mathbb E_*M_i\|^2
     &=\tfrac12\mathbb E_*\|M_i-M_i'\|^2\\
     &\le\frac{\kappa_i}{2\sqrt n}
                   \mathbb E_*\langle M_i-M_i',Z_i-Z_i'\rangle
       =\frac{\kappa_i}{\sqrt n}\mathbb E_*\langle M_i,Z_i\rangle .
    \end{aligned}
   $$

   This last inner product has nonnegative conditional mean, also when $k=1$, in which case the mean is zero by independence. With only the past fixed, $\mathbb E_*M_i$ depends on $X_i$ with Lipschitz constant at most $1/k$ by step 1. Its conditional variance in squared norm is at most $1/k^2$ times that of $X_i$, by the same independent-copy identity. The latter variance is at most $dk/n$ by the covariance bound of step 1 at $t=k/n$.

   Conditional variance decomposition, obtained by adding and subtracting $\mathbb E_* M_i$ and averaging the zero cross term, now yields

   $$
       \mathbb E\|M_i-M_{i-1}\|^2
         \le n^{-1/2}\mathbb E\langle M_i,Z_i\rangle+d/(nk)
   $$

   using $\kappa_i\le1$. The martingale differences are orthogonal because each has conditional mean zero given all earlier draws. Since $Z_i$ is $\mathcal H_i$-measurable, $\mathbb E\langle M_i,Z_i\rangle=\mathbb E\langle P_n,Z_i\rangle$. For the standard Gaussian $Z'=n^{-1/2}\sum_i Z_i$ this gives

   $$
     \operatorname{tr}V=\sum_i\mathbb E\|M_i-M_{i-1}\|^2
       \le\mathbb E\langle P_n,Z'\rangle+\frac{d(1+\log n)}n.
   $$

   As $P_n\in B$, we have

   $$
     \begin{aligned}
     \mathbb E\operatorname{dist}(Z',B)^2
     &\le\mathbb E\|Z'-P_n\|^2\\
     &=d+\operatorname{tr}V+\|\mu\|^2-2\mathbb E\langle P_n,Z'\rangle\\
     &\le d-\operatorname{tr}V+\|\mu\|^2+2d(1+\log n)/n .
     \end{aligned}
   $$

   Let $n\to\infty$ at each fixed $d$ to obtain the bound. $\blacksquare$

---

<a id="19_paths/2_bridge::lem::parameters"></a>`lem::parameters` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison)

**Lemma (Translation and dilation).**
Let $Z$ be a standard Gaussian in $E$. At every eligible $w$ we can choose $\tau$ in the indicated interval, $R^{-.01}\le\epsilon\le1$ and $u\in E$ such that

$$
 \mathbb E\operatorname{dist}(Z+u,\mathcal D_\tau)^2
               +\epsilon\|u\|^2\le 2000J/\log R .
$$

**Proof.**
Write $\eta=\log\epsilon$. For fixed $\tau,\eta$ put

$$
 \Phi(\tau,\eta)=\min_{u\in E}
     \left\{-\log\Pr(Z+u\in\mathcal D_\tau)+\epsilon\|u\|^2/2\right\}.
$$

By [truncation](#19_paths/2_bridge::lem::truncation) the first term is convex. The objective is coercive with Hessian at least $\epsilon I$, so the minimum exists and is unique. The integral defining the probability in dimension $d$ is

$$
 (2\pi)^{-d/2}\int_{\mathcal D_0}
       \exp\left(d\tau-\|e^\tau z-u\|^2/2\right)\,dz
$$

by [comparison](1_increments.md#19_paths/1_increments::def::comparison). On compact parameter sets all derivatives are dominated by integrable Gaussian bounds times polynomials. The minimum depends smoothly on the parameters by the implicit function theorem for the first-order condition. In differentiating the minimum value, the derivative through the minimizing point vanishes by stationarity.

Let $\mu,V$ be the mean and covariance of $Z$ conditioned on $Z+u\in\mathcal D_\tau$ at that point. The logarithmic integrand derivatives with respect to $u$ and $\tau$ are $e^\tau z-u$ and $d-\langle e^\tau z-u,e^\tau z\rangle$. Stationarity and differentiation therefore give

$$
 \mu=\epsilon u,\qquad
 -\partial_\tau\Phi=d-\operatorname{tr}V-\|\mu\|^2-\langle\mu,u\rangle,
 \qquad \partial_\eta\Phi=\epsilon\|u\|^2/2.
$$

Both displayed partial derivatives with their indicated signs are nonnegative by nesting of the regions and monotonicity of the penalty. Taking $u=0$ as a trial point and using [likelihood](1_increments.md#19_paths/1_increments::lem::likelihood) yields $0\le\Phi\le 2J$ on the rectangle with side lengths $\log R$ and $.01\log R$. Integrating first in each derivative's own variable shows that the average of $-\partial_\tau\Phi+\partial_\eta\Phi$ is at most $202J/\log R$. Choose parameters where the sum is at most this average.

Apply [truncation](#19_paths/2_bridge::lem::truncation) to $B=\mathcal D_\tau-u$. The resulting estimate is

$$
 \begin{aligned}
 \mathbb E\operatorname{dist}(Z+u,\mathcal D_\tau)^2+\epsilon\|u\|^2
   &\le -\partial_\tau\Phi+(2\epsilon^2+2\epsilon)\|u\|^2\\
   &\le -\partial_\tau\Phi+8\partial_\eta\Phi\le 2000J/\log R ,
 \end{aligned}
$$

using $\epsilon\le1$. $\blacksquare$

---

<a id="19_paths/2_bridge::def::heat"></a>`def::heat`

**Definition (Gaussian smoothing of a polytope).**
Let $K$ be a nonempty compact convex polytope in a real Euclidean space. Write $\Pi_K$ for nearest-point projection, which exists by compactness and is unique by strict convexity of squared distance. For $c>0$, $t>0$ and standard Gaussian $Z$ define

$$
 \begin{aligned}
 V_0(z)&=\Pi_K(cz),&
 \phi(z)&=\max_{q\in K}\left\{\langle z,q\rangle-\|q\|^2/(2c)\right\},\\
 G_t(z)&=\mathbb E V_0(z+\sqrt t Z),&
 \phi_t(z)&=\mathbb E\phi(z+\sqrt t Z).
 \end{aligned}
$$

---

<a id="19_paths/2_bridge::lem::calculus"></a>`lem::calculus` << [def::heat](#19_paths/2_bridge::def::heat), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Projection, smoothing and the inverse equation).**
With the preceding notation the following hold.

1. Projection is nonexpansive, and $p=\Pi_K(z)$ is characterized by $p\in K$ and $\langle z-p,q-p\rangle\le0$ for all $q\in K$. The derivative $DV_0$ is $c$ times an orthogonal projection almost everywhere and $\nabla\phi=V_0$.
2. The functions $\phi_t,G_t$ are smooth in $z,t$ for $t>0$, and

   $$
    \begin{aligned}
    \nabla\phi_t&=G_t,\qquad 2\partial_t\phi_t=\operatorname{tr}DG_t,\\
    DG_t(z)&=\mathbb E DV_0(z+\sqrt t Z)
        =t^{-1/2}\mathbb E V_0(z+\sqrt t Z) Z^*,\qquad
         0\preceq DG_t(z)\preceq cI,\\
    \|DG_t(z)-DG_t(z')\|_2&\le c\|z-z'\|/\sqrt t .
    \end{aligned}
   $$

3. For $\epsilon>0$ the equation

   $$
                  G_t(y(x))+\epsilon y(x)=(1+\epsilon)x
   $$

   has a unique solution on the whole space, smooth in $x,t$. Put $B(x)=G_t(y(x))$ and $T_x=DG_t(y(x))$. Then

   $$
      Dy(x)=(1+\epsilon)(T_x+\epsilon I)^{-1},\qquad
      DB(x)=(1+\epsilon)T_x(T_x+\epsilon I)^{-1}.
   $$

   If $c=1+\xi$, $\xi\ge0$ and $0<\epsilon\le1$, then

   $$
    \|Dy(x)\|\le 2/\epsilon,\qquad
    0\preceq DB(x)\preceq (1+\epsilon\xi)I,\qquad
    \|DB(x)-DB(x')\|_2\le\frac{4c}{\epsilon^2\sqrt t}\|x-x'\|.
   $$

**Proof.**

1. **Projection.**
   Differentiating squared distance from $z$ along the segment from $p$ to $q$ gives the variational inequality. Conversely the inequality implies minimality by expanding $\|z-q\|^2$. For $p=\Pi_K(z)$ and $p'=\Pi_K(z')$ use each projection point as the other's competitor. Adding yields $\|p-p'\|^2\le\langle z-z',p-p'\rangle$, proving nonexpansiveness.

   Write $K$ as the convex hull of a finite set and express $p$ using positive weights on a subset. The variational inequalities for this subset have weighted sum zero, so all are equalities. Hence $p$ is the orthogonal projection of $z$ onto the affine span of the subset. Only finitely many affine projection formulas occur. The coincidence set of two distinct formulas is empty or a proper affine subspace. Off their finite union continuity selects one formula on a neighborhood. Its linear part is the orthogonal projection onto the direction space of the affine span. Applying this to $cz$ gives the assertion on $DV_0$.

   Completing the square identifies $V_0(z)$ as the unique maximizer defining $\phi(z)$. Using the two maximizers at $z,z+h$ gives

   $$
     \langle h,V_0(z)\rangle
       \le\phi(z+h)-\phi(z)\le\langle h,V_0(z+h)\rangle .
   $$

   Since $V_0$ is $c$-Lipschitz, the outer terms differ by at most $c\|h\|^2$. This proves the gradient formula.

2. **Gaussian differentiation.**
   The function $\phi$ has at most linear growth and $V_0$ is bounded. Differentiating the Gaussian density in the convolution formulas is justified to every order by local Gaussian domination for $t>0$. In dimension $d$ the kernel $p_t(z)=(2\pi t)^{-d/2}\exp(-\|z\|^2/(2t))$ satisfies

   $$
       2\partial_t p_t(z)=(\|z\|^2/t^2-d/t)p_t(z)=\Delta p_t(z).
   $$

   The formula for $\nabla\phi_t$ follows by differentiating under the expectation using the bounded gradient of $\phi$. This proves $2\partial_t\phi_t=\Delta\phi_t=\operatorname{tr}DG_t$. Dominated convergence on difference quotients of the Lipschitz $V_0$ gives the first representation of $DG_t$ and its operator bounds. Differentiating the translated Gaussian density gives the second representation.

   For a square-integrable vector $H(Z)$ we have

   $$
     \|\mathbb E H(Z)Z^*\|_2^2
       =\sum_{i,j}|\mathbb E H_i(Z)Z_j|^2
       \le\sum_i\mathbb E |H_i(Z)|^2=\mathbb E\|H(Z)\|^2
   $$

   by Bessel's inequality for the orthonormal coordinates $Z_j$ in scalar $L^2$. Use $H(Z)=V_0(z+\sqrt t Z)-V_0(z'+\sqrt t Z)$ to get the Hilbert–Schmidt bound.

3. **Inverse equation.**
   Minimize $\phi_t(y)+\epsilon\|y\|^2/2-(1+\epsilon)\langle x,y\rangle$. This is coercive and has Hessian $DG_t(y)+\epsilon I\succeq\epsilon I$. Its unique minimum solves the equation, and the implicit function theorem gives smoothness and the two derivative formulas. The scalar function

   $$
     a_\epsilon(\lambda)=\frac{(1+\epsilon)\lambda}{\lambda+\epsilon}
   $$

   increases on $[0,\infty)$. Thus $DB(x)=a_\epsilon(T_x)$ is positive semidefinite and has norm at most $a_\epsilon(c)=1+\epsilon\xi/(c+\epsilon)\le1+\epsilon\xi$. Also $\|Dy\|\le(1+\epsilon)/\epsilon\le2/\epsilon$.

   For any positive semidefinite $T_1,T_2$, the inverse difference identity gives

   $$
    a_\epsilon(T_1)-a_\epsilon(T_2)
    =(1+\epsilon)\epsilon(T_1+\epsilon I)^{-1}
            (T_1-T_2)(T_2+\epsilon I)^{-1}.
   $$

   Apply this with $T_x,T_{x'}$. The outer factors contribute at most $2/\epsilon$ in product with the scalar multiplier. Now use part 2 and $\|y(x)-y(x')\|\le 2\|x-x'\|/\epsilon$ to prove the last bound. $\blacksquare$

---

<a id="19_paths/2_bridge::def::local"></a>`def::local` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [def::heat](#19_paths/2_bridge::def::heat)

**Definition (The map at an eligible center).**
At an eligible center $w$ use $K=\mathcal K$ and $c=1+\xi$ from [comparison](1_increments.md#19_paths/1_increments::def::comparison) in [heat](#19_paths/2_bridge::def::heat). Use the solution $y(x)$, map $B(x)$ and operators $T_x$ of [calculus](#19_paths/2_bridge::lem::calculus). A choice of parameters $\sigma,\epsilon,t$ is admissible at $w$ when

$$
 \begin{gathered}
 R^{1150}\le\sigma\sqrt J\le R^{1151},\qquad
 R^{-.01}\le\epsilon\le1,\qquad \sigma^2/2\le t\le\sigma^2,\\
 \operatorname{tr}T_w+\frac{\epsilon}{\sigma^2}\|y(w)-w\|^2
                              \le 50000 J/\log R .
 \end{gathered}
$$

For such a choice call $B$ the local map. It is defined on all of $E$, and takes values in $\mathcal K$ since an expectation of points of a compact convex set lies in that set. Write $B_g(x)=U_g B(U_g^*x)$ for its rotations.

---

<a id="19_paths/2_bridge::lem::selection"></a>`lem::selection` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [def::heat](#19_paths/2_bridge::def::heat), [def::local](#19_paths/2_bridge::def::local)

**Lemma (The trace bound at the actual center).**
Every eligible center admits a choice of parameters as in [local](#19_paths/2_bridge::def::local). For every such choice,

$$
 \|y(w)-w^\circ\|\le R^{1152},\qquad
 \|B(w)-w\|=\epsilon\|y(w)-w\|\le R^{1152}/2.
$$

**Proof.**
Choose $\tau,\epsilon,u$ by [parameters](#19_paths/2_bridge::lem::parameters) and set $\sigma$ by $a=e^\tau=\xi/(4c\sigma)$. For a target $b\in E$ put

$$
 P_t^b(z)=\phi_t(z)-\langle z,b\rangle+\|b\|^2/(2c),\qquad
 A(t)=\min_z\{P_t^w(z)+\epsilon\|z-w\|^2/2\}.
$$

By [calculus](#19_paths/2_bridge::lem::calculus) the minimizer $y_t$ is $y(w)$ for the given $t$, and

$$
      G_t(y_t)+\epsilon y_t=(1+\epsilon)w,\qquad
      2A'(t)=\operatorname{tr}DG_t(y_t)\ge0.
$$

Indeed differentiating the minimum incurs zero derivative through the minimizing point. To bound $A$ we account for the difference between the target $w$ and the point $w^\circ$ in $\mathcal K$.

1. **Lower bound.**
   Testing the maximum defining $\phi$ with $w^\circ$ and averaging gives $P_t^{w^\circ}\ge0$. Write

   $$
     d_0=w^\circ-w,\qquad q_0=n_0^{-1}\sum_{h\in S_0}\ell_w(h)^2
                                      =-2\langle w,d_0\rangle .
   $$

   The equality follows from orthogonality, and $q_0\le\rho^2$. Expanding the two target terms gives

   $$
      P_t^w(z)-P_t^{w^\circ}(z)
      =\langle z-w,d_0\rangle-\frac{\xi q_0+\|d_0\|^2}{2c}.
   $$

   Use $\|d_0\|\le\rho$ and $|\langle z-w,d_0\rangle|\le\epsilon\|z-w\|^2/4+\rho^2/\epsilon$. Thus

   $$
    P_t^w(z)+\epsilon\|z-w\|^2/2
                       \ge\epsilon\|z-w\|^2/4-2\rho^2/\epsilon .
   $$

2. **Trial point.**
   Take $t=\sigma^2$ and $z=w^\circ+\sigma u$. Write a competitor in $\mathcal K$ as $w^\circ+h$, where for a probability vector $(p_g)_{g\in A_L}$,

   $$
       h=\sum_g p_g b_g,\qquad q=\sum_g p_g\|b_g\|^2
                                        =-2\langle w^\circ,h\rangle .
   $$

   The difference between the payoffs of $w^\circ+h$ and $w^\circ$ in $\phi(z+\sigma Z)$ is

   $$
       \sigma\langle Z+u,h\rangle-\frac{\xi q}{2c}-\frac{\|h\|^2}{2c}.
   $$

   If $z_0$ is nearest to $Z+u$ in $\mathcal D_\tau$, then $\langle z_0,h\rangle\le a(q+\Lambda)$ by [comparison](1_increments.md#19_paths/1_increments::def::comparison). Existence follows by restricting the minimization to a closed ball about $Z+u$ containing $0$. Since $\sigma a=\xi/(4c)$, the payoff difference is at most

   $$
     \begin{aligned}
       &\sigma\operatorname{dist}(Z+u,\mathcal D_\tau)\|h\|
            -\frac{\|h\|^2}{2c}-\frac{\xi q}{4c}+\sigma a\Lambda\\
       &\hspace{1cm}\le \frac c2\sigma^2\operatorname{dist}(Z+u,\mathcal D_\tau)^2
                        +\sigma a\Lambda .
     \end{aligned}
   $$

   Take the maximum and the expectation. The expected payoff at $w^\circ$ cancels the target terms in $P_{\sigma^2}^{w^\circ}(z)$. Changing targets by step 1 and adding the penalty costs at most

   $$
      \epsilon\|z-w\|^2+\frac{\rho^2}{2\epsilon}
      \le 2\epsilon\sigma^2\|u\|^2+\frac{3\rho^2}{\epsilon}.
   $$

   As $c<2$, [parameters](#19_paths/2_bridge::lem::parameters) gives

   $$
     A(\sigma^2)\le 4000\sigma^2 J/\log R+\sigma a\Lambda+3\rho^2/\epsilon
               \le 5000\sigma^2 J/\log R .
   $$

   Indeed $\sigma^2J\ge R^{2300}$, $\sigma a\Lambda\le R^{2289}$ and $\rho^2/\epsilon\le R^{2270.01}$.

3. **Choice of variance.**
   By the derivative of $A$ and the two bounds, the average of $\operatorname{tr}DG_t(y_t)$ on $[\sigma^2/2,\sigma^2]$ is

   $$
    \frac4{\sigma^2}\big(A(\sigma^2)-A(\sigma^2/2)\big)
       \le 21000 J/\log R .
   $$

   At every point in this interval monotonicity and step 1 give $\epsilon\|y_t-w\|^2/\sigma^2\le 21000J/\log R$ as well. Choose $t$ with trace at most the average. This gives the required admissibility.

   For any admissible choice we have

   $$
     \|y(w)-w\|\le \sigma\sqrt{50000J/(\epsilon\log R)}
                \le R^{1152}/2 .
   $$

   Now $\|w-w^\circ\|\le\rho$ and $B(w)-w=\epsilon(w-y(w))$ prove both conclusions. $\blacksquare$

---

<a id="19_paths/2_bridge::lem::spread"></a>`lem::spread` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [def::heat](#19_paths/2_bridge::def::heat)

**Lemma (Location of a smoothed projection sample).**
At an eligible center $w$, let $Z$ be a standard Gaussian in $E$ and $1\in A\subseteq A_{L+3T}$ and $K_A=\operatorname{conv}\{U_gw^\circ:g\in A\}$. For $y\in E$ and $t>0$ write

$$
     \Pi_{K_A}\big(c(y+\sqrt t Z)\big)=w^\circ+h,\qquad
     h=\sum_{g\in A} p_g b_g,\qquad q=\sum_{g\in A} p_g\|b_g\|^2
$$

with convex weights $p_g$. Then $q=-2\langle w^\circ,h\rangle$, $\|h\|\le\sqrt q$, and, with $\mathcal W$ as in [gaussian](1_increments.md#19_paths/1_increments::lem::gaussian),

$$
  |\langle Z,h\rangle|\le2\sqrt{\mathcal W}(\sqrt q+4\rho),\qquad
  \sqrt q\le\rho+\frac{2c}{\xi}
          \left(\|y-w^\circ\|+10\sqrt{t\mathcal W}\right).
$$

**Proof.**
The formula for $q$ follows from $\|U_gw^\circ\|=\|w^\circ\|$, so $q$ is independent of the choice of weights. Jensen's inequality gives $\|h\|\le\sqrt q$ and $\sum p_g\|b_g\|\le\sqrt q$. The first assertion on the noise now follows by averaging [gaussian](1_increments.md#19_paths/1_increments::lem::gaussian). The comparison point $w^\circ\in K_A$ in the projection inequality of [calculus](#19_paths/2_bridge::lem::calculus) gives

$$
 \begin{aligned}
   0&\le\langle c(y+\sqrt t Z)-w^\circ-h,h\rangle,\\
   \|h\|^2+\xi q/2
      &\le c\|y-w^\circ\|\sqrt q+
                       2c\sqrt{t\mathcal W}(\sqrt q+4\rho).
 \end{aligned}
$$

When $\sqrt q\ge\rho$ divide by $\sqrt q$ and use $\sqrt q+4\rho\le5\sqrt q$. Otherwise the term $\rho$ suffices. $\blacksquare$

---

<a id="19_paths/2_bridge::lem::nearby"></a>`lem::nearby` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [def::heat](#19_paths/2_bridge::def::heat), [def::local](#19_paths/2_bridge::def::local)

**Lemma (Trace on a neighborhood).**
For a local map and $\|x-w\|\le R^4$ we have $\operatorname{tr}T_x\le JR^{.03}$.

**Proof.**
By [local](#19_paths/2_bridge::def::local) and [calculus](#19_paths/2_bridge::lem::calculus),

$$
 \frac{\|y(x)-w^\circ\|}{\sqrt t}
  \le \frac{2R^4/\epsilon+\sigma\sqrt{50000J/(\epsilon\log R)}+\rho}{\sqrt t}
  \ll\sqrt{J/\epsilon},\qquad
 \frac{\rho}{\sqrt t}\le\sqrt{2J}R^{-15}.
$$

Use [spread](#19_paths/2_bridge::lem::spread) with $A=A_L$ at $y=y(x)$. In the second Gaussian derivative formula of [calculus](#19_paths/2_bridge::lem::calculus) subtract the constant $w^\circ$ from $V_0$ inside the expectation. This yields

$$
 \begin{aligned}
   \operatorname{tr}T_x
     &=t^{-1/2}\mathbb E\langle Z,h\rangle\\
     &\le 2t^{-1/2}\mathbb E\left[\sqrt{\mathcal W}(\sqrt q+4\rho)\right]\\
     &\ll \frac{\rho}{\sqrt t}\sqrt J+
          \frac1{\xi}\left(\frac{\|y(x)-w^\circ\|}{\sqrt t}\sqrt J+J\right)
       \ll \frac{J}{\xi\sqrt\epsilon}.
 \end{aligned}
$$

Here $\mathbb E\mathcal W\ll J$ by [gaussian](1_increments.md#19_paths/1_increments::lem::gaussian) and $\mathbb E\sqrt{\mathcal W}\le\sqrt{\mathbb E\mathcal W}$. Finally $\xi^{-1}\le 10^5 R^{.001}$ and $\epsilon^{-1/2}\le R^{.005}$ prove the numerical bound. $\blacksquare$

---

<a id="19_paths/2_bridge::lem::rotation"></a>`lem::rotation` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [def::heat](#19_paths/2_bridge::def::heat), [def::local](#19_paths/2_bridge::def::local), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Agreement on overlapping neighborhoods).**
For a local map and labels $g,h\in Q$, suppose $\|x-U_gw\|,\|x-U_hw\|\le T$. Then

$$
       \|B_g(x)-B_h(x)\|+\|DB_g(x)-DB_h(x)\|_2\le e^{-JR/8}.
$$

**Proof.**

1. **Two polytopes in common coordinates.**
   Rotate by $U_g^*$ and relabel the second index by $l=g^{-1}h$, so the first center is $w$ and $\ell_w(l)\le2T$. We keep the letter $x$ for the rotated input. The two polytopes are $\mathcal K$ and $U_l\mathcal K$, indexed by $A_L$ and $lA_L$ respectively. By [comparison](1_increments.md#19_paths/1_increments::def::comparison),

   $$
      \ell_{w^\circ}(l)\le2T+2\rho\le3T .
   $$

   Subadditivity at $w^\circ$ gives $A_{L/2}\subseteq lA_L\subseteq A_{L+3T}$ since $L/2+3T\le L$. In particular both polytopes contain $w^\circ$. Orthogonal invariance of the Gaussian and uniqueness of projection identify the smoothed map for the second polytope as $G'_t(z)=U_lG_t(U_l^*z)$. The inverse equation of [calculus](#19_paths/2_bridge::lem::calculus) then gives $y'(x)=U_l y(U_l^*x)$ and $G'_t(y'(x))=B_l(x)$.

2. **A common sample point for the projections.**
   Fix $y=y(x)$ from the first inverse equation. By [selection](#19_paths/2_bridge::lem::selection) and [calculus](#19_paths/2_bridge::lem::calculus),

   $$
      \|y-w^\circ\|\le R^{1152}+2T/\epsilon\le R^{1153.02}.
   $$

   Use the same point $c(y+\sqrt t Z)$ for projection onto both polytopes. When $\mathcal W\le JR$, we have $\sqrt{t\mathcal W}\le R^{1151.5}$. By [spread](#19_paths/2_bridge::lem::spread) each projection $w^\circ+h_0$ has $\|h_0\|\le\sqrt q\le R^{1153.1}$, since $\xi^{-1}\le 10^5 R^{.001}$. Write $e=c(y+\sqrt t Z)-w^\circ-h_0$ for its residual. For a generating point with $\|b_k\|>L/2$, [gaussian](1_increments.md#19_paths/1_increments::lem::gaussian) yields

   $$
    \begin{aligned}
     \langle e,b_k\rangle
      &= -\xi\|b_k\|^2/2+
          \langle c(y-w^\circ)+c\sqrt t Z-h_0,b_k\rangle\\
      &\le -\xi\|b_k\|^2/2+
           \left(c\|y-w^\circ\|+10c\sqrt{t\mathcal W}+\sqrt q\right)\|b_k\|<0.
    \end{aligned}
   $$

   The last inequality uses $\xi L\ge R^{1153.498}$. By the projection inequality in [calculus](#19_paths/2_bridge::lem::calculus), the functional $\langle e,\cdot\rangle$ takes its maximum on the polytope at the projection. Every generating point with positive weight in a convex representation must attain the same maximum. The strict inequality puts the indicated points below $w^\circ$, so the projection belongs to the convex hull indexed by $A_{L/2}$. Both projections therefore minimize distance to the common smaller hull and are equal.

3. **Heat averages and inverse points.**
   The two projections are always within $4L$ of each other since their generating points lie within $L+3T$ of $w^\circ$. The exceptional probability from [gaussian](1_increments.md#19_paths/1_increments::lem::gaussian) is at most $e^{-JR/2}$. Using the derivative formula and the Bessel estimate in [calculus](#19_paths/2_bridge::lem::calculus) on their difference gives

   $$
    \|G_t(y)-G'_t(y)\|+\|DG_t(y)-DG'_t(y)\|_2
       \le 4L(1+t^{-1/2})e^{-JR/4}=:\beta .
   $$

   Both inverse equations have right-hand side $(1+\epsilon)x$. Write $y'=y'(x)$. As $DG'_t\succeq0$, integration on the line from $y'$ to $y$ gives $\langle G'_t(y)-G'_t(y'),y-y'\rangle\ge0$. Subtract the two inverse equations to obtain

   $$
     \epsilon\|y-y'\|^2
       \le\langle G'_t(y)-G_t(y),y-y'\rangle
       \le\beta\|y-y'\|.
   $$

   Hence $\epsilon\|y-y'\|\le\beta$. The difference of map values is $\epsilon\|y-y'(x)\|$ by those same equations. For the derivatives use the inverse difference formula of [calculus](#19_paths/2_bridge::lem::calculus) and the Lipschitz estimate there for $DG'_t$ to get

   $$
     \|DB(x)-DB_l(x)\|_2\le \frac{2}{\epsilon}
                           \left(\beta+\frac{c\beta}{\epsilon\sqrt t}\right).
   $$

   Since $t^{-1/2}\le\sqrt{2J}R^{-1150}$, all factors outside $e^{-JR/4}$ are bounded by fixed powers of $R$ and $1+J$ times absolute constants. Their logarithms are $o(JR)$ uniformly for $J\ge\log2$. The stated sum is at most $e^{-JR/8}$, and rotating back preserves both norms. $\blacksquare$
