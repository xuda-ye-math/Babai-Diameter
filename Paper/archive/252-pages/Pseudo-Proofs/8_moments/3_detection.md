---
namespace: 8_moments/3_detection
imports:
  - ../1_foundations/1_notation.md
  - 1_tests.md
  - 2_mixture.md
---

# Small coefficients and a dimension obstruction

A coefficient gap on the retained differences has two consequences. To obtain a single state with small coefficients throughout a ball, we control the sizes of conjugacy fibers on that ball. The dimension obstruction uses only the original retained differences.

---

<a id="8_moments/3_detection::thm::detection"></a>`thm::detection` << [8_moments/1_tests::as::screen](1_tests.md#8_moments/1_tests::as::screen), [8_moments/1_tests::def::density](1_tests.md#8_moments/1_tests::def::density), [8_moments/1_tests::def::retained](1_tests.md#8_moments/1_tests::def::retained), [8_moments/1_tests::as::fibers](1_tests.md#8_moments/1_tests::as::fibers), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Theorem (Two consequences of a coefficient gap).**
Assume [screen](1_tests.md#8_moments/1_tests::as::screen) and [fibers](1_tests.md#8_moments/1_tests::as::fibers). For a fixed $0<\alpha<1$ suppose there is a state $\rho_0$ with

$$
    a_0\|\rho_0\|\le1,\qquad
    |\operatorname{tr}(\rho_0\pi(x))|\le1-\alpha\quad(x\in\mathcal X).
$$

In particular, if $a_0=d$ and $d^{-1}|\operatorname{tr}\pi(x)|\le1-\alpha$ for $1\ne x\in V_2$, one can take $\rho_0=I/d$.

1. If $\max_{1\ne x\in V_L}\log|C_G(x)\cap V_L|=o(H/w)$, then for all sufficiently large parameters there is a state $\rho$ with

   $$
       a_0\|\rho\|=O_\alpha(1),\qquad
       |\operatorname{tr}(\rho\pi(z))|\le 2e^{-w}
                     \quad(1\ne z\in V_2).
   $$

   More generally, the same conclusion on $V_a\setminus\{1\}$ holds under the initial hypotheses and the following additional conditions for some $s\ge1$ and $a>0$, both allowed to vary.

   $$
     V_{2s+a+1}\subseteq\Omega,\qquad
     \log\frac{|V_{2s+a+1}|}{|V_s|}
          +\max_{1\ne z\in V_a}\log|C_G(z)\cap V_{2s}|\le H/4 .
   $$

2. The initial hypotheses alone are impossible when $w=\log(2d)$.

**Proof.**

1. **A common state.**
   The vector $\sqrt{\rho_0}$ has density at most one and $t(\sqrt{\rho_0})\le1-\alpha$ by [density](1_tests.md#8_moments/1_tests::def::density) and [retained](1_tests.md#8_moments/1_tests::def::retained). Choose a unit matrix vector $\gamma$ by [mixture](2_mixture.md#8_moments/2_mixture::lem::mixture), giving $\beta(\gamma)=O_\alpha(1)$ and $t(\gamma)<e^{-2w}$.

   Use the more general hypotheses and take $g$ uniform on $V_s$. For fixed $1\ne z\in V_a$ put $Y=g^{-1}zg$. This lies in $S=V_{2s+a}$. If $g,g'$ give the same value of $Y$, then $gg'^{-1}\in C_G(z)\cap V_{2s}$. Fixing one of them bounds the size of that fiber by the size of this intersection. Thus

   $$
      |SA^{-1}|\max_y\Pr(Y=y)
        \le\frac{|V_{2s+a+1}|}{|V_s|}\,|C_G(z)\cap V_{2s}|
        \le e^{H/4}.
   $$

   By [translated](1_tests.md#8_moments/1_tests::lem::translated) with $k=1$ and $u=e^{-2w}$,

   $$
       \|(\mathbb E\pi(Y))\gamma\|_2^2\le(1+o(1))e^{-2w}.
   $$

   The distribution of $g$ is independent of the choice of $z$. Use the same state

   $$
        \rho=\mathbb E_{g\in V_s}\pi(g)\gamma\gamma^*\pi(g)^*
   $$

   for all $z$. By convexity $a_0\|\rho\|\le\beta(\gamma)$. Since $g,z,zg,g^{-1}zg$ all lie in $\Omega$, [screen](1_tests.md#8_moments/1_tests::as::screen) on $\gamma$ first for $z,g$ and then for $g^{-1},zg$ gives

   $$
     \begin{aligned}
       |\operatorname{tr}(\rho\pi(z))|
       &=\left|\mathbb E_g\langle\gamma,\pi(g)^*\pi(z)\pi(g)\gamma\rangle\right|\\
       &\le|\langle\gamma,(\mathbb E\pi(Y))\gamma\rangle|+O_\alpha(\epsilon)\\
       &\le (1+o(1))e^{-w}+O_\alpha(\epsilon)\le 2e^{-w}.
     \end{aligned}
   $$

   In the first formulation take $s=1$ and $a=2$. Then $2s+a+1=5\le L$ and both terms in the required logarithmic bound are $o(H)$.

2. **The dimension obstruction.**
   Apply [mixture](2_mixture.md#8_moments/2_mixture::lem::mixture) directly to $\sqrt{\rho_0}$ to get $\gamma$ as above. For independent uniform $U,U'$ on $A$ the collision probability is $e^{-H}$. With no observation and $u=e^{-2w}$, [posterior](1_tests.md#8_moments/1_tests::lem::posterior) gives

   $$
       \|\langle\pi(U)\gamma,\pi(U')\gamma\rangle\|_{L^2}
       \le\|\langle\pi(U)\gamma,\pi(U')\gamma\rangle\|_{L^p}
       \le(1+o(1))e^{-2w}.
   $$

   The vectors $v_U=\pi(U)\gamma$ lie in the image of the linear map $M\mapsto M\gamma$ on complex $d\times d$ matrices, of dimension at most $d^2$ regardless of the number of columns of $\gamma$. Let $T$ be the average of the rank-one orthogonal projections onto $\mathbb C v_U$ in the matrix Hilbert space. It has trace one. Cauchy–Schwarz on its eigenvalues and independence give

   $$
      d^{-2}\le\operatorname{tr}(T^2)
         =\mathbb E|\langle v_U,v_{U'}\rangle|^2 .
   $$

   Thus $d^{-1}\le(1+o(1))e^{-2w}$, impossible for $e^w=2d$. $\blacksquare$
