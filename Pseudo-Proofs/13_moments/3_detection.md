---
namespace: 13_moments/3_detection
imports:
  - 1_tests.md
  - 2_mixture.md
  - ../1_foundations/1_notation.md
---

# Detecting a centralizer in one coordinate

A trace gap forces a large centralizer on a short interval. A separate projection argument will let us apply this estimate on a single coordinate.

---

<a id="13_moments/3_detection::thm::detection"></a>`thm::detection` << [13_moments/1_tests::as::screen](1_tests.md#13_moments/1_tests::as::screen), [13_moments/1_tests::def::retained](1_tests.md#13_moments/1_tests::def::retained), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Theorem (Two consequences of the trace gap).**
Suppose the screen assumptions hold and there is a fixed $0<\alpha<1$ with

$$
            d^{-1}|\operatorname{tr}\pi(x)|\le1-\alpha
                           \quad(x\in V_2\setminus\{1\}).
$$

Then the following statements hold for sufficiently large parameters.

1. There is a state $\rho$ with $d\|\rho\|=O_\alpha(1)$ such that $|\operatorname{tr}(\rho\pi(z))|\le 2e^{-W}$ for all $z\in V_2\setminus\{1\}$.
2. The assumptions are impossible when $W=\log(2d)$.

**Proof.**

1. **A common state.**
   Use $\gamma_0=I/\sqrt d$, so $\beta(\gamma_0)=1$ and $t(\gamma_0)\le1-\alpha$. Choose $\gamma$ by [mixture](2_mixture.md#13_moments/2_mixture::lem::mixture), giving $\beta(\gamma)=O_\alpha(1)$ and $t(\gamma)<e^{-2W}$.

   For $1\ne z\in V_2$ let $g$ be uniform on $V_1$ and put $Y=g^{-1}zg$. Its point masses are at most $e^{-h+\Gamma}\le e^{-7h/8}$, since the conjugation fibers have size at most $|C_G(z)\cap V_2|$. As $Y\in V_4$, [translated](1_tests.md#13_moments/1_tests::lem::translated) with identity translation gives

   $$
       \|(\mathbb E\pi(Y))\gamma\|_2^2\le(1+o(1))e^{-2W}.
   $$

   Use $\rho=\mathbb E_g\pi(g)\gamma\gamma^*\pi(g)^*$ for all $z$. By convexity $d\|\rho\|\le\beta(\gamma)$. The coefficient at $z$ differs from $\langle\gamma,(\mathbb E\pi(Y))\gamma\rangle$ by at most $2\sqrt{\beta(\gamma)}\epsilon$. Cauchy–Schwarz gives the claim.

2. **Dimension obstruction.**
   Take $\gamma$ as in the first part. For independent uniform $U,U'$ on $A$, the matrices $\pi(U)\gamma$ are unit vectors in a space of complex dimension at most $d^2$, since they belong to the image of $M\mapsto M\gamma$. The average rank-one projection has trace one, so the trace of its square is at least $1/d^2$. Therefore

   $$
       d^{-1}\le \|\langle\pi(U)\gamma,\pi(U')\gamma\rangle\|_{L^2}
              \le(1+o(1))e^{-2W},
   $$

   using [posterior](1_tests.md#13_moments/1_tests::lem::posterior) with $u=e^{-2W}$ and no observation. This contradicts $e^W=2d$. $\blacksquare$

---

<a id="13_moments/3_detection::lem::projection"></a>`lem::projection` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Finding a coordinate).**
Let $\Lambda\le\prod_{i=1}^m T_i$ be a subgroup of a finite product and let $\mathcal V_s$ be increasing balls in $\Lambda$. Let $t\ge1$, $s\ge2t$, $v\ge s+3t$ and assume

$$
 h_*=\log|\mathcal V_t|\to\infty,\qquad
 \log|\mathcal V_v|=(1+o(1))h_*,\qquad
  1\in\mathcal N\subseteq\mathcal V_v,\qquad
                 \log|\mathcal N|\le h_*/4 .
$$

Suppose $\log|C_\Lambda(z)\cap\mathcal V_{2t}|=o(h_*)$ uniformly for $z\in\mathcal V_s\setminus\mathcal N$. Some single coordinate $i$ satisfies

$$
   \ker\operatorname{pr}_i\cap\mathcal V_s\subseteq\mathcal N,
         \qquad \log|\operatorname{pr}_i\mathcal V_t|\ge 3h_*/4 .
$$

**Proof.**
For a coordinate subset $I$ whose kernel meets $\mathcal V_s\setminus\mathcal N$, choose a point $z$ there. Conjugating it by $\mathcal V_t$ gives a subset of the same kernel of size at least $\exp(h_*-o(h_*))$. Multiply this subset on the left by representatives of the distinct projections of $\mathcal V_t$. The products for different projections are disjoint and lie in $\mathcal V_v$. Thus $\log|\operatorname{pr}_I\mathcal V_t|=o(h_*)$.

For every other subset $I$, each fiber on $\mathcal V_t$ translates into $\mathcal N$ since $2t\le s$. Its projection therefore has log size at least $3h_*/4$. If every single coordinate were of the first kind, adding coordinates one at a time would increase the log size by at most $o(h_*)$ at each step, uniformly in the number of coordinates. It could never cross the gap between the two alternatives. The full projection has log size $h_*$, proving the result. $\blacksquare$
