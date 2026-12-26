---
namespace: 5_caps/5_obstruction
imports:
  - ../1_foundations/1_notation.md
  - 2_conjugacy.md
  - 3_posteriors.md
  - 4_averaging.md
---

# Two averages and a commutator

We apply the same test twice. The first average detects a component of a minimizing vector. The second detects a component of the remainder. A commutator nearly fixes both components, although its largest atom is small enough for the translated moment bound.

---

<a id="5_caps/5_obstruction::thm::local_obstruction"></a>`thm::local_obstruction` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Theorem (Local obstruction).**
Let $X\to\infty$, $\log|G|\le X$, and let $(V_s)$ be increasing balls in $G$. Write $h=\log|V_1|$. Fix $0<c<1$ and take $W\to\infty$ with $W\le 1+4\log X$ and $W\log X=o(h)$. Suppose

$$
\log|V_{(\log X)^6}|=h+o(h),\qquad
\max_{1\ne x\in V_{(\log X)^6}}\log|C_G(x)\cap V_{(\log X)^6}|=o(h/W).
$$

Then for all sufficiently large $X$ there is no local unitary model $\pi$ on $V_{(\log X)^6}$ of error at most $X^{-600}$ satisfying

$$
e^{1-W}\le T(V_2)\le 1-c .
$$

**Proof.**

1. **Minimize on the restricted tests.**
   Otherwise we have [local_model](3_posteriors.md#5_caps/3_posteriors::as::local_model) along a subsequence. Use $\mathcal X,D,C_s$ from [test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets) and the notation of [states](3_posteriors.md#5_caps/3_posteriors::def::states). Take a unit matrix vector $\gamma$ minimizing $t(\gamma)$ and write the minimum as $t$. It is attained by compactness of density matrices and depends on a vector only through its density matrix. By [test_floor](3_posteriors.md#5_caps/3_posteriors::lem::test_floor) and $\mathcal X\subseteq V_2\setminus\{1\}$,

   $$
   e^{-2W}\le t\le T(V_2)\le 1-c .
   $$

   Fix $\theta>0$ sufficiently small in terms of $c$, with $\theta<1/100$, and take the corresponding $\zeta$ from [common_average](4_averaging.md#5_caps/4_averaging::lem::common_average). In all estimates below $\epsilon=X^{-600}$ is negligible compared to $t^2$. For any fixed $p$ and any probability $\sigma$ on $C_p$, apply the minimum to the unit vector obtained by concatenating $|D|^{-1/2}\pi(g)\gamma^\sigma$ for $g\in D$. Thus

   $$
   \max_{x\in\mathcal X}\left|\mathbb E_{g\in D} F_{\gamma^\sigma}(g^{-1}xg)\right|
      \ge t-2\epsilon .
   $$

   This is the [witness](4_averaging.md#5_caps/4_averaging::def::witness) condition. Choose a fixed integer $J$ with $(1-\zeta/2)^J<c/20$ and put $p=400\cdot 2^J$. Use [common_average](4_averaging.md#5_caps/4_averaging::lem::common_average) to obtain $P,Z_1$. Set

   $$
   \gamma_1=P\gamma,\qquad \gamma_2=(I-P)\gamma,\qquad
   b=\|\gamma_2\|_2^2=1-t+O(\theta t)\ge c/2,\qquad
   \xi=\gamma_2/\sqrt b .
   $$

   For $x\in\mathcal X$, both $\langle\gamma,P\gamma\rangle$ and $\langle\pi(x)\gamma,P\pi(x)\gamma\rangle$ are at most $(1+o(1))t$. Cauchy–Schwarz for the positive form of $P$ gives $|\langle P\gamma,\pi(x)\gamma\rangle|\le(1+o(1))t$. The other cross term has the same bound by using $x^{-1}\in C_p$. Also $\|P\gamma\|_2^2\le(1+o(1))t$. Expanding the coefficient of $\gamma_2$ and dividing by $b$ yields $t(\xi)\le10t/c$.

2. **Translate the remainder.**
   For $100\le s\le100\cdot2^J$ define

   $$
   z(s)=\min_{\lambda\text{ on } C_s}t(\xi^\lambda)
   $$

   over probability laws. These minima exist by compactness and decrease weakly with $s$. They lie between $t$ and $10t/c$, by the defining minimum and the point mass at the identity. Thus $z(2s)\ge(1-\zeta/2)z(s)$ for some $s=100\cdot 2^i$, $0\le i<J$. Otherwise multiplying the $J$ inequalities would give $z(100\cdot2^J)<t$.

   Take a minimizer $\lambda$ at $s$ and put

   $$
   \Gamma=\gamma^\lambda,\qquad
   \Gamma_i=\gamma_i^\lambda\ (i=1,2),\qquad
   \Xi=\xi^\lambda=\Gamma_2/\sqrt b,\qquad t_2=z(s).
   $$

   For any probability $\sigma$ on $C_{40}$, draw $g$ uniformly in $D$ and independent $u\sim\sigma,\ k\sim\lambda$. The product $guk$ belongs to $C_{2s}$. Applying the minimum at $2s$ to its law gives

   $$
   \max_{x\in\mathcal X}\left|\mathbb E_{g\in D}F_{\Xi^\sigma}(g^{-1}xg)\right|
   \ge z(2s)-6\epsilon\ge(1-\zeta)t_2 .
   $$

   Indeed replacing $\pi(guk)$ by $\pi(g)\pi(u)\pi(k)$ on the two sides of the inner product costs $4\epsilon$, and conjugating $\pi(x)$ costs $2\epsilon$. Consequently [common_average](4_averaging.md#5_caps/4_averaging::lem::common_average) applies to $(\Xi,t_2,40)$. Denote its outputs by $P',Z_2$, taking $Z_1,Z_2$ independently. Write $\Gamma_3=P'\Gamma_2$.

3. **Keep both components.**
   We have $\Gamma=\Gamma_1+\Gamma_2$ and

   $$
   \|\Gamma_1\|_2^2\ge(1-4\theta)t,\qquad
   \|\Gamma_3\|_2^2\ge(1-4\theta)bt_2 .
   $$

   Uniformly for $v\in C_{40}$ the two applications give

   <a id="5_caps/5_obstruction::ineq::components"></a>`ineq::components`
   $$
   \begin{aligned}
   \|P\pi(v)\Gamma-\pi(v)\Gamma_1\|_2^2
    +\mathbb E\|(\pi(Z_1)-I)\pi(v)\Gamma_1\|_2^2&\le 200\theta t,\\
   \|P'\pi(v)\Gamma_2-\pi(v)\Gamma_3\|_2^2
    +\mathbb E\|(\pi(Z_2)-I)\pi(v)\Gamma_3\|_2^2&\le 60\theta bt_2 .
   \end{aligned}
   $$

   For the first line use the first application at $vk\in C_p$ and average over $k\sim\lambda$. Replacing $\pi(vk)$ by $\pi(v)\pi(k)$ costs at most $2\epsilon$ in each norm. Squaring with $(a+b)^2\le 2a^2+2b^2$ gives the displayed constant. The second line uses the second application multiplied by $b$.

   Put $Z=Z_1Z_2Z_1^{-1}Z_2^{-1}\in C_{24}$ and $M=\mathbb E\pi(Z)$. In a product of four matrices the local error is at most $3\epsilon$. To estimate the displacement of $\Gamma_1$, condition on $Z_2$ and delete the two occurrences of $\pi(Z_1)^{\pm1}$ from right to left. Their errors have the bounds of the first line of [components](#5_caps/5_obstruction::ineq::components) at $v=Z_2^{-1}$ and $v=1$, since a unitary and its inverse have identical displacements. For $\Gamma_3$ condition on $Z_1$ and delete $\pi(Z_2)^{\pm1}$ at $v=1$ and $v=Z_1^{-1}$. The remaining pairs cancel. The triangle inequality and Jensen's inequality yield

   $$
   \|M\Gamma_1-\Gamma_1\|_2\ll\sqrt{\theta t},\qquad
   \|M\Gamma_3-\Gamma_3\|_2\ll\sqrt{\theta bt_2}.
   $$

4. **Contradict the moment bound.**
   Average the first terms of [components](#5_caps/5_obstruction::ineq::components) over $v=Z$. The preceding bounds give

   $$
   \|PM\Gamma-\Gamma_1\|_2\ll\sqrt{\theta t},
   \quad
   \|(I-P)M\Gamma-M\Gamma_2\|_2\ll\sqrt{\theta t},
   \quad
   \|P'M\Gamma_2-\Gamma_3\|_2\ll\sqrt{\theta bt_2}.
   $$

   Since $P^2+(I-P)^2\preceq I$ and $P'$ is a contraction, we may bound $\|M\Gamma\|_2^2$ below by the sum of the squared norms of $PM\Gamma$ and $P'(I-P)M\Gamma$. As $bt_2\ge ct/2$, this gives

   $$
   \|M\Gamma\|_2^2\ge (1-O(\sqrt\theta))t+(1-O_c(\sqrt\theta))bt_2
                      \ge (1+c/4)t .
   $$

   All constants in the error bounds before using $bt_2\ge ct/2$ are absolute. This justifies choosing $\theta$ sufficiently small in terms of $c$ before choosing $\zeta$ and $J$.

   Conversely, for fixed $Z_1\ne1$ and fixed value of $Z$, the possible $Z_2\in C_6$ lie in a coset of $C_G(Z_1)$. Taking differences with one of them embeds that fiber into $C_G(Z_1)\cap C_{12}$. Its size is at most $e^{o(h/W)}$. By the bounds on the atoms of the two independent samples, including $\Pr(Z_1=1)$ separately, we obtain

   $$
   \max_z\Pr(Z=z)\le e^{-9h/10}(1+e^{o(h/W)})\le e^{-3h/4}.
   $$

   Apply [translated_moment](3_posteriors.md#5_caps/3_posteriors::lem::translated_moment) with $\gamma$, translation law $\lambda$ and sample $Z$. It yields $\|M\Gamma\|_2^2\le(1+o(1))t$, a contradiction. $\blacksquare$
