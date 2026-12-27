---
namespace: 5_caps/3_posteriors
imports:
  - ../1_foundations/1_notation.md
  - 2_conjugacy.md
---

# Conditional samples and translated moments

We work with the balls and sets in [test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets). A short test bounds conditional moments even when many individual differences have no coefficient estimate. This permits a common test set for all fixed enlargements of the balls.

---

<a id="5_caps/3_posteriors::as::local_model"></a>`as::local_model` << [5_caps/2_conjugacy::as::volume](2_conjugacy.md#5_caps/2_conjugacy::as::volume), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Assumption (A local unitary model).**
Assume [volume](2_conjugacy.md#5_caps/2_conjugacy::as::volume). Let $\pi$ be a local unitary model of dimension $d$ and error $\epsilon\le X^{-600}$ on $V_{(\log X)^6}$. For a fixed $0<c<1$ suppose

$$
e^{1-W}\le T(V_2)\le 1-c .
$$

We use fixed radii in the sets $C_s$, including all partial products in the calculations. Their containment in the model domain follows from [test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets).

---

<a id="5_caps/3_posteriors::def::states"></a>`def::states` << [as::local_model](#5_caps/3_posteriors::as::local_model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [5_caps/2_conjugacy::def::test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets)

**Definition (Matrix vectors and translations).**
A matrix vector $\gamma$ has $d$ rows and any finite number of columns. Its inner product with $\xi$ of the same size is $\operatorname{tr}(\gamma^*\xi)$, and its norm $\|\gamma\|_2$ is Hilbert–Schmidt. For $\|\gamma\|_2=1$ the matrix $\gamma\gamma^*$ is a density matrix and every density matrix arises this way. Define

$$
F_\gamma(x)=\langle\gamma,\pi(x)\gamma\rangle,\qquad
t(\gamma)=\max_{x\in\mathcal X}|F_\gamma(x)| ,
$$

using zero for an empty maximum. For any probability $\sigma$ on a fixed $C_p$ let $\gamma^\sigma$ be the horizontal concatenation of the matrices $\sqrt{\sigma(k)}\pi(k)\gamma$ over $k$. This operation preserves norms and is linear for fixed $\sigma$. For a unit matrix vector $\gamma$, local multiplication twice gives

$$
\left| F_{\gamma^\sigma}(x)-\mathbb E_{k\sim\sigma} F_\gamma(k^{-1}xk)\right|
\le 2\epsilon
$$

for all $x$ in any fixed $C_s$. Throughout this chapter the moment orders are

$$
m=2\left\lfloor h/(4000W)\right\rfloor,\qquad j=2m.
$$

In particular $\log X=o(m)$, $m=o(h)$ and $j\sim h/(1000W)$.

---

<a id="5_caps/3_posteriors::lem::conditional_moment"></a>`lem::conditional_moment` << [as::local_model](#5_caps/3_posteriors::as::local_model), [def::states](#5_caps/3_posteriors::def::states), [5_caps/2_conjugacy::def::test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets)

**Lemma (A bound from average collision probability).**
Let $\gamma$ be a unit matrix vector and let $\max(t(\gamma),e^{-3W})\le t\le1$. Given an observation, let $U,U'$ be conditionally independent samples of the same conditional law on $A$. Suppose their unconditional collision probability is at most $e^{-h/2}$. Then

$$
\|\langle\pi(U)\gamma,\pi(U')\gamma\rangle\|_{L^j}\le (1+o(1))t .
$$

The error is uniform in the choice of vector and sampling law.

**Proof.**
Put $v_a=\pi(a)\gamma$ and $R_{aa'}=|\langle v_a,v_{a'}\rangle|^j$. This is the exact Gram matrix of $v_a^{\otimes m}\otimes\overline{v_a}^{\otimes m}$. By [test_bounds](2_conjugacy.md#5_caps/2_conjugacy::lem::test_bounds), the entrywise product of $R$ and $N-\mathbf1\mathbf1^\top$ is positive semidefinite, as is seen by tensoring Gram vectors. For each conditional probability vector $q$ we obtain

$$
\begin{aligned}
\sum_{a,a'}q_aq_{a'} R_{aa'}
 &\le \sum_{a,a'}q_aq_{a'}R_{aa'}N(a,a')\\
 &\le e^{o(h/W)}(t+\epsilon)^j
       +\tfrac12\sum_{a,a'}q_aq_{a'}R_{aa'}
       +e^{o(h)}\sum_a q_a^2 .
\end{aligned}
$$

For the first term on the last line, $a\ne a'$ and $N(a,a')\ge1/2$, so that $a^{-1}a'\in\mathcal X$. We used one local multiplication before taking powers. The second term bounds all remaining off-diagonal entries. The diagonal term uses only the collision probability. Absorb the middle term, average over the observation and take the $j$th root. The result is at most

$$
(1+o(1))(t+\epsilon)+\exp((-h/2+o(h))/j).
$$

Since the exponential term is at most $e^{-400W}$ for large $X$ and $t\ge e^{-3W}\ge X^{-13}$, both errors are $o(t)$. $\blacksquare$

---

<a id="5_caps/3_posteriors::lem::translated_moment"></a>`lem::translated_moment` << [as::local_model](#5_caps/3_posteriors::as::local_model), [def::states](#5_caps/3_posteriors::def::states), [5_caps/2_conjugacy::def::test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets)

**Lemma (Translated samples).**
For a unit $\gamma$ and $\max(t(\gamma),e^{-3W})\le t\le1$, let $\sigma$ be any probability on $C_p$. Let $Y,Y'$ be independent samples from a common law on $C_a$ of largest atom at most $e^{-3h/4}$, where $a,p$ are fixed. Then

$$
\|\mathbb E\pi(Y)\gamma^\sigma\|_2^2
\le \|\langle\pi(Y)\gamma^\sigma,\pi(Y')\gamma^\sigma\rangle\|_{L^j}
\le (1+o(1))t .
$$

**Proof.**

1. **Conditioning for one translate.**
   Fix $k\in C_p$. Let $U$ be independent uniform on $A$, and observe $Z=YkU^{-1}\in C_{a+p+1}$. If $q_z$ denotes the conditional law of $U$ given $Z=z$, the expected collision probability satisfies

   $$
   \begin{aligned}
   \sum_z\Pr(Z=z)\sum_s q_z(s)^2
   &\le\sum_z\max_s\Pr(Z=z,U=s)\\
   &\le |C_{a+p+1}|\,|A|^{-1}\max_y\Pr(Y=y)
     \le e^{-3h/4+o(h)}.
   \end{aligned}
   $$

   Indeed, $z,s,k$ determine $Y$. This is at most $e^{-h/2}$, so [conditional_moment](#5_caps/3_posteriors::lem::conditional_moment) applies.

2. **Removing the observation.**
   Set $\widetilde v=\pi(Z)\pi(U)\gamma$ and $P(v)=v^{\otimes m}\otimes\overline v^{\otimes m}$. For an independent copy $\widetilde v'$,

   $$
   \begin{aligned}
   \mathbb E|\langle\widetilde v,\widetilde v'\rangle|^j
   &=\|\mathbb E P(\widetilde v)\|^2\\
   &\le\mathbb E\|\mathbb E(P(\widetilde v)\mid Z)\|^2
    =\mathbb E|\langle\pi(U)\gamma,\pi(U^\circ)\gamma\rangle|^j ,
   \end{aligned}
   $$

   where $U^\circ$ is a conditionally independent copy given the same $Z$. The common unitary matrix $\pi(Z)$ cancels. Since $ZU=Yk$, two local multiplications change $\widetilde v$ to $\pi(Y)\pi(k)\gamma$ with norm error at most $2\epsilon$. The resulting inner product changes by at most $4\epsilon$, added after taking the $L^j$ norm.

3. **Averaging.**
   For the concatenated vector, the inner product is the $\sigma$-average of the fixed-$k$ inner products with the same independent $Y,Y'$. The triangle inequality in $L^j$ gives the upper bound. The lower bound follows by taking the expectation of the inner product. $\blacksquare$

---

<a id="5_caps/3_posteriors::lem::test_floor"></a>`lem::test_floor` << [as::local_model](#5_caps/3_posteriors::as::local_model), [def::states](#5_caps/3_posteriors::def::states), [5_caps/2_conjugacy::def::test_sets](2_conjugacy.md#5_caps/2_conjugacy::def::test_sets)

**Lemma (The restricted tests retain a lower bound).**
For all sufficiently large $X$, every unit matrix vector $\gamma$ satisfies $t(\gamma)\ge e^{-2W}$. In particular $\mathcal X$ is nonempty.

**Proof.**
Put $a_0=e^{1-W}$. Take $\sigma$ uniform on $A=V_1$. Applying the lower bound on $T(V_2)$ to $\gamma^\sigma$ gives some $1\ne x\in V_2$ for which

$$
\left|\mathbb E_{g\in A} F_\gamma(g^{-1}xg)\right|\ge a_0-2\epsilon .
$$

Rotate by a unit scalar to make the mean real and nonnegative. Since each real part is at most one, at least $(a_0/3)|A|$ elements $g$ satisfy $|F_\gamma(g^{-1}xg)|\ge a_0/2$ for large $X$. Indeed $2\epsilon=o(a_0)$. The fibers have size at most $\exp(o(h/W))$ by the centralizer bound on $AA^{-1}$. Thus there are at least $(a_0/3)|A|\exp(-o(h/W))$ distinct such conjugates $y$ in $V_4$.

Take $Y,Y'$ independent uniform on $V_5$. For each such $y$, all $|A|$ pairs $(s,sy)$ with $s\in A$ belong to $V_5\times V_5$. Distinct $y$ give disjoint families of pairs. Since $\log |V_5|=h+o(h)$ and $W=o(h)$, the event

$$
|\langle\pi(Y)\gamma,\pi(Y')\gamma\rangle|\ge a_0/3
$$

has probability at least $\exp(-o(h))$. Here the approximation of the inner product by $F_\gamma(y)$ costs at most $\epsilon$.

Apply [translated_moment](#5_caps/3_posteriors::lem::translated_moment) with the point mass at the identity and $t=\max(t(\gamma),e^{-3W})$. The samples lie in $C_5$ and their atoms are at most $e^{-h}$. Hence

$$
(1+o(1))t\ge (a_0/3)\exp(-o(h)/j)=\exp(-W-o(W)).
$$

As $W\to\infty$, this forces $t(\gamma)\ge e^{-2W}$. $\blacksquare$
