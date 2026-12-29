---
namespace: 8_moments/1_tests
imports:
  - ../1_foundations/1_notation.md
  - ../4_caps/2_conjugacy.md
---

# Conditional moments on retained differences

We test a set of differences using matrix vectors of bounded density. The density scale can differ from the dimension. Positivity of the kernel lets us restrict the centralizer estimates to the selected differences. All asymptotic estimates below apply for sufficiently large indices of the sequence.

---

<a id="8_moments/1_tests::def::density"></a>`def::density` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Definition (Density and multiplication errors).**
Let $\Omega$ be a symmetric subset of a finite group $G$ containing $1$. Let $\pi:\Omega\to\mathrm U(d)$ preserve the identity and inversion, and let $a_0>0$. We call any complex matrix $v$ with $d$ rows, finitely many columns and $\|v\|_2=1$ a unit matrix vector. Its state, coefficient and density are

$$
     \rho=vv^*,\qquad F_v(x)=\langle v,\pi(x)v\rangle
           =\operatorname{tr}(\rho\pi(x)),\qquad
     \beta(v)=a_0\|\rho\|=a_0\|v\|^2.
$$

Every state occurs by taking $v=\sqrt\rho$. For $x,y,xy\in\Omega$ write $\mathcal L(x,y)=\pi(x)\pi(y)-\pi(xy)$. For every contraction $T$ on $\mathbb C^d$,

$$
 \|\mathcal L(x,y)Tv\|_2
   \le\min\left\{\|\mathcal L(x,y)\|,\frac{\|\mathcal L(x,y)\|_2}{\sqrt{a_0}}\sqrt{\beta(v)}\right\}.
$$

Indeed $\|Tv\|_2\le1$ and $\|Tv\|\le\|v\|$, so the two bounds follow by using the operator norm on the first and on the second factor, respectively.

---

<a id="8_moments/1_tests::as::screen"></a>`as::screen` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [def::density](#8_moments/1_tests::def::density)

**Assumption (Volume and errors on test vectors).**
Consider a sequence of increasing balls $(V_s)_{s>0}$ in finite groups $G$ with $w\to\infty$. Let $n\ge\lceil w^2\rceil$ be an integer and $L\ge20n^2$ a real radius. Require

$$
   H=\log |V_1|,\qquad w^2=o(H),\qquad \log|V_L|=H+o(H).
$$

The default choices are $n=\lceil w^2\rceil$ and $L=w^6$, which satisfy the radius condition eventually. Use $\pi,\Omega,d,a_0$ as in [density](#8_moments/1_tests::def::density), with $\Omega\supseteq V_L$. For every fixed $B_0\ge1$ assume that eventually

$$
 \|\mathcal L(x,y)Tv\|_2\le\sqrt{B_0}\,\epsilon,\qquad \epsilon=e^{-100w},
$$

whenever $x,y,xy\in\Omega$, $\beta(v)\le B_0$ and $T$ is a contraction. The bound holds, for example, under an operator norm error $\epsilon$ or a Hilbert–Schmidt error $\sqrt{a_0}\epsilon$. When $a_0=d$, the latter is an error $\epsilon$ in normalized Hilbert–Schmidt norm. All estimates for vectors of bounded density will be uniform for each fixed bound, including for varying numbers of columns.

---

<a id="8_moments/1_tests::def::retained"></a>`def::retained` << [as::screen](#8_moments/1_tests::as::screen), [def::density](#8_moments/1_tests::def::density), [4_caps/2_conjugacy::def::kernel](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::def::kernel)

**Definition (Retained tests and moment order).**
Use integer indices $0\le i<n$ in both minimizations. Minimize $\log(|V_{b+2}|/|V_b|)$ over $b=1+2i$. With this $b$ minimize $\log(|V_{r+b}|/|V_r|)$ over $r=(1+i)b$. Ties may be resolved arbitrarily. Put

$$
      A=V_1,\qquad B=V_b,\qquad D=V_r,\qquad C_s=V_{sr}.
$$

Use $N,\mathcal X,M_1,M_2$ from [kernel](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::def::kernel) for these sets. For unit matrix vectors put

$$
 t(v)=\max_{x\in\mathcal X}|F_v(x)|,\qquad
 p=2\left\lfloor\frac{H}{2000w}\right\rfloor.
$$

We take empty maxima of nonnegative quantities to be zero. The order $p$ is even and $p\sim H/(1000w)$, so $w=o(p)$ and $p=o(H)$. Since $1\le b\le r\le n(2n-1)$, the ball $C_6$ is contained in $V_L$.

---

<a id="8_moments/1_tests::lem::kernel_bounds"></a>`lem::kernel_bounds` << [as::screen](#8_moments/1_tests::as::screen), [def::retained](#8_moments/1_tests::def::retained), [4_caps/2_conjugacy::def::kernel](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::def::kernel)

**Lemma (Volume increments and kernel positivity).**
Under the volume and error assumptions, the choices of radii give $\log(M_1 M_2)=o(H/n)$ and

$$
 N\succeq\mathbf1\mathbf1^\top,\qquad N(a,a)=e^{o(H)} .
$$

**Proof.**
In the two minimizations of [retained](#8_moments/1_tests::def::retained) the logarithmic increments telescope separately. Their last endpoints are $2n+1$ and $(n+1)b$, both at most $L$. Each sum is at most $\log |V_L|-H=o(H)$, so each minimum is $o(H/n)$. The inclusions $AB^{-1}A^{-1}\subseteq V_{b+2}$ and $B^{-1}D\subseteq V_{r+b}$ thus give the bound on $M_1 M_2$, since each ratio is at least one. Part 1 of [three_sets](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::lem::three_sets) gives positivity after subtraction of the constant matrix, and the diagonal lies between $1$ and $|V_L|/|A|$. $\blacksquare$

---

<a id="8_moments/1_tests::as::fibers"></a>`as::fibers` << [as::screen](#8_moments/1_tests::as::screen), [def::retained](#8_moments/1_tests::def::retained), [4_caps/2_conjugacy::def::kernel](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::def::kernel)

**Assumption (Conjugacy fibers for retained differences).**
Assume

$$
 \max_{x\in\mathcal X}\log c_B(x)
      =\max_{x\in\mathcal X}\log|C_G(x)\cap BB^{-1}|=o(H/w).
$$

A sufficient condition is $\max_{1\ne x\in V_L}\log |C_G(x)\cap V_L|=o(H/w)$, since $\mathcal X\subseteq V_2$ and $BB^{-1}\subseteq V_{2b}\subseteq V_L$.

---

<a id="8_moments/1_tests::lem::test_probabilities"></a>`lem::test_probabilities` << [as::screen](#8_moments/1_tests::as::screen), [def::retained](#8_moments/1_tests::def::retained), [as::fibers](#8_moments/1_tests::as::fibers), [4_caps/2_conjugacy::def::kernel](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::def::kernel)

**Lemma (Probability of a conjugate).**
Under the volume, error and fiber assumptions the off-diagonal entries of $N$ lie in $[0,e^{o(p)}]$. For each $x\in\mathcal X$ and each $E\subseteq D$ with $|E|\ge e^{-4w}|D|$, some right translate $Ak\subseteq C_3$ has the following property. Independent uniform $Y,Y'$ on it satisfy

$$
 \Pr\big\{Y^{-1}Y'\in\{g^{-1}xg:g\in E\}\big\}\ge e^{-o(p)} .
$$

**Proof.**
All entries are nonnegative by part 1 of [three_sets](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::lem::three_sets). For any off-diagonal entry at least $1/2$, its difference $x$ belongs to $\mathcal X$. By [kernel_bounds](#8_moments/1_tests::lem::kernel_bounds) and [fibers](#8_moments/1_tests::as::fibers), $\log M_1=o(H/n)=o(p)$ and $\log c_B(x)=o(p)$. Taking $T=G$ in part 2 of [three_sets](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::lem::three_sets) bounds $N_x$ by $M_1 c_B(x)\le e^{o(p)}$.

For every such difference, part 3 of [three_sets](../4_caps/2_conjugacy.md#4_caps/2_conjugacy::lem::three_sets) gives a translate in $AB^{-1}D\subseteq C_3$ and probability at least

$$
 \frac{e^{-4w}}{2M_1 M_2 c_B(x)}=e^{-o(p)}
$$

since $w=o(p)$. This estimate allows all the conjugate values in the event, irrespective of their own kernel entries. $\blacksquare$

---

<a id="8_moments/1_tests::lem::posterior"></a>`lem::posterior` << [as::screen](#8_moments/1_tests::as::screen), [def::density](#8_moments/1_tests::def::density), [def::retained](#8_moments/1_tests::def::retained), [as::fibers](#8_moments/1_tests::as::fibers)

**Lemma (Conditional moment).**
Assume the volume, error and fiber bounds. Let $v$ be a unit matrix vector of bounded density and $\max(t(v),e^{-3w})\le u\le1$. Let $q$ be a random probability distribution on $A$. Given $q$, sample $U,U'$ independently with law $q$. If

$$
    \Pr(U=U')=\mathbb E\sum_{a\in A}q(a)^2\le e^{-3H/4},
$$

then

$$
 \big\|\langle\pi(U)v,\pi(U')v\rangle\big\|_{L^p}\le (1+o(1))u .
$$

**Proof.**
Write $\Phi(z)=z^{\otimes p/2}\otimes\bar z^{\otimes p/2}$ in the tensor product of the matrix Hilbert space and its conjugate, with $p/2$ copies of each. The matrix

$$
 R(a,a')=|\langle\pi(a)v,\pi(a')v\rangle|^p
        =\langle\Phi(\pi(a)v),\Phi(\pi(a')v)\rangle
$$

is a Gram matrix. By [kernel_bounds](#8_moments/1_tests::lem::kernel_bounds), $N-\mathbf1\mathbf1^\top$ is also a Gram matrix. Their entrywise product is positive semidefinite by tensoring the two families of vectors. Test this product against $q$ and average to get

$$
  \mathbb E R(U,U')\le\mathbb E\big[N(U,U')R(U,U')\big].
$$

On the right the diagonal contributes at most $e^{-3H/4+o(H)}$. Off-diagonal entries with $N<1/2$ contribute at most $\frac12\mathbb E R(U,U')$. For the other pairs $a^{-1}a'\in\mathcal X$. The error bound of [screen](#8_moments/1_tests::as::screen) on $v$ and exact inversion give

$$
 \big|\langle\pi(a)v,\pi(a')v\rangle-F_v(a^{-1}a')\big|
 \le\|\mathcal L(a^{-1},a')v\|_2=O(\epsilon).
$$

Taking the power after this comparison and using the off-diagonal bound in [test_probabilities](#8_moments/1_tests::lem::test_probabilities) gives

$$
 \tfrac12\mathbb E R(U,U')\le
       e^{o(p)}(u+O(\epsilon))^p+e^{-3H/4+o(H)} .
$$

On taking $p$-th roots, the diagonal term contributes at most $e^{-(750+o(1))w}=o(e^{-3w})$. The other term contributes $(1+o(1))u$ because $2^{1/p}=1+o(1)$ and $\epsilon=o(u)$. This argument is uniform in $q$ and imposes no upper bound on $p\epsilon$. $\blacksquare$

---

<a id="8_moments/1_tests::lem::translated"></a>`lem::translated` << [as::screen](#8_moments/1_tests::as::screen), [def::density](#8_moments/1_tests::def::density), [def::retained](#8_moments/1_tests::def::retained), [as::fibers](#8_moments/1_tests::as::fibers)

**Lemma (A translated distribution).**
Assume the volume, error and fiber bounds. Let $v$ be a unit matrix vector of bounded density with $\max(t(v),e^{-3w})\le u\le1$. Let $Y,Y'$ be independent with the same law supported on $S\subseteq\Omega$. Fix $k\in\Omega$ such that $SkA^{-1}\subseteq\Omega$. Suppose

$$
        |SkA^{-1}|\max_y\Pr(Y=y)\le e^{H/4}.
$$

Then

$$
 \big\|\mathbb E\pi(Y)\pi(k)v\big\|_2^2
 \le\big\|\langle \pi(Y)\pi(k)v,\pi(Y')\pi(k)v\rangle\big\|_{L^p}
 \le(1+o(1))u .
$$

In particular the hypotheses on $Y,k$ hold if $S\subseteq C_3$, $\max_y\Pr(Y=y)\le e^{-7H/8}$ and $k\in V_2$.

**Proof.**
Take $U$ uniform on $A$ independently of $Y$ and observe $Z=YkU^{-1}$. The conditional law $q_Z$ of $U$ given $Z$ satisfies

$$
 \begin{aligned}
 \mathbb E\sum_a q_Z(a)^2
 &\le\mathbb E\max_a q_Z(a)
    =\sum_z\max_a\Pr(U=a,Z=z) \\
 &\le |SkA^{-1}|\, e^{-H}\max_y\Pr(Y=y)\le e^{-3H/4},
 \end{aligned}
$$

since fixing $U,Z$ determines $Y$. Only values of $Z$ of positive probability matter.

Write $z_Y=\pi(Y)\pi(k)v$. Given $Z$, take two independent samples $(Y_1,U_1),(Y_2,U_2)$ from the conditional law of $(Y,U)$. With the tensor map $\Phi$ in [posterior](#8_moments/1_tests::lem::posterior), conditional Jensen gives

$$
 \begin{aligned}
 \mathbb E|\langle z_Y,z_{Y'}\rangle|^p
  &=\|\mathbb E\Phi(z_Y)\|^2
    \le \mathbb E\|\mathbb E(\Phi(z_Y)\mid Z)\|^2\\
  &=\mathbb E|\langle z_{Y_1},z_{Y_2}\rangle|^p.
 \end{aligned}
$$

For each sample $Y_i k=ZU_i$ lies in $SkA^{-1}$ since $1\in A$. Comparing the two matrix products to $\pi(Y_i k)v$ costs $O(\epsilon)$ in Hilbert–Schmidt norm by [screen](#8_moments/1_tests::as::screen). All vectors have norm one. Thus the inner product on the right changes by $O(\epsilon)$ on replacing the two vectors by $\pi(Z)\pi(U_i)v$. Their common left factor cancels.

Conditional on $Z$, the pair $(U_1,U_2)$ has law $q_Z\otimes q_Z$. This remains its conditional law given just $q_Z$, by conditioning again. Take the $L^p$ norm, use the triangle inequality and apply [posterior](#8_moments/1_tests::lem::posterior) to $U_1,U_2$. This gives the upper estimate since $\epsilon=o(u)$. The lower estimate follows by averaging the independent inner product and bounding the absolute expectation by the $L^p$ norm.

Finally, in the indicated special case $SkA^{-1}\subseteq C_6$, whose size is at most $e^{H+o(H)}$. The product of the size and maximum atom is then at most $e^{H/8+o(H)}\le e^{H/4}$. $\blacksquare$
