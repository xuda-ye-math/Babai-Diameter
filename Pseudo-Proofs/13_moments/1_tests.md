---
namespace: 13_moments/1_tests
imports:
  - ../1_foundations/1_notation.md
  - ../5_caps/2_conjugacy.md
---

# Conditional moments with exceptional differences

Only a portion of the short differences will be tested. For instance, a model obtained from a single coordinate may send a whole kernel to the identity. We allow the exceptional set to have no closure properties.

---

<a id="13_moments/1_tests::as::screen"></a>`as::screen` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Assumption (A sparse set of exceptions).**
Let $V_s$ be increasing balls in a finite group $G$, $W\to\infty$, $h=\log|V_1|$, $L=W^6$. Suppose

$$
 W^2=o(h),\qquad \log|V_L|=h+o(h),\qquad
 1\in\mathcal N\subseteq V_L,\qquad \log|\mathcal N|\le h/2 .
$$

For $x\in V_L\setminus\mathcal N$ assume
$\log|C_G(x)\cap V_L|\le\Gamma=o(h/W)$.
Use a local model $\pi$ of dimension $d$ on $V_L$ with error $\epsilon\le e^{-100W}$. Constants and little-oh terms below are uniform in the choices of test vectors and probability measures.

---

<a id="13_moments/1_tests::def::retained"></a>`def::retained` << [as::screen](#13_moments/1_tests::as::screen), [5_caps/2_conjugacy::def::kernel](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::def::kernel), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Definition (Retained tests).**
Take $n=\lceil W^2\rceil$. Minimize $\log(|V_{b+2}|/|V_b|)$ over $b=1+2i$, $0\le i<n$, and next minimize $\log(|V_{r+b}|/|V_r|)$ over $r=(1+i)b$, $0\le i<n$. Put

$$
  A=V_1,\qquad B=V_b,\qquad D=V_r,\qquad C_s=V_{sr}.
$$

Use the kernel $N$<sup>[kernel](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::def::kernel)</sup> for $A,B,D$, retaining the tests

$$
 \mathcal X=\{a^{-1}a':a,a'\in A,\ a^{-1}a'\notin\mathcal N,\ N(a,a')\ge1/2\}.
$$

For a matrix $v$ with $d$ rows and $\|v\|_2=1$ write

$$
 F_v(x)=\langle v,\pi(x)v\rangle,\qquad
 t(v)=\max_{x\in\mathcal X}|F_v(x)|,\qquad t=\min_v t(v),\qquad
 j=2\left\lfloor\frac{h}{2000 W}\right\rfloor .
$$

An empty maximum is zero. The expressions depend only on the state $vv^*$, so the minimum is attained, even allowing an arbitrary finite number of columns. Here $j$ is even, $W=o(j)$ and $j\sim h/(1000 W)$. Any fixed $C_s$ lies in the model domain eventually because $r=O(W^4)$.

---

<a id="13_moments/1_tests::lem::test_probabilities"></a>`lem::test_probabilities` << [def::retained](#13_moments/1_tests::def::retained), [as::screen](#13_moments/1_tests::as::screen), [5_caps/2_conjugacy::def::kernel](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::def::kernel)

**Lemma (Probability of a conjugate).**
We have

$$
  N\succeq\mathbf1\mathbf1^\top,\qquad
  0\le N(a,a')\le e^{o(h)},\qquad
  N(a,a')\le e^{o(j)}\quad(a^{-1}a'\notin\mathcal N).
$$

For each $x\in\mathcal X$ and $E\subseteq D$ with $|E|\ge e^{-4W}|D|$, some right translate $Ak\subseteq C_3$ has the following property. Independent uniform $Y,Y'$ on it satisfy

$$
      \Pr\{Y^{-1}Y'\in\{g^{-1}xg:g\in E\}\}\ge e^{-o(j)} .
$$

**Proof.**
The two telescoping sums of logarithmic increments are at most $o(h)$ each. Thus the two ratios $M,M'$ of [kernel](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::def::kernel) have logarithms $o(h)/n=o(j)$. The Gram calculation in [three_sets](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::lem::three_sets) gives domination of the all-ones matrix unconditionally. The diagonal $|AB^{-1}A^{-1}|/|A|$ is $e^{o(h)}$ and bounds every entry.

For a fixed difference outside $\mathcal N$, the fibers of its conjugation map on $B$ have size at most $e^\Gamma$ since $BB^{-1}\subseteq V_L$. The off-diagonal calculation in that lemma uses only these fibers, giving the bound $M e^\Gamma$. Its shift argument for this same difference gives a translate with $k\in B^{-1}D$ and probability at least $e^{-4W}/(2MM'e^\Gamma)$. This is sufficient because $W=o(j)$ and $\Gamma=o(j)$. $\blacksquare$

---

<a id="13_moments/1_tests::lem::posterior"></a>`lem::posterior` << [as::screen](#13_moments/1_tests::as::screen), [def::retained](#13_moments/1_tests::def::retained)

**Lemma (Conditional moment).**
Fix a unit matrix vector $v$ and $\max(t(v),e^{-3W})\le u\le1$. Given an observation, let $U,U'$ be conditionally independent samples of the same conditional law on $A$. If their unconditional collision probability is at most $e^{-3h/4}$, then

$$
 \big\|\langle\pi(U)v,\pi(U')v\rangle\big\|_{L^j}\le (1+o(1))u .
$$

**Proof.**
Extend the conditional law $q$ by zero outside $A$. For each $x$ the conditional probability of $U^{-1}U'=x$ is $\sum_a q_a q_{ax}\le\sum_a q_a^2$. Thus the probability of an exceptional difference is at most $e^{-h/4}$ after averaging over the observation.

The matrix $R(a,a')=|\langle\pi(a)v,\pi(a')v\rangle|^j$ is a Gram matrix, by taking $j/2$ tensor copies of each vector and of its complex conjugate. By [test_probabilities](#13_moments/1_tests::lem::test_probabilities), multiplying $N-\mathbf1\mathbf1^\top$ entrywise by $R$ gives a positive semidefinite matrix. Test against $q$ and average. The exceptional entries cost at most $e^{-h/4+o(h)}$. Among the others, entries with $N<1/2$ cost at most half the original expectation. The remaining entries use retained tests and one local multiplication. Thus

$$
 \tfrac12\mathbb E R(U,U')\le
       e^{o(j)}(u+\epsilon)^j+e^{-h/4+o(h)} .
$$

The $j$-th root of the last term is $o(e^{-3W})$, and $\epsilon=o(u)$. This proves the claim. $\blacksquare$

---

<a id="13_moments/1_tests::lem::translated"></a>`lem::translated` << [as::screen](#13_moments/1_tests::as::screen), [def::retained](#13_moments/1_tests::def::retained)

**Lemma (Short distributions and fixed translations).**
Use $v,u$ as in [posterior](#13_moments/1_tests::lem::posterior). Let $Y,Y'$ be independent with the same distribution in a fixed $C_a$ of maximum point mass at most $e^{-7h/8}$. For any $k$ in a fixed $C_p$,

$$
 \big\|\mathbb E\pi(Y)\pi(k)v\big\|_2^2
 \le\big\|\langle \pi(Y)\pi(k)v,\pi(Y')\pi(k)v\rangle\big\|_{L^j}
 \le(1+o(1))u .
$$

**Proof.**
Take $U$ uniform on $A$, independent of $Y$, and observe $Z=YkU^{-1}$. Each joint atom of $(U,Z)$ has mass at most $e^{-h-7h/8}$. The expected maximum conditional mass of $U$ is the sum over $z$ of the largest joint mass at $z$. It is at most $|C_{a+p+1}|e^{-h-7h/8}\le e^{-3h/4}$, which bounds the conditional pair's unconditional collision probability.

For $w=\pi(Y)\pi(k)v$ the $j$-th power of the middle expression is the squared norm of the mean of $w^{\otimes j/2}\otimes\bar w^{\otimes j/2}$. Jensen bounds it by the mean squared norm of the conditional mean given $Z$. This is the $j$-th moment for a conditionally independent pair. Replace $w$ by $\pi(Z)\pi(U)v$ at norm cost at most $2\epsilon$. For the pair the inner product changes by at most $4\epsilon$, and the two copies of $\pi(Z)$ cancel. Apply the $L^j$ triangle inequality and [posterior](#13_moments/1_tests::lem::posterior). The first inequality follows by independence and the $L^1$ bound. $\blacksquare$
