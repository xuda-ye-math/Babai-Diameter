---
namespace: 13_moments/1_tests
imports:
  - ../1_foundations/1_notation.md
  - ../5_caps/2_conjugacy.md
---

# Conditional moments with normalized Hilbert–Schmidt errors

We test a set of differences selected by a positive kernel. The error after applying a matrix to a test vector depends on the density of its state. We track that density throughout.

---

<a id="13_moments/1_tests::as::screen"></a>`as::screen` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Assumption (Volume and centralizers).**
Let $V_s$ be increasing balls in a finite group $G$. Put $h=\log|V_1|$ and $L=W^6$ with $W\to\infty$. Suppose

$$
 W^2=o(h),\qquad \log|V_L|=h+o(h),\qquad
 \max_{1\ne x\in V_L}\log|C_G(x)\cap V_L|\le\Gamma=o(h/W).
$$

Use the conditions on a local unitary model of dimension $d$ on $V_L$, with the multiplication bound taken in normalized Hilbert–Schmidt norm,

$$
    \|\pi(xy)-\pi(x)\pi(y)\|_{\rm av}\le\epsilon\le e^{-100W},
    \qquad \|R\|_{\rm av}=d^{-1/2}\|R\|_2 .
$$

An operator norm error of at most $\epsilon$ also suffices. All estimates are uniform for the indicated choices of vectors and probability measures.

---

<a id="13_moments/1_tests::def::retained"></a>`def::retained` << [as::screen](#13_moments/1_tests::as::screen), [5_caps/2_conjugacy::def::kernel](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::def::kernel), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Definition (Retained tests).**
Take $n=\lceil W^2\rceil$. Minimize $\log(|V_{b+2}|/|V_b|)$ over $b=1+2i$, $0\le i<n$, and next minimize $\log(|V_{r+b}|/|V_r|)$ over $r=(1+i)b$, $0\le i<n$. Put

$$
  A=V_1,\qquad B=V_b,\qquad D=V_r,\qquad C_s=V_{sr}.
$$

Take $N$ and $\mathcal X$ from [kernel](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::def::kernel) for these sets. In particular $\mathcal X$ consists of the nonidentity differences $a^{-1}a'$ in $A^{-1}A$ with $N(a,a')\ge1/2$. Put

$$
 j=2\left\lfloor\frac h{2000W}\right\rfloor.
$$

Then $j\sim h/(1000W)$ is even and $W=o(j)$. Every fixed $C_s$ lies in the domain eventually since $r=O(W^4)$.

For a matrix $v$ with $d$ rows, any finite number of columns and $\|v\|_2=1$ put

$$
 F_v(x)=\langle v,\pi(x)v\rangle,\qquad
 t(v)=\max_{x\in\mathcal X}|F_v(x)|,\qquad
 \beta(v)=d\|vv^*\|=d\|v\|^2 .
$$

An empty maximum is zero. The three quantities depend only on the state $vv^*$. We use a fixed upper bound for $\beta(v)$ whenever applying an estimate with an error. Indeed for any matrix $R$ and any contraction $H$ of size $d$,

$$
  \|RHv\|_2\le\|R\|_2\|Hv\|\le\sqrt{\beta(v)}\|R\|_{\rm av}.
$$

---

<a id="13_moments/1_tests::lem::test_probabilities"></a>`lem::test_probabilities` << [def::retained](#13_moments/1_tests::def::retained), [as::screen](#13_moments/1_tests::as::screen), [5_caps/2_conjugacy::def::kernel](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::def::kernel)

**Lemma (Probability of a conjugate).**
We have

$$
  N\succeq\mathbf1\mathbf1^\top,\qquad
  0\le N(a,a')\le e^{o(h)},\qquad
  N(a,a')\le e^{o(j)}\quad(a\ne a').
$$

For each $x\in\mathcal X$ and $E\subseteq D$ with $|E|\ge e^{-4W}|D|$, some right translate $Ak\subseteq C_3$ has the following property. Independent uniform $Y,Y'$ on it satisfy

$$
      \Pr\{Y^{-1}Y'\in\{g^{-1}xg:g\in E\}\}\ge e^{-o(j)} .
$$

**Proof.**
The two telescoping sums of logarithmic increments are bounded by $\log|V_L|-h=o(h)$, as their last endpoints are $2n+1$ and $(n+1)b$. For the ratios in [kernel](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::def::kernel) this gives $\log M,\log M'\le o(h)/n=o(j)$. Also $BB^{-1}\subseteq V_{2b}\subseteq V_L$ and $\Gamma=o(j)$. Apply [three_sets](../5_caps/2_conjugacy.md#5_caps/2_conjugacy::lem::three_sets). The diagonal $|AB^{-1}A^{-1}|/|A|$ is $e^{o(h)}$, the off-diagonal bound is $M e^\Gamma$, and the translate lies in $AB^{-1}D\subseteq C_3$. The probability is at least $e^{-4W}/(2MM'e^\Gamma)=e^{-o(j)}$. $\blacksquare$

---

<a id="13_moments/1_tests::lem::posterior"></a>`lem::posterior` << [as::screen](#13_moments/1_tests::as::screen), [def::retained](#13_moments/1_tests::def::retained)

**Lemma (Conditional moment).**
Fix a unit matrix vector $v$ with bounded $\beta(v)$ and $\max(t(v),e^{-3W})\le u\le1$. Given an observation, let $U,U'$ be conditionally independent samples of the same conditional law on $A$. If their unconditional collision probability is at most $e^{-3h/4}$, then

$$
 \big\|\langle\pi(U)v,\pi(U')v\rangle\big\|_{L^j}\le (1+o(1))u .
$$

**Proof.**
Write $q$ for the conditional law. The matrix $R(a,a')=|\langle\pi(a)v,\pi(a')v\rangle|^j$ is a Gram matrix, by taking $j/2$ tensor copies of each vector and of its complex conjugate. By [test_probabilities](#13_moments/1_tests::lem::test_probabilities), multiplying $N-\mathbf1\mathbf1^\top$ entrywise by $R$ gives a positive semidefinite matrix. Test against $q$ and average. The diagonal entries cost at most $e^{-3h/4+o(h)}$. Among the others, entries with $N<1/2$ cost at most half the original expectation. The remaining entries use retained tests and one local multiplication applied to $v$. Thus

$$
 \tfrac12\mathbb E R(U,U')\le
       e^{o(j)}(u+\sqrt{\beta(v)}\epsilon)^j+e^{-3h/4+o(h)} .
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

For $w=\pi(Y)\pi(k)v$ the $j$-th power of the middle expression is the squared norm of the mean of $w^{\otimes j/2}\otimes\bar w^{\otimes j/2}$. Jensen bounds it by the mean squared norm of the conditional mean given $Z$. This is the $j$-th moment for a conditionally independent pair. Replace $w$ by $\pi(Z)\pi(U)v$ at norm cost at most $2\sqrt{\beta(v)}\epsilon$ by comparing both to $\pi(Yk)v$. For the pair the inner product changes by at most $4\sqrt{\beta(v)}\epsilon$, and the two copies of $\pi(Z)$ cancel. Apply the $L^j$ triangle inequality and [posterior](#13_moments/1_tests::lem::posterior). The first inequality follows by independence and the $L^1$ bound. $\blacksquare$
