---
namespace: 5_caps/2_conjugacy
imports:
  - ../1_foundations/1_notation.md
---

# Three finite sets and conjugate differences

The kernel below selects differences before any subset of conjugating elements is specified. After the subset is chosen we can shift both samples by the same element. All counts in the first lemma are exact.

---

<a id="5_caps/2_conjugacy::def::kernel"></a>`def::kernel`

**Definition (Kernel for three sets).**
For nonempty finite subsets $A,B,D$ of a group $G$ write

$$
F=A B^{-1} A^{-1},\qquad J=B^{-1}D,\qquad
M=|F|/|B|,\qquad M'=|J|/|D|.
$$

Set

$$
p(y)=|A\cap Ay^{-1}|/|A|,\qquad
N(a,a')=\frac{M}{|A|}\sum_{g\in B}p(g^{-1}a^{-1}a'g)
\qquad (a,a'\in A).
$$

Let $\mathcal X$ consist of all $a^{-1}a'$ with $a\ne a'$ and $N(a,a')\ge 1/2$.

---

<a id="5_caps/2_conjugacy::lem::three_sets"></a>`lem::three_sets` << [def::kernel](#5_caps/2_conjugacy::def::kernel)

**Lemma (The kernel and an arbitrary subset).**
Suppose $|C_G(x)\cap BB^{-1}|\le e^\Gamma$ for all $1\ne x\in A^{-1}A$, where $C_G(x)$ is the centralizer of $x$.

1. The kernel $N$ is entrywise nonnegative and real symmetric, with

   $$
   N-\mathbf1\mathbf1^\top\succeq 0,\qquad
   N(a,a)=|F|/|A|,\qquad N(a,a')\le M e^\Gamma\quad (a\ne a').
   $$

2. For every $x\in\mathcal X$ and nonempty $E\subseteq D$, there is a $k\in J$ such that independent uniform $Y,Y'$ on $Ak$ satisfy

   $$
   \Pr\big\{Y^{-1}Y'\in\{g^{-1}xg:g\in E\}\big\}\ge\frac{|E|}{2|D|MM'e^\Gamma}.
   $$

**Proof.**

1. **The constant component.**
   For independent uniform $U,U'$ on $A$, counting $U'=Uy$ gives $p(y)=|A|\Pr(U^{-1}U'=y)$. Thus $p(1)=1$, $p(y)=p(y^{-1})$ and $\sum_y p(y)=|A|$. In real $\ell^2(G)$ let $v_s=|A|^{-1/2}\mathbf1_{As^{-1}}$. Multiplying the intersection by $s$ on the right gives

   $$
   \langle v_s,v_t\rangle=|A\cap At^{-1}s|/|A|=p(s^{-1}t).
   $$

   For each fixed $g\in B$ the vectors $v_{ag}$ are supported in $F$. Their projections on the unit vector $|F|^{-1/2}\mathbf1_F$ have coefficient $\sqrt{|A|/|F|}$. Subtracting these projections leaves a positive semidefinite Gram matrix. Sum over $g$ and multiply by $M/|A|$. The removed Gram matrix becomes $\mathbf1\mathbf1^\top$, and the diagonal before removal is $M|B|/|A|$.

   If $g^{-1}xg=(g')^{-1}xg'$ for $g,g'\in B$, then $gg'^{-1}\in C_G(x)\cap BB^{-1}$. Fixing one $g'$ in each fiber shows that for $x\ne1$ in $A^{-1}A$ every conjugate occurs at most $e^\Gamma$ times. Thus $\sum_{g\in B}p(g^{-1}xg)\le e^\Gamma |A|$. This proves the off-diagonal bound.

2. **Choosing the shift.**
   For $x\in\mathcal X$ the last sum is at least $|A|/(2M)$. Group the pairs $(g,h)\in B\times E$ by $k=g^{-1}h$. Then

   $$
   \sum_{k\in J}\sum_{\substack{g\in B\\gk\in E}}p(g^{-1}xg)
   =|E|\sum_{g\in B}p(g^{-1}xg)\ge |E||A|/(2M).
   $$

   Choose $k$ with inner sum at least $|E||A|/(2M M'|D|)$. Keeping one term for each distinct value $y=g^{-1}xg$ costs a factor of at most $e^\Gamma$. All the retained values satisfy $k^{-1}yk=(gk)^{-1}x(gk)$ with $gk\in E$. Now use the formula for $p(y)$ with $Y=Uk,\ Y'=U'k$. $\blacksquare$

---

<a id="5_caps/2_conjugacy::as::volume"></a>`as::volume` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Assumption (Volume and centralizers).**
Use the ambient scale $X$ with $X\to\infty$ and increasing balls $V_s$ in $G$ with $\log|G|\le X$. Put $h=\log|V_1|$. Let $W\to\infty$ with $W\le 1+4\log X$ and assume

$$
W\log X=o(h),\qquad
\log|V_{(\log X)^6}|=h+o(h),\qquad
\max_{1\ne x\in V_{(\log X)^6}}\log |C_G(x)\cap V_{(\log X)^6}|=o(h/W).
$$

All asymptotic estimates below concern sequences of such data. Constants declared fixed are independent of $X$.

---

<a id="5_caps/2_conjugacy::def::test_sets"></a>`def::test_sets` << [as::volume](#5_caps/2_conjugacy::as::volume), [def::kernel](#5_caps/2_conjugacy::def::kernel)

**Definition (Two choices of radius).**
Take $n=\lceil (\log X)^2\rceil$. Choose $b$ among $1+2i$ for $0\le i<n$ minimizing $\log(|V_{b+2}|/|V_b|)$. Choose $r$ among $(1+i)b$ for $0\le i<n$ minimizing $\log(|V_{r+b}|/|V_r|)$. Use the sets

$$
A=V_1,\qquad B=V_b,\qquad D=V_r,\qquad C_s=V_{sr}.
$$

We use $N,\mathcal X$ from the kernel of these sets. In particular $\mathcal X\subseteq V_2\setminus\{1\}$ and $D=C_1$. For any fixed $s>0$, $C_s\subseteq V_{(\log X)^6}$ for all sufficiently large $X$, since $1\le r\le (2n-1)n$.

---

<a id="5_caps/2_conjugacy::lem::test_bounds"></a>`lem::test_bounds` << [as::volume](#5_caps/2_conjugacy::as::volume), [def::kernel](#5_caps/2_conjugacy::def::kernel), [def::test_sets](#5_caps/2_conjugacy::def::test_sets)

**Lemma (Uniform estimates for the test set).**
The kernel $N$ is nonnegative, symmetric and satisfies

$$
N\succeq\mathbf1\mathbf1^\top,\qquad
\max_a N(a,a)\le e^{o(h)},\qquad
\max_{a\ne a'}N(a,a')\le e^{o(h/W)} .
$$

For each $x\in\mathcal X$ and $E\subseteq D$ with $|E|\ge X^{-20}|D|$, there is a translate $Ak\subseteq C_3$ on which independent uniform samples $Y,Y'$ satisfy

$$
\Pr\big\{Y^{-1}Y'\in\{g^{-1}xg:g\in E\}\big\}\ge \exp(-o(h/W)).
$$

The estimates are uniform in $x,E$.

**Proof.**
The sums of the $n$ consecutive logarithmic increments at either selection are at most $\log|V_{(\log X)^6}|-h=o(h)$. Indeed the largest endpoints are $2n+1$ and $(n+1)b$. Since $F\subseteq V_{b+2}$ and $J\subseteq V_{r+b}$, this gives $\log M,\log M'\le o(h)/n=o(h/W)$. Also $\log(|F|/|A|)=o(h)$ and $BB^{-1}\subseteq V_{2b}$. The [three_sets](#5_caps/2_conjugacy::lem::three_sets) estimates apply with $\Gamma=o(h/W)$. We have $AJ\subseteq V_{1+b+r}\subseteq C_3$ and $20\log X=o(h/W)$, which give the last assertion. $\blacksquare$
