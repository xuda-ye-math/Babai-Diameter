---
namespace: 5_caps/2_conjugacy
imports: []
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
