---
namespace: 4_caps/2_conjugacy
imports: []
---

# Three finite sets and conjugate differences

A positive semidefinite kernel selects differences before we choose a set of conjugating elements. Its positivity holds unconditionally. For each selected difference the counting estimates use only its own centralizer.

---

<a id="4_caps/2_conjugacy::def::kernel"></a>`def::kernel`

**Definition (Kernel for three sets).**
For nonempty finite subsets $A,B,D$ of a group $G$ write

$$
\mathcal F=A B^{-1} A^{-1},\qquad J=B^{-1}D,\qquad
M_1=\frac{|\mathcal F|}{|B|},\qquad M_2=\frac{|J|}{|D|}.
$$

For independent uniform samples $U,U'$ on $A$, let $\nu$ be the law of $U^{-1}U'$. Set

$$
 \nu(y)=\frac{|A\cap Ay^{-1}|}{|A|^2},\qquad
 N_x=M_1\sum_{g\in B}\nu(g^{-1}xg),\qquad
 N(a,a')=N_{a^{-1}a'}\quad(a,a'\in A).
$$

The formula for $\nu$ counts solutions of $U'=Uy$. We call the members of

$$
 \mathcal X=\{x\in A^{-1}A\setminus\{1\}:N_x\ge1/2\}
$$

the retained differences. Put $c_B(x)=|C_G(x)\cap BB^{-1}|$, where $C_G(x)$ denotes the centralizer of $x$.

---

<a id="4_caps/2_conjugacy::lem::three_sets"></a>`lem::three_sets` << [def::kernel](#4_caps/2_conjugacy::def::kernel)

**Lemma (Positivity and a common shift).**
Use the three sets and the kernel just defined.

1. The matrix $N$ is entrywise nonnegative and real symmetric. For the all-ones column $\mathbf 1$ indexed by $A$ we have

   $$
   N-\mathbf1\mathbf1^\top\succeq 0,\qquad N(a,a)=\frac{|\mathcal F|}{|A|}.
   $$

2. For every $x\in G$ and every subset $T\subseteq G$ containing the values $g^{-1}xg$ for $g\in B$,

   $$
       N_x\le M_1 c_B(x)\nu(T).
   $$

3. For every $x\in\mathcal X$ and nonempty $E\subseteq D$, there is a $k\in J$ such that independent uniform $Y,Y'$ on $Ak$ satisfy

   $$
   \Pr\big\{Y^{-1}Y'\in\{g^{-1}xg:g\in E\}\big\}
      \ge \frac{|E|}{2|D|M_1 M_2 c_B(x)} .
   $$

**Proof.**

1. **The constant component.**
   In real $\ell^2(G)$ let $v_s=|A|^{-1/2}\mathbf1_{As^{-1}}$. Multiplying an intersection on the right by $s$ gives

   $$
   \langle v_s,v_t\rangle=\frac{|A\cap At^{-1}s|}{|A|}=|A|\nu(s^{-1}t).
   $$

   For fixed $g\in B$ all $v_{ag}$ with $a\in A$ are supported in $\mathcal F$. Their coefficients on $|\mathcal F|^{-1/2}\mathbf1_{\mathcal F}$ are all $\sqrt{|A|/|\mathcal F|}$. Subtracting the components along this vector gives a positive semidefinite Gram matrix with entries

   $$
   |A|\nu(g^{-1}a^{-1}a'g)-|A|/|\mathcal F| .
   $$

   Sum over $g$ and multiply by $M_1/|A|$ to get $N-\mathbf1\mathbf1^\top$. The original Gram matrices are real symmetric with nonnegative entries and diagonal one. Their scaled sum $N$ has diagonal $M_1|B|/|A|$.

2. **Counting fibers.**
   If $g^{-1}xg=(g')^{-1}xg'$ for $g,g'\in B$, then $gg'^{-1}\in C_G(x)\cap BB^{-1}$. Fixing $g'$ in a fiber gives an injection of that fiber into this intersection. Group the sum defining $N_x$ by conjugate value. Each value lies in $T$ and is counted at most $c_B(x)$ times, proving the bound.

3. **Choosing the shift.**
   For $x\in\mathcal X$ group the pairs $(g,h)\in B\times E$ by $k=g^{-1}h$. Then

   $$
   \sum_{k\in J}\sum_{\substack{g\in B\\gk\in E}}\nu(g^{-1}xg)
   =|E|\sum_{g\in B}\nu(g^{-1}xg)
   =\frac{|E|N_x}{M_1}\ge\frac{|E|}{2M_1}.
   $$

   For some $k$ the inner sum is at least $|E|/(2M_1M_2|D|)$. Keeping one term for each distinct value $y=g^{-1}xg$ loses a factor at most $c_B(x)$ by the fiber count. All these values satisfy $k^{-1}yk=(gk)^{-1}x(gk)$ with $gk\in E$. Now take $Y=Uk,\ Y'=U'k$. Their difference has the law of $k^{-1}(U^{-1}U')k$, so the sum over distinct values gives the claimed probability bound. $\blacksquare$
