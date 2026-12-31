---
namespace: 9_shifts/2_fourier
imports: []
---

# Short sums and rational shifts

A small interval in the circle gives rational coordinates on a finite block of translates. The low rank of that block lets us shift its rows by invertible linear maps. Throughout, $X$ is a local parameter bounding the logarithm of the order of the whole abelian group. We use this bound both to sum the Fourier errors and to estimate determinants.

---

<a id="9_shifts/2_fourier::def::small_characters"></a>`def::small_characters`

**Definition (Small characters).**
Write $\mathbb T=\mathbb R/\mathbb Z$ additively and $\|a\|_{\mathbb T}$ for the distance to zero in this group. For an abelian group $M$ use $\widehat M=\operatorname{Hom}(M,\mathbb T)$. For a set $\mathcal B\subseteq M$ and $0<\rho<1/2$ put

$$
   \Psi(\mathcal B,\rho)=\{\psi\in\widehat M:
                   \|\psi(b)\|_{\mathbb T}\le\rho\quad(b\in\mathcal B)\}.
$$

A signed sum from $\mathcal B$ allows repetitions and both signs. Its length counts the summands with multiplicity.

---

<a id="9_shifts/2_fourier::lem::short_sums"></a>`lem::short_sums` << [def::small_characters](#9_shifts/2_fourier::def::small_characters)

**Lemma (A Fourier criterion for short sums).**
Let $X$ be sufficiently large, let $M$ be finite abelian with $\log |M|\le X$, and take $\mathcal B\subseteq M$, $y\in M$ and $0<\rho<1/2$. If $\|\psi(y)\|_{\mathbb T}<1/8$ for all $\psi\in\Psi(\mathcal B,\rho)$, then $y$ is a signed sum from $\mathcal B$ of length at most $\lfloor X^5\rho^{-2}\rfloor$.

**Proof.**

1. **A small signed generating set.**
   Choose a maximal subset $B\subseteq\mathcal B$ with all subset sums distinct. Its size $m$ satisfies $2^m\le |M|$, so $m\le2X$. Each member of $\mathcal B$ is a sum of members of $B$ with coefficients in $\{0,1,-1\}$, by comparing two equal subset sums on adjoining that member. If $m=0$ then all characters are tested and $y=0$. Indeed a nonzero element has a character value at distance at least $1/3$ from zero, by decomposition into cyclic groups and taking a suitable character multiple.

2. **A lazy random walk.**
   For $m>0$ take a random step equal to zero with probability $1/2$ and otherwise equal to a uniform member of $B$ with independent uniform sign. The expectation of the exponential of $2\pi i\psi$ on this step is

   $$
      \lambda_\psi=\frac12+\frac1{2m}\sum_{b\in B}\cos(2\pi\psi(b))\in[0,1].
   $$

   For each character outside the test set some $b\in B$ satisfies $\|\psi(b)\|_{\mathbb T}>\rho/m$, by the signed expressions in step 1. Using $1-\cos(2\pi t)\ge8\|t\|_{\mathbb T}^2$ gives $\lambda_\psi\le 1-4\rho^2/m^3$. Take $k=\lfloor X^5\rho^{-2}\rfloor$ independent steps. Since $\widehat M$ has order $|M|$ by decomposition into cyclic groups,

   $$
         \sum_{\psi\notin\Psi(\mathcal B,\rho)}\lambda_\psi^k
          \le |M|\exp(-4k\rho^2/m^3)
          \le\exp(X-X^2/4)<1/2 .
   $$

3. **Fourier inversion.**
   For a sum $Y$ of these steps, character orthogonality gives

   $$
          |M|\Pr(Y=y)
           =\sum_{\psi\in\widehat M}\lambda_\psi^k\cos(2\pi\psi(y)).
   $$

   Indeed the sum of the exponentials at $Y-y$ is $|M|$ if $Y=y$ and zero otherwise by finite geometric sums on the cyclic factors. Take expectations and real parts. The terms of the test set are nonnegative and include one from the trivial character. Hence the probability is positive and a realization supplies the desired sum. $\blacksquare$

---

<a id="9_shifts/2_fourier::as::shift_input"></a>`as::shift_input` << [def::small_characters](#9_shifts/2_fourier::def::small_characters)

**Assumption (A finite block of translates).**
Let $X$ tend to infinity. Let $\mathcal F$ be the free group on a finite alphabet, with length $|u|$ allowing inverse letters. Suppose it acts from the right by automorphisms on a finite abelian group $M$ with $\log|M|\le X$. Read the letters from left to right, writing $xu$ for the action, so $(xu)z=x(uz)$. The translates of a set $\mathcal X\subseteq M$ generate $M$.

Fix an integer $N\ge\lfloor X^{20}\rfloor$, put $L=\lfloor N/X^3\rfloor$, and let $\mathcal P\subseteq\widehat M$ satisfy

$$
       \|\chi(xu)\|_{\mathbb T}\le\sigma
       \qquad (x\in\mathcal X,\ |u|\le N,\ \chi\in\mathcal P),
       \qquad 0<\sigma\le X^{-8}.
$$

Denote the lift to $[-\sigma,\sigma]$ by $\alpha(x,u,\chi)$. It is rational with denominator dividing $|M|$. For $P=\sum_u c_u[u]\in\mathbb Z[\mathcal F]$ write $xP=\sum_u c_u(xu)$ and $\|P\|_1=\sum_u|c_u|$. The support length of $P$ is the largest $|u|$ with $c_u\ne0$, taken to be zero for $P=0$. For a representation $T$ use $P(T)=\sum_u c_u T_u$ with $T_{uz}=T_u T_z$.

---

<a id="9_shifts/2_fourier::lem::shift_space"></a>`lem::shift_space` << [as::shift_input](#9_shifts/2_fourier::as::shift_input)

**Lemma (Rational representation on a stabilized block).**
Under the finite translate assumption there are an integer $r\ge\lceil2X\rceil$ with $r+4L\le N/2$, a rational row space $V$ of dimension at most $2X$, rows $v_x$ for $x\in\mathcal X$, and a rational representation $u\mapsto T_u$ on $V$ with the following properties.

1. The coordinates are indexed by $(z,\chi)$ with $|z|\le r+4L$ and $\chi\in\mathcal P$. For $|u|,|z|\le r+4L$ one has

   $$
          (v_x T_u)_{z,\chi}=\alpha(x,uz,\chi),\qquad
          (v T_z)_{1,\chi}=v_{z,\chi}\quad(v\in V).
   $$

   The rows $v_xT_u$ with $|u|\le r$ span $V$ and the coordinates with $|z|\le r$ separate its rows. If some $\chi\in\mathcal P$ is nontrivial then $V\ne0$.

2. For any $v\in\mathcal F$ of length at most $L$, equality to the identity on $M$ implies $T_v=I$. For $P$ of support length at most $2L$, $|a|\le r+L$, $|z|\le r+4L$, $x\in\mathcal X$ and $\chi\in\mathcal P$,

   $$
       \chi(xaP[z])\equiv
              (v_xT_aP(T)T_z)_{1,\chi}\pmod 1 .
   $$

   The congruence holds for arbitrary integer coefficients. Retain the support length bound $2L$ in both implications below. If $P(T)=0$, then $\chi(yP)=0$ for every $y\in M$ and $\chi\in\mathcal P$. In particular $P$ annihilates $M$ if these characters have trivial common kernel. Conversely, if $yP=0$ for all $y\in M$ and $\sigma\|P\|_1<1$, then $P(T)=0$.

3. In a single row basis one has $\|T_w\|\le\exp(O(X^2))$ for every $|w|\le L$, in Euclidean operator norm.

**Proof.**

1. **Ranks and shifts.**
   For each integer $0\le j\le N/2$ form the matrix

   $$
        \big(\alpha(x,uz,\chi)\big)_{(x,u),(z,\chi)},
                       \qquad |u|,|z|\le j .
   $$

   Its rational rank is at most $2X$. Indeed choose a maximal subset of the $xu$ having distinct subset sums. As in [short_sums](#9_shifts/2_fourier::lem::short_sums), every $xu$ is an integral combination of at most $2X$ selected elements with coefficients of absolute value at most one. After applying $z$ and then $\chi$, the discrepancy in the lifted equality is an integer bounded in absolute value by $(2X+1)\sigma<1$. Thus these are row relations over $\mathbb Q$.

   The ranks are nondecreasing. Starting at $\lceil2X\rceil$, more than $2X$ successive steps of size $4L$ fit before $N/2$ since $\lceil2X\rceil+4L\lceil3X\rceil\le N/2$. Choose one starting at $r$ where the rank stays constant. Take $V$ to be the row space at $r+4L$, writing $v_{x,u}$ for a row and $v_x=v_{x,1}$. The submatrix with both lengths at most $r$ has rank $\dim V$. Thus the indicated inner rows span $V$ and restriction to the inner columns is injective on $V$.

   For a letter or its inverse $s$, the rule $v_{x,u}T_s=v_{x,us}$ for $|u|<r+4L$ respects all linear relations. At the separating coordinates $(z,\chi)$ the values on the right are those of $v_{x,u}$ at $(sz,\chi)$. The rule thus gives an operator, with inverse $T_{s^{-1}}$ as checked on the spanning rows. This defines a representation, and iteration from $v_x$ gives the first coordinate formula. For every row $v$ the identity $(vT_s)_{z,\chi}=v_{sz,\chi}$ holds whenever $|z|<r+4L$, by checking the spanning rows. Iterating this identity gives the second formula.

   The subgroups generated by $xu$ up to any given radius stabilize by $\lceil2X\rceil$. Each strict increase at least doubles the order and the first equality gives an invariant subgroup. Hence these translates already generate $M$. If some character in $\mathcal P$ is nontrivial, it has nonzero value on such a translate, giving a nonzero entry at $z=1$.

2. **Reading an integral relation.**
   If $v$ acts trivially on $M$, the rows $v_{x,u}$ with $|u|\le r$ are unchanged under $T_v$ by the coordinate formula. For the congruence, each $au$ with $c_u\ne0$ has length at most $r+3L$. The two coordinate identities give

   $$
        (v_xT_aP(T)T_z)_{1,\chi}
           =\sum_u c_u\alpha(x,auz,\chi)\equiv\chi(xaP[z])\pmod1 .
   $$

   If $P(T)=0$, take $|a|\le\lceil2X\rceil$ and $z=1$ and use generation from step 1. This yields $\chi(yP)=0$ on all of $M$, hence $yP=0$ if the common kernel of the characters is trivial.

   Conversely, if $P$ annihilates $M$, the displayed sum is an integer for all the indicated rows and columns. Its absolute value is at most $\sigma\|P\|_1$. If this is less than one, the sum vanishes, so $P(T)$ annihilates every spanning row by separation of the coordinates.

3. **Size in a common basis.**
   The zero space needs no estimate. Otherwise use a basis among the rows with $|u|\le r$ and the same number of separating columns giving an invertible minor. Multiplying this submatrix by $|M|$ gives integer entries of size at most $|M|$. This remains so upon replacing any row by its translate under $T_w$ for $|w|\le L$, since $|uw|\le r+L$.

   The original scaled determinant has absolute value at least one. The determinant after replacement is bounded by $(2X|M|)^{2X}$ by its permutation expansion. Cramer's rule now bounds every matrix entry of $T_w$ in this basis by the same quantity. Thus $\|T_w\|\le 2X(2X|M|)^{2X}\le\exp(O(X^2))$, uniformly in $w$. $\blacksquare$
