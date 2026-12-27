---
namespace: 17_shifts/2_fourier
imports: []
---

# Short sums and rational shifts

A small interval in the circle gives rational coordinates on a finite block of translates. The low rank of that block lets us shift its rows by invertible linear maps. We keep track of which identities can be read over the rationals and which hold only modulo one.

---

<a id="17_shifts/2_fourier::def::small_characters"></a>`def::small_characters`

**Definition (Small characters).**
Write $\mathbb T=\mathbb R/\mathbb Z$ additively and $\|a\|_{\mathbb T}$ for the distance to zero in this group. For an abelian group $M$ use $\widehat M=\operatorname{Hom}(M,\mathbb T)$. For a set $\mathcal B\subset M$ and $0<\rho<1/2$ put

$$
   \Psi(\mathcal B,\rho)=\{\psi\in\widehat M:
                   \|\psi(b)\|_{\mathbb T}\le\rho\quad(b\in\mathcal B)\}.
$$

A signed sum from $\mathcal B$ allows repetitions and both signs. Its length counts the summands with multiplicity.

---

<a id="17_shifts/2_fourier::lem::short_sums"></a>`lem::short_sums` << [def::small_characters](#17_shifts/2_fourier::def::small_characters)

**Lemma (A Fourier criterion for short sums).**
Let $X$ be sufficiently large, let $M$ be finite abelian with $\log |M|\le X$, and take $0<\rho<1/2$. If $\|\psi(y)\|_{\mathbb T}<1/8$ for all $\psi\in\Psi(\mathcal B,\rho)$, then $y$ is a signed sum from $\mathcal B$ of length at most $X^5\rho^{-2}$.

**Proof.**

1. **A small signed generating set.**
   Choose a maximal subset $B\subset\mathcal B$ with all subset sums distinct. Its size $m$ satisfies $2^m\le |M|$, so $m\le2X$. Each member of $\mathcal B$ is a sum of members of $B$ with coefficients in $\{0,1,-1\}$, by comparing two equal subset sums on adjoining that member. If $m=0$ then all characters are tested and $y=0$. Indeed a nonzero element has a character value at distance at least $1/3$ from zero, by decomposition into cyclic groups and taking a suitable character multiple.

2. **A lazy random walk.**
   For $m>0$ take a random step equal to zero with probability $1/2$ and otherwise equal to a uniform member of $B$ with independent uniform sign. The expectation of the exponential of $2\pi i\psi$ on this step is

   $$
      \lambda_\psi=\frac12+\frac1{2m}\sum_{b\in B}\cos(2\pi\psi(b))\in[0,1].
   $$

   For each character outside the test set some $b\in B$ satisfies $\|\psi(b)\|_{\mathbb T}>\rho/m$. Consequently $\lambda_\psi\le 1-c\rho^2/m^3$ for an absolute $c>0$. After $k=\lfloor X^5\rho^{-2}\rfloor$ independent steps the sum of $\lambda_\psi^k$ over those characters is at most $\exp(X-c'X^2)<1/2$, with an absolute $c'>0$.

3. **Fourier inversion.**
   Character orthogonality gives $|M|$ times the probability of ending at $y$ as $\sum_\psi\lambda_\psi^k\cos(2\pi\psi(y))$. This identity also follows by multiplying the finite geometric sums on the cyclic factors of $M$. The terms of the test set are nonnegative and include one from the trivial character. Hence the probability is positive. $\blacksquare$

---

<a id="17_shifts/2_fourier::as::shift_input"></a>`as::shift_input` << [def::small_characters](#17_shifts/2_fourier::def::small_characters)

**Assumption (A finite block of translates).**
Let $X$ tend to infinity. Let $\mathcal F$ be the free group on a finite alphabet, with length $|u|$ allowing inverse letters. Suppose it acts from the right by automorphisms on a finite abelian group $M$ with $\log|M|\le X$. Write $xu$ for the action, so $(xu)z=x(uz)$. A set $\mathcal X\subset M$ has translates generating $M$. Fix an integer $N\ge\lfloor X^{20}\rfloor$, put $L=\lfloor N/X^3\rfloor$, and let $\mathcal P\subset\widehat M$ satisfy

$$
       \|\chi(xu)\|_{\mathbb T}\le\sigma
       \qquad (x\in\mathcal X,\ |u|\le N,\ \chi\in\mathcal P),
       \qquad 0<\sigma\le X^{-8}.
$$

Denote the lift to $[-\sigma,\sigma]$ by $\alpha(x,u,\chi)$. It is rational with denominator dividing $|M|$. For $P=\sum_u c_u[u]\in\mathbb Z[\mathcal F]$ write $xP=\sum_u c_u(xu)$. The support length of $P$ is the largest $|u|$ with $c_u\ne0$, taken to be zero for $P=0$. For a representation $T$ use $P(T)=\sum_u c_u T_u$.

---

<a id="17_shifts/2_fourier::lem::shift_space"></a>`lem::shift_space` << [as::shift_input](#17_shifts/2_fourier::as::shift_input)

**Lemma (Rational representation on a stabilized block).**
Under the finite translate assumption there are an integer $r\ge\lceil2X\rceil$ with $r+4L\le N/2$, a rational row space $V$ of dimension at most $2X$, rows $v_x$ for $x\in\mathcal X$, and a rational representation $u\mapsto T_u$ on $V$ with the following properties.

1. The coordinates are indexed by $(z,\chi)$ with $|z|\le r+4L$ and $\chi\in\mathcal P$. For $|u|,|z|\le r+4L$ one has

   $$
          (v_x T_u)_{z,\chi}=\alpha(x,uz,\chi),\qquad
          (v T_z)_{1,\chi}=v_{z,\chi}\quad(v\in V).
   $$

   The rows with $|u|\le r$ span $V$ and the coordinates with $|z|\le r$ separate its rows. If some $\chi\in\mathcal P$ is nontrivial then $V\ne0$.

2. For any $v\in\mathcal F$ of length at most $L$, equality to the identity on $M$ implies $T_v=I$. For $P$ of support length at most $2L$, $|a|\le r+L$ and $|z|\le r+4L$,

   $$
       \chi(xaP[z])\equiv
              (v_xT_aP(T)T_z)_{1,\chi}\pmod 1 .
   $$

   The coefficients of $P$ are unrestricted. If $P(T)=0$, then $\chi(yP)=0$ for every $y\in M$ and $\chi\in\mathcal P$.

3. In a single row basis one has $\|T_w\|\le\exp(O(X^2))$ for every $|w|\le L$, in Euclidean operator norm.

**Proof.**

1. **Ranks and shifts.**
   For each integer $j\le N/2$ form the matrix

   $$
        \big(\alpha(x,uz,\chi)\big)_{(x,u),(z,\chi)},
                       \qquad |u|,|z|\le j .
   $$

   Its rational rank is at most $2X$. Indeed choose a maximal subset of the $xu$ having distinct subset sums. As in [short_sums](#17_shifts/2_fourier::lem::short_sums), every $xu$ is an integral combination of at most $2X$ selected elements with coefficients of absolute value at most one. After applying $z$ and then $\chi$, the discrepancy in the lifted equality is an integer bounded in absolute value by $(2X+1)\sigma<1$. Thus these are row relations over $\mathbb Q$.

   The ranks are nondecreasing. Starting at $\lceil2X\rceil$, more than $2X$ disjoint successive steps of size $4L$ fit before $N/2$. Choose one starting at $r$ where the rank stays constant. Take $V$ to be the row space at $r+4L$, writing $v_{x,u}$ for a row and $v_x=v_{x,1}$. Equality of the two ranks gives both the spanning and separation assertions.

   For a letter or its inverse $s$, the rule $v_{x,u}T_s=v_{x,us}$ for $|u|<r+4L$ respects all linear relations. At the separating coordinates $(z,\chi)$ the values on the right are those of $v_{x,u}$ at $(sz,\chi)$. The rule thus gives an operator, with inverse $T_{s^{-1}}$ as checked on the spanning rows. This defines a representation, and iteration from $v_x$ gives the first coordinate formula. For every row $v$ the identity $(vT_s)_{z,\chi}=v_{sz,\chi}$ holds whenever $|z|<r+4L$, by checking the spanning rows. Iterating this identity gives the second formula.

   The subgroups generated by $xu$ up to any given radius stabilize by $\lceil2X\rceil$. Each strict increase at least doubles the order and the first equality gives an invariant subgroup. Hence these translates already generate $M$, proving the claim about nontrivial characters.

2. **Reading an integral relation.**
   If $v$ acts trivially on $M$, the rows $v_{x,u}$ with $|u|\le r$ are unchanged under $T_v$ by the coordinate formula. For the congruence, each $au$ with $c_u\ne0$ has length at most $r+3L$. Read the row at $(z,\chi)$ and sum the congruences with coefficients $c_u$. Finally, take $|a|\le\lceil2X\rceil$ and $z=1$, using the generation just proved.

3. **Size in a common basis.**
   Use a basis among the rows with $|u|\le r$ and choose the same number of separating columns giving an invertible minor. Multiplying the minor by $|M|$ gives integer entries of size at most $|M|$, and the same holds upon replacing any row by its translate under $T_w$. The original scaled determinant has absolute value at least one. By Cramer's rule the coordinates in this basis are bounded by $(2X|M|)^{2X}$. This implies the asserted operator norm bound. $\blacksquare$
