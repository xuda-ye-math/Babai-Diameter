---
namespace: 18_phases/3_characters
imports:
  - 1_data.md
  - ../17_shifts/2_fourier.md
  - 2_sampling.md
---

# Characters on translated abelian seeds

We work with one axis at a time. A small error in every short relation among the seeds suffices to recover exact characters, one for each point. The characters are equivariant on a subgroup whose elements all have short representatives.

---

<a id="18_phases/3_characters::def::axis_module"></a>`def::axis_module` << [18_phases/1_data::as::phase_data](1_data.md#18_phases/1_data::as::phase_data), [18_phases/1_data::def::axis_words](1_data.md#18_phases/1_data::def::axis_words), [17_shifts/2_fourier::def::small_characters](../17_shifts/2_fourier.md#17_shifts/2_fourier::def::small_characters)

**Definition (One axis and its short kernel).**
Use the phase data. Fix $\ell$, put $A=A_\ell$, and let $\mathcal A$ be the free abelian group of this axis. In $C$, written additively, take

$$
    \mathcal X=\{0\}\cup\{c g:c\in\mathcal C,\
                g\text{ a marked }S\text{ word of length at most }R^5\},
        \qquad
    M=\langle xa:x\in\mathcal X,\ a\in\mathcal A\rangle .
$$

Here $c g$ means conjugation by $\widetilde g^{-1}$ in $H$. Members of $\mathcal X$ have $Y$ length at most $(2R^5+1)R^{C_0}$. The subgroup $M\le C$ is invariant under the genuine action of $\mathcal A$. Define

$$
 \begin{aligned}
     &N=\lfloor X^{20}\rfloor,\qquad \rho=X^{-8},\qquad
       \mathcal B=\{xa:x\in\mathcal X,\ |a|\le N\},\\
     &\Psi=\Psi(\mathcal B,\rho),\qquad
       U=\{z\in M:\psi(za)=0\text{ for all }\psi\in\Psi,\ a\in\mathcal A\}.
 \end{aligned}
$$

Thus $U$ is an invariant subgroup of $M$. We refer to it as the short kernel.

---

<a id="18_phases/3_characters::lem::phase_sum"></a>`lem::phase_sum` << [def::axis_module](#18_phases/3_characters::def::axis_module)

**Lemma (Phase sums of true relations).**
Take

$$
      v=\sum_{i=1}^m \epsilon_i x_i a_i\in M,\qquad
      b(y)=\sum_{i=1}^m \epsilon_i\alpha_{x_i}(a_i y)\in\mathbb T,
$$

where $x_i\in\mathcal X$, $|a_i|\le2N$, $\epsilon_i\in\{1,-1\}$ and $m\le X^{64}$. For $v=0$ one has $\|b(y)\|_{\mathbb T}\le100m X^{-75}$ at every point. For $v\ne0$ one has $\mathbb E_y|\mathbf e(b(y))-1|^2\ge2\gamma-o(1)$, uniformly.

**Proof.**

1. **Lifting the terms.**
   Each individual term lifts as a conjugate of $x_i$ or its inverse by the inverse of an axis word. Its $Y$ length is at most $(2R^5+1+4N)R^{C_0}<X^{21}$. All the intermediate products in the displayed sum therefore have length below $X^{86}$. Replace $\pi(\widetilde a_i)$ by its block permuting unitary and $\pi(x_i)$ by the specified scalar approximation. Using the model on the entire conjugating word at once, the error in operator norm per term is at most $2X^{-1000}+2X^{-80}+X^{-75}$. The conjugated scalar on block $y$ is precisely $\mathbf e(\epsilon_i\alpha_{x_i}(a_i y))$.

2. **Reading the sum.**
   Multiplication thus places $\pi(v)$ within $10m X^{-75}$ of the block scalar with entries $\mathbf e(b(y))$. When $v=0$, use $|\mathbf e(a)-1|\ge4\|a\|_{\mathbb T}$. Otherwise the trace gap and $\|B\|_2\le\sqrt d\,\|B\|$ for a $d$-dimensional matrix give the assertion on averaging the squared differences with weights $d_y/d$. $\blacksquare$

---

<a id="18_phases/3_characters::lem::point_characters"></a>`lem::point_characters` << [def::axis_module](#18_phases/3_characters::def::axis_module)

**Lemma (Exact characters at each point).**
There exist characters $\lambda_y\in\widehat M$ with

$$
       \|\lambda_y(xa)-\alpha_x(a y)\|_{\mathbb T}\le X^{-28}
                 \qquad(x\in\mathcal X,\ |a|\le2N).
$$

**Proof.**

1. **Reducing the list.**
   Fix $y$. From the family of values $xa$ with their prescribed phases $\alpha_x(a y)$ choose a maximal subfamily $b_1,\ldots,b_k$ with all subset sums distinct. Write $\beta_i$ for their prescribed phases. Then $k\le\log_2|M|\le2X$, and every member is a sum of distinct selected members with signs. Its phase differs from the corresponding sum by at most $100(k+1)X^{-75}$ by [phase_sum](#18_phases/3_characters::lem::phase_sum). This also holds if the same element occurs with different markings. When $k=0$ take the zero character.

2. **A walk with phases.**
   For $k>0$, take $\lfloor X^{62}\rfloor$ independent steps in $M\times\mathbb T$, each zero with probability $1/2$ and otherwise uniform over $(b_i,\beta_i)$ with independent uniform sign. Write $(Z,T_*)$ for their sum. On $Z=0$ the accumulated phase has distance at most $100X^{62-75}$ from zero. Moreover $\Pr(Z=0)\ge1/|M|$, since the character coefficients for the first-coordinate walk are nonnegative and include the trivial coefficient one. It follows that

   $$
                  |M|\operatorname{Re}\mathbb E
                            [\mathbf e(T_*)\mathbf1_{Z=0}]\ge 1/2.
   $$

3. **Extracting a character.**
   Expanding the indicator by character orthogonality, the left side equals

   $$
        \sum_{\lambda\in\widehat M}
           \left(\frac12+\frac1{2k}\sum_{i=1}^k
                         \cos(2\pi(\beta_i-\lambda(b_i)))\right)^{\lfloor X^{62}\rfloor}.
   $$

   If no character were within $X^{-28}/(2k)$ of all prescribed values, this would be at most $\exp(X-cX^{62-56}/k^3)=o(1)$, by $1-\cos(2\pi a)\gg\|a\|_{\mathbb T}^2$. Use such a character and the signed sums above to get the stated error for the full family. $\blacksquare$

---

<a id="18_phases/3_characters::lem::axis_kernel"></a>`lem::axis_kernel` << [def::axis_module](#18_phases/3_characters::def::axis_module)

**Lemma (Short representatives and pointwise equivariance).**
Use the characters of [point_characters](#18_phases/3_characters::lem::point_characters). The following properties hold.

1. Every $z\in M$ with $\|\psi(z)\|_{\mathbb T}<1/8$ for all $\psi\in\Psi$ is a signed sum from $\mathcal B$ of length at most $X^{21}$. If such $z$ is nonzero, then

   $$
       \nu\{y:|\mathbf e(\lambda_y(z))-1|\ge\sqrt{\gamma/2}\}\ge\gamma/4.
   $$

2. If $|u|,|v|\le N$ and $uy=vy$, the character $z\mapsto\lambda_y(z(u-v))$ belongs to $\Psi$. Also

   $$
                     \lambda_y(zu)=\lambda_{uy}(z)
                         \qquad (z\in U,\ u\in\mathcal A).
   $$

3. Every member of $U$ has $Y$ length at most $X^{43}$. There exists a positive integer $e$ with $\log e=O((W')^2\log(2W'))=o(K)$ such that

   $$
                      e z(a-1)=0
                         \qquad(z\in U,\ a\in\mathcal A).
   $$

**Proof.**

1. **Detection on the short sums.**
   Apply [short_sums](../17_shifts/2_fourier.md#17_shifts/2_fourier::lem::short_sums) with $\rho=X^{-8}$. On any resulting sum the error in replacing its character value by the prescribed phase sum is at most $X^{21-28}=o(1)$ by [point_characters](#18_phases/3_characters::lem::point_characters). For a nonzero sum, [phase_sum](#18_phases/3_characters::lem::phase_sum) gives a mean square at least $2\gamma-o(1)$ for the resulting differences from one. Each squared difference is at most four, so the mass at or above $\gamma/2$ is at least $\gamma/4$ for large $X$.

2. **One-point differences.**
   On every $xa\in\mathcal B$ the terms $\lambda_y(xau)$ and $\lambda_y(xav)$ are within $X^{-28}$ of the same value $\alpha_x(a u y)=\alpha_x(a v y)$ under the stated point condition. This proves the first assertion. For a letter $u$, the character $z\mapsto\lambda_y(zu)-\lambda_{uy}(z)$ is likewise bounded by $2X^{-28}$ on $\mathcal B$. Hence it belongs to $\Psi$ and vanishes on $U$. The identity extends to every word by invariance of $U$.

3. **An integer killing the differences.**
   Part 1 applies to every member of $U$, each summand having $Y$ length below $X^{21}$. Thus the asserted length bound holds. The map $z\mapsto(\lambda_y(z))_{y\in\Omega}$ embeds $U$ into $\mathbb T^\Omega$ by part 1 and intertwines the actions by part 2. Its image has the support bound of [phase_module](2_sampling.md#18_phases/2_sampling::def::phase_module) for $G=A$. Here the permutation action factors the action on this image, even if the original lifts had different relations. Part 3 of [phase_increments](2_sampling.md#18_phases/2_sampling::lem::phase_increments) now gives $e$. $\blacksquare$
