---
namespace: 2_models/2_selection
imports:
  - 1_window.md
---

# Choosing two adjacent commutators

Assume [failure](1_window.md#2_models/1_window::as::failure) and use the segments from [witnesses](1_window.md#2_models/1_window::lem::witnesses). We work within one stage. If the last energy does not fall far below the first, two adjacent terms can be compared using a common pair of probability laws.

---

<a id="2_models/2_selection::def::geometric"></a>`def::geometric` << [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window)

**Definition (Geometric walks).**
Write $\sigma$ for the probability law on the group obtained by taking a uniform position in the current alphabet $\mathcal A$. For $a>1$, define

$$
 \nu_a=\sum_{j\ge0}a^{-1}(1-a^{-1})^j\sigma^{*j},
 \qquad n=Q^{200},\qquad \nu=\nu_{2n}.
$$

Here $\sigma^{*0}$ is the point mass at $1$, and $\rho*\tau$ is the law of $gh$ for independent $g\sim\rho$ and $h\sim\tau$. The walk with endpoint law $\nu_a$ has a random number of steps, of mean $a-1$, independent of its letters. Every $\nu_a$ is symmetric and has full support.

---

<a id="2_models/2_selection::lem::walk_bounds"></a>`lem::walk_bounds` << [def::geometric](#2_models/2_selection::def::geometric), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet)

**Lemma (Convolution and translation bounds).**
For $1<b<a$ one has

$$
           \nu_b*\nu_a\le(1-b/a)^{-1}\nu_a .
$$

If $|h|_{\mathcal A}\le\lceil2X\rceil$, then $\nu(h)\ge e^{-X^2}$ and $\nu*\delta_h\le e^{X^2}\nu$.

**Proof.**
In the convolution, the coefficient of $\sigma^{*j}$ divided by its coefficient in $\nu_a$ is

$$
 \frac1b\sum_{k=0}^j\left(\frac{1-1/b}{1-1/a}\right)^k
        \le\frac{a-1}{a-b}.
$$

For a single letter $s$, the recursion $\nu=\delta_1/(2n)+(1-1/(2n))\nu*\sigma$ bounds $\nu*\delta_s$ by $|\mathcal A|(1-1/(2n))^{-1}\nu$. For a prescribed word of length $j\le\lceil2X\rceil$ its walk probability is at least

$$
        (2n)^{-1}(1-1/(2n))^j|\mathcal A|^{-j}.
$$

The negative logarithm is $O(u+X\log X)=o(X^2)$. The translation bound follows by iteration of the single-letter bound. $\blacksquare$

---

<a id="2_models/2_selection::lem::mean_square"></a>`lem::mean_square` << [def::geometric](#2_models/2_selection::def::geometric), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window)

**Lemma (Mean square displacement).**
Write $\mathcal E(w)=\mathbb E_{s\sim\sigma}L_w(s)^2$. For $a>1$,

$$
        \mathbb E_{d\sim\nu_a}L_w(d)^2\le(a-1)\mathcal E(w).
$$

**Proof.**
The operator $P_\sigma=\mathbb E_\sigma U_s$ is a self-adjoint contraction. At length $j$ the expectation is $2\langle w,(I-P_\sigma^j)w\rangle$. Apply $1-t^j\le j(1-t)$ on $[-1,1]$ and average over $j$. $\blacksquare$

---

<a id="2_models/2_selection::def::energies"></a>`def::energies` << [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet), [def::geometric](#2_models/2_selection::def::geometric)

**Definition (Constrained energies).**
At stage $0\le q\le X$, put

$$
  b_q^+=X^{700}-4qX^{600},\qquad b_q^-=b_q^+-X^{600},
  \qquad a_*=nX^{500}.
$$

Use the current segment $x_0,\ldots,x_{I_0}$ with center $v=v_q$. For $b_q^-\le b\le b_q^+$, $0\le c\le2X^{-100}$ and $Q^{-1/100}\le\lambda\le1$, let $\mathcal P_b$ consist of the probability measures bounded pointwise by $e^b\nu$. Set

$$
 \begin{aligned}
 A_j(b,z)&=\max_{\rho\in\mathcal P_b}
                  \mathbb E_{g\sim\rho}\|\beta_z(x_j^g)\|^2,\\
 F_j(b,c)&=\min_{\|z\|\le c} A_j(b,z),\\
 G_i(b,c,\lambda)&=\min_{\|z\|\le c}
      \big(A_i(b,z)+\lambda A_{i-1}(b,z)\big)
                         \qquad(1\le i\le I_0).
 \end{aligned}
$$

These extrema exist by compactness and continuity. The maximum over the probability polytope is a maximum of finitely many convex quadratic functions of $z$.

---

<a id="2_models/2_selection::def::entry"></a>`def::entry` << [def::energies](#2_models/2_selection::def::energies), [def::geometric](#2_models/2_selection::def::geometric), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window)

**Definition (Entry estimates and energy drop).**
Take $v_0$ from [initial](1_window.md#2_models/1_window::lem::initial). The entry estimates at stage $q$ are

$$
    \|v_q-v_0\|\le X^{-90},\qquad
    d_q:=\sqrt{a_*\,\mathcal E(v_q)}\le(1+10q)X^{-100},\qquad
    B_q:=A_0(b_q^+,0)\le Q^{-3200}.
$$

A drop means $F_{I_0}(b_q^-,2X^{-100})<Q^{-1000}B_q$.

---

<a id="2_models/2_selection::lem::range"></a>`lem::range` << [def::entry](#2_models/2_selection::def::entry), [def::energies](#2_models/2_selection::def::energies), [def::geometric](#2_models/2_selection::def::geometric), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure)

**Lemma (Initial estimates and logarithmic range).**
The entry estimates hold at stage zero. At any stage satisfying them, throughout the parameter ranges,

$$
   e^{-3X}\le F_j(b,c),\qquad
   F_i(b,c)\le G_i(b,c,\lambda)
      \le17 F_{i-1}(b+X^2,c)\quad(b+X^2\le b_q^+) .
$$

For $b+(I_0+1)X^2\le b_q^+$ the upper bound on all these minima is $17^{I_0+1} B_q\le Q^{-3100}$.

**Proof.**
At stage zero [initial](1_window.md#2_models/1_window::lem::initial) gives $d_0\le3Q^{-1800}X^{250}<X^{-100}$. For any $\rho\in\mathcal P_{b_0^+}$ multiply path probabilities by $\rho(g)/\nu(g)$ at the endpoint. The event that the path has more than $nX^{705}$ steps then has probability at most $\exp(b_0^+-X^{705}/2)\le e^{-X^{704}}$. Otherwise $x_0^g$ has $S$-length at most $2nX^{705}+Q^2\le Q^{201}$. Thus $B_0\le9Q^{-3398}+4e^{-X^{704}}\le Q^{-3200}$.

For the lower bound, the short conjugates of $x_j$ in [covering](1_window.md#2_models/1_window::lem::covering) generate its normal closure since $|x_j|_S\le Q^{1904}$. Together with inverses and $1$, they have a product of length at most $\lceil e^X\rceil+1$ outside $S^{Q^{3000}}$. Otherwise their balls keep growing by at least one point per step, exceeding $e^X$, or have filled a normal subgroup contained in that ball. Both are impossible.

The product has displacement at least one at $v_0$, hence at least $1/2$ at $v_q+z$. By subadditivity some short conjugate has displacement at least $e^{-X}/4$, and the point mass at its conjugator is allowed by [walk_bounds](#2_models/2_selection::lem::walk_bounds). This gives the lower bound, including for the first energy at $q=X$.

For the upper comparison use $x_i^g=[x_{i-1}^g,x_{i-1}^{gh_{i-1}}]$ and

$$
     \|\beta_z([p,p'])\|\le2(\|\beta_z(p)\|+\|\beta_z(p')\|).
$$

Right translation by $h_{i-1}$ sends $\mathcal P_b$ into $\mathcal P_{b+X^2}$ by [walk_bounds](#2_models/2_selection::lem::walk_bounds). Thus $A_i(b,z)\le16A_{i-1}(b+X^2,z)$. Adding the term with coefficient $\lambda$ and minimizing proves the comparison. Iterating before minimization and testing at zero gives the asserted upper bound, since $I_0=o(u)$. $\blacksquare$

---

<a id="2_models/2_selection::def::parameters"></a>`def::parameters` << [def::entry](#2_models/2_selection::def::entry), [def::energies](#2_models/2_selection::def::energies), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth)

**Definition (Comparison parameters).**
Work at a stage satisfying the entry estimates. Take $N=X^4$ and grid points

$$
    b(j)=b_q^-+jX^3,\qquad c(j)=2X^{-100}-j\delta,\qquad
    \delta=X^{-106},\qquad 0\le j\le N+1 .
$$

Thus $b(j)+(I_0+1)X^2\le b_q^+$ and $c(j)\ge X^{-100}$. Choose $1\le i\le I_0$, an index $0\le j<N$ and $Q^{-1/100}\le\lambda\le1$. Write

$$
 b=b(j),\quad c=c(j),\quad b'=b+X^3,\quad
 G=G_i(b,c,\lambda),\quad G'=G_i(b',c-\delta,\lambda).
$$

A selection is successful if

$$
     G'=(1+o(1))G,\qquad
      \lambda A_{i-1}(b',z')=o(G')
$$

for every minimizer $z'$ in the definition of $G'$.

---

<a id="2_models/2_selection::lem::selection"></a>`lem::selection` << [def::parameters](#2_models/2_selection::def::parameters), [def::entry](#2_models/2_selection::def::entry), [def::energies](#2_models/2_selection::def::energies), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth)

**Lemma (Simultaneous selection).**
If a stage satisfying the entry estimates has no drop, there is a successful selection. The errors tend to zero uniformly over such stages.

**Proof.**
Choose $i$ uniformly from $1,\ldots,I_0$, $j$ uniformly from $0,\ldots,N-1$ and $\lambda$ uniformly from the first $\lfloor u/100\rfloor$ terms of $1,1/2,1/4,\ldots$, independently. Thus $\lambda/2\ge Q^{-1/100}$. Passing to $b',c-\delta$ advances one grid step. Both changes increase the minimum weakly, so telescoping and [range](#2_models/2_selection::lem::range) give

$$
   0\le\mathbb E\log(G'/G)\ll X/N=o(1).
$$

At any minimizer $z'$ for $G'$, halving $\lambda$ saves at least $\lambda A_{i-1}(b',z')/2$. With $G''=G_i(b',c-\delta,\lambda/2)$ we get

$$
  \frac{\lambda A_{i-1}(b',z')}{2G'}\le1-G''/G'\le\log(G'/G'').
$$

At fixed $i,j$ the last logarithm telescopes in $\lambda$. Write $F_i[j]=F_i(b(j),c(j))$. By [range](#2_models/2_selection::lem::range), the average is at most

$$
   \frac{\log 17+\log F_{i-1}[j+2]-\log F_i[j+1]}
      {\lfloor u/100\rfloor}.
$$

Indeed $b(j+2)\ge b'+X^2$ and $c(j+2)\le c-\delta$. Replacing $j+2$ by $j+1$ in the numerator costs $O(X/N)$ on averaging over $j$. The remaining differences telescope in $i$. Now $F_0[j+1]\le B_q$ and $F_{I_0}[j+1]\ge F_{I_0}[0]\ge Q^{-1000} B_q$ by the absence of a drop. Thus

$$
 \mathbb E\log(G'/G'')\le
   \frac{\log17+O(X/N)+1000u/I_0}{\lfloor u/100\rfloor}=o(1).
$$

Choose a triple with the sum of the two nonnegative logarithms at most its mean. This works for all minimizers. $\blacksquare$

---

<a id="2_models/2_selection::lem::uniform_laws"></a>`lem::uniform_laws` << [def::parameters](#2_models/2_selection::def::parameters), [def::energies](#2_models/2_selection::def::energies), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure)

**Lemma (One pair of laws for every center).**
For a successful selection there are $\rho_+,\rho_-\in\mathcal P_b$ such that for every $\|z\|\le c$,

$$
    \mathbb E_{\rho_+}\|\beta_z(x_i^g)\|^2
       +\lambda\mathbb E_{\rho_-}\|\beta_z(x_{i-1}^g)\|^2\ge G.
$$

**Proof.**
Index the vertices of $\mathcal P_b\times\mathcal P_b$ by $j$ and let $f_j(z)$ be the displayed left side at vertex $j$. We have $\min_z\max_j f_j(z)=G$. The set of all vectors $(f_j(z))_j$ for feasible $z$, enlarged by the nonnegative orthant, is convex by componentwise convexity. It is closed by compactness of the feasible ball. It is disjoint from the open convex box where all coordinates are less than $G$.

Orient a separating hyperplane toward the enlarged set. Its normal has nonnegative entries since the set is closed under addition of the nonnegative orthant. Normalize its entries to sum to one. The supremum on the open box is $G$, so this convex combination of the vertex functions is at least $G$ throughout the ball. Combine the corresponding vertex laws with the same coefficients. $\blacksquare$
