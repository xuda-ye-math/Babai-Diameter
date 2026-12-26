---
namespace: 2_models/2_selection
imports:
  - 1_window.md
---

# Choosing two adjacent commutators

Assume [failure](1_window.md#2_models/1_window::as::failure) and fix a sequence supplied by [witnesses](1_window.md#2_models/1_window::lem::witnesses). This module selects two adjacent terms of that sequence and a radius for translating $v$. The same choices will work for a slightly increased density bound and a slightly decreased radius.

---

<a id="2_models/2_selection::def::geometric"></a>`def::geometric` << [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window)

**Definition (Geometric walks).**
Write $\sigma$ for the uniform probability on $\mathcal A$. For $a>1$, define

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

<a id="2_models/2_selection::def::energies"></a>`def::energies` << [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth), [def::geometric](#2_models/2_selection::def::geometric)

**Definition (Constrained energies).**
Use the sequence $x_0,\ldots,x_{I_0}$ fixed above. For parameters in the ranges

$$
 X^3\le b\le X^8,\qquad 1/12\le c\le1/4,\qquad
 Q^{-1/100}\le\lambda\le1,
$$

let $\mathcal P_b$ consist of probability measures bounded pointwise by $e^b\nu$. Set

$$
 \begin{aligned}
 A_j(b,z)&=\max_{\rho\in\mathcal P_b}
                  \mathbb E_{g\sim\rho}\|\beta_z(x_j^g)\|^2,\\
 F_j(b,c)&=\min_{\|z\|\le c\|v\|} A_j(b,z),\\
 G_i(b,c,\lambda)&=\min_{\|z\|\le c\|v\|}
      \big(A_i(b,z)+\lambda A_{i-1}(b,z)\big)
                         \qquad(1\le i\le I_0).
 \end{aligned}
$$

These extrema exist by compactness and continuity in the variables being optimized. The maximum over the probability polytope is a maximum of finitely many convex quadratic functions of $z$.

---

<a id="2_models/2_selection::lem::range"></a>`lem::range` << [def::energies](#2_models/2_selection::def::energies), [def::geometric](#2_models/2_selection::def::geometric), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure)

**Lemma (Logarithmic range).**
The energies satisfy

$$
 \begin{gathered}
    (D/(2D_+))^2\le F_j(b,c)\le (RQ^{205})^2,\\
    F_i(b,c)\le G_i(b,c,\lambda)\le (RQ^{205})^2,\\
    G_i(b,c,\lambda)\le17F_{i-1}(b+X^2,c)
                                \quad(b+X^2\le X^8).
 \end{gathered}
$$

The logarithms of the minima lie in an interval of length $O(u\log X)$.

**Proof.**
By [window](1_window.md#2_models/1_window::as::window), for each allowed translation there is a short conjugator witnessing displacement at least $3D/(4D_+)$. Its point mass is in $\mathcal P_b$ by [walk_bounds](#2_models/2_selection::lem::walk_bounds), proving the lower bound.

Test the minima at $z=0$. Under the geometric path measure for $\nu$, a step count $J>nX^{12}$ has probability at most $e^{-X^{12}/2}$. A law $\rho\in\mathcal P_b$ is realized by multiplying path probabilities by $\rho(g)/\nu(g)$ at the endpoint $g$. Even under this law the exceptional probability is at most $e^{-X^{10}}$. Outside the exception,

$$
        \|\beta(x_j^g)\|\le R(2nX^{12}+Q^2).
$$

On the exception the bound $2\|v\|$ suffices since $\|v\|\le e^X$. The two energy terms together are at most $(RQ^{205})^2$.

For the last comparison use $x_i^g=[x_{i-1}^g,x_{i-1}^{gh_{i-1}}]$ and

$$
        \|\beta_z([p,q])\|\le2(\|\beta_z(p)\|+\|\beta_z(q)\|).
$$

The law of $gh_{i-1}$ belongs to $\mathcal P_{b+X^2}$ by [walk_bounds](#2_models/2_selection::lem::walk_bounds). Squaring, integrating and adding the term with coefficient $\lambda$ gives an upper bound $17A_{i-1}(b+X^2,z)$ before minimization. The logarithmic range follows from $R\le D\le D_+$ and $\log D_+=O(u\log X)$. $\blacksquare$

---

<a id="2_models/2_selection::def::parameters"></a>`def::parameters` << [def::energies](#2_models/2_selection::def::energies), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth)

**Definition (Comparison parameters).**
Allow $1\le i\le I_0$, $2X^3\le b\le X^8/2$, $1/8\le c\le1/5$ and $Q^{-1/100}\le\lambda\le1$. Write

$$
 b'=b+X^3,\qquad \delta=X^{-6},\qquad
 G=G_i(b,c,\lambda),\qquad G'=G_i(b',c-\delta,\lambda).
$$

A selection is successful if

$$
     G'=(1+o(1))G,\qquad
      \lambda A_{i-1}(b',z')=o(G')
$$

for every minimizer $z'$ in the definition of $G'$.

---

<a id="2_models/2_selection::lem::selection"></a>`lem::selection` << [def::parameters](#2_models/2_selection::def::parameters), [def::energies](#2_models/2_selection::def::energies), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure)

**Lemma (Simultaneous selection).**
There is a successful selection.

**Proof.**
Use a grid of $N=\lfloor X^5/4\rfloor$ steps,

$$
       b_j=(j+2)X^3,\qquad c_j=1/5-jX^{-6}
                       \qquad(0\le j\le N+1).
$$

Choose $i$ uniformly from $1,\ldots,I_0$, $j$ uniformly from $0,\ldots,N-1$ and $\lambda$ uniformly from the first $\lfloor u/100\rfloor$ terms of $1,1/2,1/4,\ldots$, independently. Put $b=b_j$ and $c=c_j$. Passing to $b',c-\delta$ advances one grid step. Both changes increase the minimum weakly, so telescoping and [range](#2_models/2_selection::lem::range) give

$$
   0\le\mathbb E\log(G'/G)\ll u\log X/N=o(1).
$$

At any minimizer $z'$ for $G'$, halving $\lambda$ saves at least $\lambda A_{i-1}(b',z')/2$. With $G''=G_i(b',c-\delta,\lambda/2)$ we get

$$
  \frac{\lambda A_{i-1}(b',z')}{2G'}\le1-G''/G'\le\log(G'/G'').
$$

At fixed $i,j$ the last logarithm telescopes in $\lambda$. By [range](#2_models/2_selection::lem::range), its average is at most

$$
 \frac{\log 17+\log F_{i-1}(b_{j+2},c_{j+2})-\log F_i(b_{j+1},c_{j+1})}
      {\lfloor u/100\rfloor}.
$$

Indeed $b_{j+2}\ge b'+X^2$ and $c_{j+2}\le c-\delta$. Replacing $j+2$ by $j+1$ in the numerator costs $O(u\log X/N)$ on averaging over $j$. The remaining differences telescope in $i$. Thus

$$
 \mathbb E\log(G'/G'')\ll 1/u+(\log X)/N+(\log X)/I_0=o(1).
$$

Choose a triple with the sum of the two nonnegative logarithms at most its mean. This works for all minimizers. $\blacksquare$

---

<a id="2_models/2_selection::lem::uniform_laws"></a>`lem::uniform_laws` << [def::parameters](#2_models/2_selection::def::parameters), [def::energies](#2_models/2_selection::def::energies), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure)

**Lemma (One pair of laws for every center).**
For a successful selection there are $\rho_+,\rho_-\in\mathcal P_b$ such that for every $\|z\|\le c\|v\|$,

$$
    \mathbb E_{\rho_+}\|\beta_z(x_i^g)\|^2
       +\lambda\mathbb E_{\rho_-}\|\beta_z(x_{i-1}^g)\|^2\ge G.
$$

**Proof.**
Index the vertices of $\mathcal P_b\times\mathcal P_b$ by $j$ and let $f_j(z)$ be the displayed left side at vertex $j$. We have $\min_z\max_j f_j(z)=G$. The set of all vectors $(f_j(z))_j$ for feasible $z$, enlarged by the nonnegative orthant, is convex by componentwise convexity. It is closed by compactness of the feasible ball. It is disjoint from the open convex box where all coordinates are less than $G$.

Orient a separating hyperplane toward the enlarged set. Its normal has nonnegative entries since the set is closed under addition of the nonnegative orthant. Normalize its entries to sum to one. The supremum on the open box is $G$, so this convex combination of the vertex functions is at least $G$ throughout the ball. Combine the corresponding vertex laws with the same coefficients. $\blacksquare$
