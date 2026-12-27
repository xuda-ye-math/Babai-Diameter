---
namespace: 18_phases/1_data
imports:
  - ../1_foundations/1_notation.md
  - ../7_local/2_trace.md
---

# Phase data and correction on one abelian axis

A local matrix model gives a permutation action on its blocks. The same marked letters also act by genuine conjugations on an abelian normal subgroup. We keep these two actions distinct, since a word relation far outside the model may hold for only one of them.

---

<a id="18_phases/1_data::as::phase_data"></a>`as::phase_data` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Assumption (Block and phase data).**
Fix $0<t\le10^{-6}$, $0<\gamma<1/8$, $0<\kappa\le\gamma/1000$ and $C_0\ge1$. Let $X\to\infty$ and use

$$
 \begin{gathered}
    K=\log X,\qquad W_+=K^{1/2-496.5t},\qquad
    R=\lceil\exp(3W_+)\rceil,\qquad W'=\log R,\\
    1\le E\le W_+ K^t,\qquad
    \Lambda=\frac{\Gamma}{E W_+K^{60t}},\qquad
    \Gamma>0,\qquad R\log R=o(\Lambda),\quad \log\Gamma=O(K).
 \end{gathered}
$$

In particular $\log K=o(W')$ and $(W')^2\log(2W')=o(K)$. Constants in the assumptions are uniform in the choices of axes and points.

1. Let $H=\langle Y\rangle$ be finite with $1\in Y=Y^{-1}$ and $\log|H|\le X$. Write $Y^s$ for the $Y$ ball of radius $\lfloor s\rfloor$. An abelian normal subgroup $C\triangleleft H$ satisfies

   $$
                       \log|C\cap Y^{R^c}|\le 2\Gamma
   $$

   for each fixed $c>0$ and all sufficiently large $X$. On $Y^{X^{4000}}$ take a local unitary model $\pi$ of dimension $d\le X^3$, operator error at most $X^{-1000}$ and trace gap $\gamma$. In particular $\|\pi(g)-I\|_2^2\ge2\gamma d$ for all nonidentity elements there, using the unnormalized Hilbert–Schmidt norm.

2. Suppose the space has an orthogonal decomposition into nonzero blocks indexed by $\Omega$. Put $\nu(y)=d_y/d$, where $d_y$ is the block dimension. For each $g\in Y^{X^{3900}}$ a unitary permuting the blocks is within operator norm $X^{-80}$ of $\pi(g)$, inducing a permutation $\sigma(g)$. These permutations are locally multiplicative whenever both factors and the product are in this latter ball. They preserve $\nu$.

   For each $c\in C\cap Y^{X^{3900}}$, $\pi(c)$ is within $X^{-75}$ of a unitary acting by a scalar on each block. Write these scalars as $\mathbf e(\alpha_c(y))$, with $\mathbf e(a)=\exp(2\pi i a)$ and $\alpha_c(y)\in\mathbb T=\mathbb R/\mathbb Z$. Take $\alpha_1=0$. We have a fixed set $\mathcal C\subset C\cap Y^{R^{C_0}}$ such that if $g\in Y^{X^{3900}}$ and $\sigma(g)\ne1$, then $[g,c]\ne1$ for some $c\in\mathcal C$.

3. Let $P=\langle S\rangle$ be a soluble permutation group on $\Omega$, with $S$ the union of symmetric sets $S_\ell$ containing one. Each $S_\ell$ is called an axis. Its letters have specified lifts in $Y^{R^{C_0}}$ inducing them via $\sigma$, and within that axis all lifts commute in $H$. Repeated letters may be marked separately. Use the inverse lift for a formal inverse.

   Write $A_\ell=\langle S_\ell\rangle$, which is abelian by local multiplication. We have a partition into $P$-invariant sets $O$, each of size at most $R$. For any subgroup write its subscript $O$ for its permutation image on $O$. Assume $\exp P_O\le R^{C_0}$. For each $\ell,O$ the map

   $$
              A_\ell\longrightarrow (A_\ell)_O\times(A_\ell)_Q
   $$

   is onto except for sets $Q$ of total mass at most $\kappa R^{-5}/100$, with masses obtained by summing $\nu$ on each set.

---

<a id="18_phases/1_data::as::correction"></a>`as::correction` << [as::phase_data](#18_phases/1_data::as::phase_data)

**Assumption (Correction at prescribed quotients).**
Fix one axis with group $A=A_\ell$ and a point $y_*\in\Omega$ called the anchor. For $y\in\Omega$ put $L_y=A/A_y$ with $A_y$ the stabilizer of $y$, so $|L_y|\le R$. Consider lists of point and quotient choices $(y,Q_y)$, where $Q_y$ is a specified nontrivial quotient of $L_y$. The cost of this entry is $\log|Q_y|$. For each axis and anchor assume a family of lists of total cost at most $\Lambda$ with the following properties.

1. The empty list belongs to the family. At each list of cost below $\Lambda$ there is an excluded set of points of mass at most $\gamma/1000$, depending only on that list and the axis and anchor. For every point outside this set, every choice of nontrivial quotient there gives an allowed extension whenever the enlarged cost is at most $\Lambda$.

2. For every list in the family and any prescribed element in each of its quotients and in $L_{y_*}$, one word of length at most $R^{C_1}$ in $S_\ell$ realizes all the prescriptions simultaneously. The constant $C_1$ is fixed.

---

<a id="18_phases/1_data::def::axis_words"></a>`def::axis_words` << [as::phase_data](#18_phases/1_data::as::phase_data)

**Definition (Actions of marked words).**
Write $g$ for a word in the marked letters $S$, $\widetilde g$ for its lift in $H$, and also $g$ for its permutation in $P$ when acting on points. Permutations act on the left. On $C$, written additively, and on functions $w:\Omega\to\mathbb T$ use the right actions

$$
                 xg=\widetilde g^{-1}x\widetilde g,\qquad
                 (wg)(y)=w(gy).
$$

The first formula uses multiplication in $H$ on the right side. In particular $(wg)h=w(gh)$. The same function convention applies to other abelian coefficient groups. Extend right actions linearly to integral group rings. Use $|g|$ for word length with inverses, and $|g|_S$ for minimal length in the permutation group if the underlying group element alone is specified. For $|g|\le X^{3800}$ all lifted prefixes are in $Y^{X^{3900}}$, so $\sigma(\widetilde g)$ is the permutation given by the word.

On a single axis the two actions factor through the free abelian group $\mathcal A$ on its marked letters. For $a\in\mathcal A$, $|a|$ denotes shortest length in these letters and inverses. We write $a$ also for the corresponding monomial in $\mathbb Z[\mathcal A]$. We use $\|z\|_{\mathbb T}$ for the distance of a circle value $z$ to zero.
