---
namespace: 19_caps/4_ratios
imports:
  - 3_subgaussian.md
  - ../1_foundations/1_notation.md
  - ../9_commuting/2_information.md
---

# Phase ratios after further restrictions

Let $W>0$, $\log K=o(W)$, $W=o(K)$, $d\le e^{3K}$. For a law $\mu$ on labels and unit circle variables $u,v$ write

$$
       d_\mu(u,v)=\inf_{|z|=1}\|u-zv\|_{L^2(\mu)}
                       =\sqrt{2-2|\mathbb E_\mu u\bar v|}.
$$

This is a pseudometric by the triangle inequality in $L^2$ and invariance under a constant phase. In particular $\operatorname{Var}_\mu u\le d_\mu(u,1)^2\le 2\operatorname{Var}_\mu u$.

---

<a id="19_caps/4_ratios::def::graph"></a>`def::graph` << [19_caps/3_subgaussian::def::matching](3_subgaussian.md#19_caps/3_subgaussian::def::matching)

**Definition (Graph of phase ratios).**
Take the uniform law $\mu$ on a finite label set $B$ whose phases $\chi_i$ satisfy the matching bound with $L_0=e^{O(W)}$. Fix $0<\delta_1\le1$ with $\delta_1^{-1}\le e^{O(W)}$ and put

$$
        b=\delta_1/100,\quad u_0=b/100,\quad
        \epsilon_0=u_0^2/100,\quad R=\lceil10^6 L_0/b^2\rceil .
$$

The active rows and directed edges are

$$
 \mathcal A=\{i:d_\mu(\chi_i,1)\ge\delta_1\},\qquad
 \mathcal G=\{(i,j): i\in\mathcal A,\ d_\mu(r_{ij},1)\le b\},
              \qquad r_{ij}=\chi_i\bar\chi_j.
$$

---

<a id="19_caps/4_ratios::lem::degree"></a>`lem::degree` << [def::graph](#19_caps/4_ratios::def::graph)

**Lemma (Degree bounds).**
Every active row has a loop and each column used by an edge has $d_\mu(\chi_j,1)\ge\delta_1-b$. Both the incoming and outgoing degrees are at most $R$.

**Proof.**
Suppose a matching of size $m$ has terms at $d_\mu$-distance at most $s$ from a single unit circle variable $u$, with $\sqrt{\operatorname{Var}_\mu u}\ge 2s$. After multiplying the terms by constant phases, their average is within $s$ of $u$ in $L^2$. Centering is orthogonal projection. Thus the variance of the average is at least $\operatorname{Var}_\mu u/4$, and by [moments](3_subgaussian.md#19_caps/3_subgaussian::lem::moments) it is at most $4L_0/m$. In particular

$$
                          m\operatorname{Var}_\mu u\le16 L_0 .
$$

The loop and column assertions are immediate from the definitions. For either degree apply the estimate to individual phases on the opposite endpoints, with $u$ the phase on the given endpoint and $s=b$. Here $\sqrt{\operatorname{Var}_\mu u}\ge(\delta_1-b)/\sqrt2$. $\blacksquare$

---

<a id="19_caps/4_ratios::lem::robust"></a>`lem::robust` << [def::graph](#19_caps/4_ratios::def::graph), [9_commuting/2_information::def::information](../9_commuting/2_information.md#9_commuting/2_information::def::information)

**Lemma (Deleting rows after a restriction).**
For the uniform law $\nu$ on any nonempty subset of $B$ of log loss $h$, there is a set of at most $O((K+1)L_0^2\epsilon_0^{-6}h)$ exceptional active rows with the following property. If $\mathcal C$ is a set of ordered pairs from the remaining active rows to arbitrary columns, and the $r_{ij}$ on $\mathcal C$ have $d_\nu$-diameter at most $u_0$, then either at most $10R^2$ different rows occur or $\mathcal C\subseteq\mathcal G$.

**Proof.**

1. **Two exceptional sets.** In terms with $|\mathbb E_\nu r_e-\mathbb E_\mu r_e|>\epsilon_0$ take a maximal matching. The set $C$ of its indices has size $\le16L_0h/\epsilon_0^2$ by [moments](3_subgaussian.md#19_caps/3_subgaussian::lem::moments), since $D(\nu\Vert\mu)=h$. Thus any term using only indices outside $C$ has deviation at most $\epsilon_0$. In particular two ratios with all indices outside $C$ at $d_\nu$-distance at most $u_0$ have $d_\mu$-distance at most $2u_0$, by the bound on their four-index moment.

   Under $\nu$ record the phases in $C$ to error $e^{-20K}$ in a variable $Z$. Averaging the second inequality of [moments](3_subgaussian.md#19_caps/3_subgaussian::lem::moments) with $\nu(\cdot\mid Z)$ as the new law gives

   $$
       \sum_e\mathbb E_\nu|\mathbb E_\nu(r_e\mid Z)-\mathbb E_\mu r_e|^2
                       \le4L_0(h+\mathsf H_\nu(Z))\ll L_0(h+K|C|)
   $$

   for each matching. Indeed the conditional density relative to $\mu$ on the fiber is $e^h/\Pr_\nu(Z)$. Take another maximal matching, now of terms on at most two indices with root mean square deviation greater than $\epsilon_0$ in this formula. Declare its indices and $C$ exceptional where they are active rows. The displayed estimates imply the size bound.

   For every one- or two-index term $r_e$ on the remaining active rows which is within $2b$ in $L^2(\nu)$ of a function of $Z$, we have

   $$
        1-|\mathbb E_\mu r_e|^2
            \le1-\mathbb E_\nu|\mathbb E_\nu(r_e\mid Z)|^2+2\epsilon_0
            \le4b^2+2\epsilon_0.
   $$

   Here we used maximality of the second matching, the unit modulus bound and the least squares property of conditional expectation.

2. **Edges using the recorded columns.** Consider the edges of $\mathcal C$ with columns in $C$. For two such edges $(i,j),(l,k)$, the ratio $\chi_i\bar\chi_l$ is within $u_0$ in $L^2(\nu)$ of a constant phase times $\chi_j\bar\chi_k$, which is determined by $Z$ up to error $2e^{-20K}$. The last inequality gives $d_\mu(\chi_i,\chi_l)\le3b$. The matching estimate from [degree](#19_caps/4_ratios::lem::degree) for individual phases now bounds the number of distinct rows here by $R$.

3. **A matching on the other columns.** Suppose more than $10R^2$ rows occur overall. Among edges outside $C$ in both indices the $d_\mu$-diameter of ratios is at most $2u_0$. In any given column there are at most $R$ different rows by [degree](#19_caps/4_ratios::lem::degree) and its matching estimate. Select one edge per occurring row, giving more than $10R^2-R$ edges.

   Each index occurs in at most $R+1$ of these, so a greedy matching has more than $R$ members. Every ratio with both indices outside $C$ in $\mathcal C$ must therefore have $d_\mu(r_{ij},1)\le b/2$. Otherwise take it as the variable $u$ in the matching estimate, with $\sqrt{\operatorname{Var}_\mu u}>b/(2\sqrt2)$, and use the selected matching with $s=2u_0$ to contradict its size.

   For these edges we also have $d_\nu(r_{ij},1)\le b$ by the first matching. If there were still an edge in $\mathcal C$ with column in $C$, its ratio would satisfy $d_\nu(r_{ij},1)\le b+u_0$. Thus $\chi_i$ would be within $2b$ in $L^2(\nu)$ of a constant phase times a recorded phase. The estimate for predictable terms gives $d_\mu(\chi_i,1)<3b$, contradicting activity. This proves the assertion for unrestricted columns. $\blacksquare$

---

<a id="19_caps/4_ratios::lem::dephase"></a>`lem::dephase` << [def::graph](#19_caps/4_ratios::def::graph), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Averaging the conjugation action).**
With $\nu$ and the exceptional rows of [robust](#19_caps/4_ratios::lem::robust), put $D_x=\operatorname{diag}(\chi_i(x))$. Fix one label $y$ in the restricted set. Let

$$
  \xi=\prod_{h=1}^m D_y^*D_{x_h},\qquad
       m=\lceil10^{12}K^3/u_0^2\rceil,\qquad
            \widehat\xi=\xi\otimes\overline\xi
$$

with $x_h$ independent of law $\nu$. On matrix vectors, identifying $vw^*$ with $v\otimes\bar w$, the operator $\widehat\xi$ acts by $Y\mapsto\xi Y\xi^*$. Let $T_0\ge0$ act on the space of matrix vectors supported in the remaining active rows, $T_{ii}$ its compression to row $i$, and $\Pi$ a coordinate projection containing all edges of $\mathcal G$ there. Then

$$
  \|\mathbb E_\xi\widehat\xi^* T_0\widehat\xi\|_2^2
   \le e^{-30K}\|T_0\|_2^2+
          4\|\Pi T_0\Pi\|_2^2+40R^2\sum_i\|T_{ii}\|_2^2 .
$$

The conclusion still holds on deleting any additional rows.

**Proof.**
For pairs of coordinates $s=(i,j)$ and $t=(l,k)$ put $u=d_\nu(r_s,r_t)$. The squared modulus of the multiplier of the $s,t$ entry is $(1-u^2/2)^{2m}\le e^{-mu^2}$. If this exceeds $e^{-30K}$, then $u<u_0/(10^4K)$.

Partition the ordered pairs using $d_\nu$. Take a uniform random ordering and independently a radius uniform on $[u_0/4,u_0/2]$. Assign each point to the first center in the ordering at distance at most this radius. The classes have diameter at most $u_0$. Two points at distance $u$ are separated with probability at most

$$
                      \frac{4u}{u_0}\sum_{j=1}^{d^2}\frac1j .
$$

Indeed order the possible centers by the smaller distance to the two points. If the $j$th center is the first in the random ordering covering one of the two and misses the other, the radius belongs to an interval of length at most $u$, and this center precedes all the previous $j-1$ in the random ordering.

Thus, whenever the multiplier exceeds the indicated threshold in squared modulus, both points lie in one class with probability at least $1/2$. With $E_{\mathcal C}$ the coordinate projections this bounds the squared norm by

$$
 e^{-30K}\|T_0\|_2^2+
                2\mathbb E\sum_{\mathcal C}\|E_{\mathcal C}T_0 E_{\mathcal C}\|_2^2 .
$$

In this sum the classes contained in $\mathcal G$ together cost at most $\|\Pi T_0\Pi\|_2^2$ before the factor two. Every other class uses at most $10R^2$ rows by [robust](#19_caps/4_ratios::lem::robust). Split its projection into row projections $E_i$. Positivity gives

$$
           \|E_i T_0 E_j\|_2^2
                    \le\|E_iT_0E_i\|_2\|E_j T_0 E_j\|_2
$$

by Cauchy–Schwarz on $T_0^{1/2}E_i T_0^{1/2}$ and $T_0^{1/2}E_j T_0^{1/2}$. Sum first over the rows in the class and then over classes, noting that for a given row the column subsets are disjoint. This gives the result with room in the constants. $\blacksquare$
