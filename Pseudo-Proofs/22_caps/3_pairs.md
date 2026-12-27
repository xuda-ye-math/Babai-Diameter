---
namespace: 22_caps/3_pairs
imports:
  - ../20_rectangles/2_stability.md
  - ../4_sections/2_blocks.md
  - ../7_local/3_chains.md
  - 1_windows.md
  - 2_local.md
---

# Two-block tests and their cost

We use detection data and nested windows<sup>[detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [windows](1_windows.md#22_caps/1_windows::def::windows)</sup> and the dimension convention of [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons). Put $U_s=J_{\rm loc}^{\lfloor s\rfloor}$, $h(A)=\log |A|$, $\partial A=A^{-1}A$ and use the short model $\pi$. For this module write

$$
             a=\Gamma/E,\qquad R_g=\lceil e^{3W_g}\rceil .
$$

The identity $aW_g=o(\eta\Gamma)$ will allow losses of order $aW_g$ on sets of log size close to $\Gamma$.

---

<a id="22_caps/3_pairs::lem::restrict"></a>`lem::restrict` << [22_caps/1_windows::def::detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [22_caps/1_windows::def::windows](1_windows.md#22_caps/1_windows::def::windows), [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable)

**Lemma (Restriction of a commuting set).**
Every nonempty pairwise commuting set $B_0\subseteq U_P$ has a subset $B$ stable at cost $a$ on $U_{P^{10}}$ such that

$$
                   h(B_0)-h(B)=o(aW_g).
$$

**Proof.**
Use the argument of [stable_subtable](../20_rectangles/2_stability.md#20_rectangles/2_stability::lem::stable_subtable) with a local matrix chain. We give the details because $\log|T|$ may exceed $P$. If the current $B_i$ is unstable, choose $z_i\in U_{P^{10}}$ failing to centralize $\partial B_i$ and centralizing the differences of a subset of loss at most $a$.

Keep a largest intersection $B_{i+1}$ with a left coset of $C_T(z_i)$. The loss $\ell_i=h(B_i)-h(B_{i+1})$ is in $(0,a]$. At each step the set of tests centralizing the differences strictly increases.

Choose one $y$ from every nonempty coset and fix $y_*\in B_i$. Use the matrices $x_y=\pi(y^{-1}y_*)$ and witness $\pi(z_i)$. There are at least $\exp(\ell_i)$ labels. With the steps read in reverse order an earlier label commutes with a later witness up to operator error $2P^{-C}$. Within one step $x_{y'}x_y^*$ approximates $\pi((y')^{-1}y)$ to $P^{-C}$, and $(y')^{-1}y$ fails to commute with $z_i$ for distinct cosets.

Hence the squared Hilbert–Schmidt norm of the additive commutator with the witness is at least $\gamma d$. This uses the trace gap on the group commutator and local multiplication. Every label is from $\partial B_0$, so by [local_diagonal](../7_local/3_chains.md#7_local/3_chains::lem::local_diagonal) at parameter $P$ the products of up to $\lceil(\log P)^2\rceil$ of the labels are within $o(\sqrt d)$ of the same $d$-dimensional space of diagonal matrices.

The number of steps of loss $\ell_i\le a/K^2$ is $O_\gamma(K)$ by [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain), reading in chronological order with tests $z_i$ and witnesses one noncommuting difference from $\partial B_i$ per step. All earlier tests centralize this difference since the sets decrease. The chain radii are at most $P^{10}$ and $2P$ with room for $O_\gamma(K)$ products.

Sort the other steps into ranges $2^{-j-1}a<\ell_i\le 2^{-j}a$ for integers $j\ge0$. In a nonempty such range $2^{-j-1}a\ge a/(2K^2)\to\infty$. Apply [matrix_chain](../20_rectangles/2_stability.md#20_rectangles/2_stability::lem::matrix_chain) to the subchain at parameter $P$. The total cost is at most a constant depending on $\gamma$ times

$$
 \frac aK+\sum_{j\ge0}2^{-j}a\left(1+\log(2+2^{j+1}d/a)\right)
      \ll a(1+\log(2+d/a))=o(aW_g)
$$

since $a\gg f/K$ and $\log(2+d/f)=o(W_g)$. $\blacksquare$

---

<a id="22_caps/3_pairs::lem::central_series"></a>`lem::central_series` << [22_caps/2_local::def::alphabet](2_local.md#22_caps/2_local::def::alphabet), [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable)

**Lemma (Testing short elements of an abelian subgroup).**
Take a local alphabet $S$, an abelian subgroup $A\le T$, and an integer $n\ge1$ with $\log n=O(W_g)$. Then either there is a subset of $A\cap S^{n\lceil e^{10W_g}\rceil}$ stable at cost $a$ on $U_{P^{10}}$ with log size at least $a$, or there is a finite chain

$$
          A=A_1>A_2>\cdots>A_m,\qquad A_{m+1}=1
$$

where the last appended subgroup may equal $A_m$. For every $j<m$ there is a $z_j\in U_{P^{10}}$ with $A_{j+1}=A_j\cap C_T(z_j)$ and with at most $e^{2a}$ distinct $A_{j+1}$-cosets meeting $A_j\cap S^n$. We have $h(A_m\cap S^n)\le a$.

**Proof.**
In the absence of the first outcome, [restrict](#22_caps/3_pairs::lem::restrict) gives $h(A\cap S^{n\lceil e^{10W_g}\rceil})\le 2aW_g$, since those words lie in $U_P$. Start at $A_1=A$. For each $j$ stop if $h(A_j\cap S^n)\le a$. Otherwise choose $l=n2^r$ with $r\ge0$, $2l\le n\lceil e^{10W_g}\rceil$, and

$$
          h(A_j\cap S^{2l})-h(A_j\cap S^l)\le a .
$$

There are more than $2W_g$ adjacent intervals to choose from. The set $A_j\cap S^l$ has log size greater than $a$, so it is unstable. Since it contains $1$, some $z_j$ in the test ball does not centralize it, but a subset of log loss at most $a$ lies in one coset of $A_{j+1}=A_j\cap C_T(z_j)$.

Translating this subset by representatives of different cosets in $A_j\cap S^n$ gives disjoint subsets of $A_j\cap S^{2l}$, since $A_j$ is abelian. This proves the bound on cosets. Finiteness and strict decrease give termination. $\blacksquare$

---

<a id="22_caps/3_pairs::def::rank"></a>`def::rank`

**Definition (Logarithmic rank of a pairing).**
For a finite-image alternating bicharacter $p$ on a finitely generated abelian group $M$, put $p^\#(x)=p(x,\cdot)$ and $r(p,M)=\log|p^\#(M)|$. We write $r(p,N)$ for the same quantity with both arguments restricted to $N\le M$. This rank cannot increase under restriction, since the image on $N$ is a quotient of a subgroup of $p^\#(M)$.

---

<a id="22_caps/3_pairs::lem::rank_drop"></a>`lem::rank_drop` << [def::rank](#22_caps/3_pairs::def::rank)

**Lemma (Cost of a ratio).**
For two such pairings $p,q$ on $M$, put $g=p/q$. If $N\le\ker g^\#$, then

$$
           r(g,M)\le r(p,M)-r(p,N)+r(q,M)-r(q,N).
$$

**Proof.**
Let $D_0=\{x\in M:p(x,N)=1\}$. This subgroup is the same for $q$ by alternation. Write $u=[M:D_0]$ and $v=[N:N\cap D_0]\le u$. The ranks on $N$ are both $\log v$.

The restriction of $p^\#(M)$ to $N$ has order $u$ and kernel $p^\#(D_0)$, of order $e^{r(p,M)}/u$. Likewise for $q$. As $g^\#(N)=1$,

$$
    |g^\#(M)|\le[M:D_0+N]|p^\#(D_0)|\,|q^\#(D_0)|
       =\frac{e^{r(p,M)+r(q,M)}}{uv}
       \le\frac{e^{r(p,M)+r(q,M)}}{v^2}.
$$

Taking logarithms gives the result. $\blacksquare$

---

<a id="22_caps/3_pairs::def::pairing_data"></a>`def::pairing_data` << [22_caps/2_local::def::alphabet](2_local.md#22_caps/2_local::def::alphabet), [def::rank](#22_caps/3_pairs::def::rank), [4_sections/2_blocks::def::phase](../4_sections/2_blocks.md#4_sections/2_blocks::def::phase)

**Definition (Tests on phase columns).**
Fix a local alphabet $S$, $H=\langle S\rangle$ and an abelian normal subgroup $A$ of $H$. Use the blocks of [local_blocks](2_local.md#22_caps/2_local::lem::local_blocks) with $D_1=A$, $Z=P$ and $s=1$. Write $n_F$ for the block dimensions, $P_F$ for the projections, and $\nu(F)=n_F/d$.

Use a chain as in the second outcome of [central_series](#22_caps/3_pairs::lem::central_series) and a stage $j\le m$. Let $\mathcal T$ be a nonempty finite subset of $C_H(A)\cap U_P$ with all its pairwise commutators in $A_j\cap S^n$. On the free abelian group $M=\mathbb Z[\mathcal T]$ define pairings $p_F$ by extending the phases $p_F(x,y)=\chi_F(x,y)$ for $x,y\in\mathcal T$ in both arguments. Put

$$
                     \Phi(M)=\sum_F\nu(F)r(p_F,M).
$$

For $j<m$ call an ordered pair $(F,G)$ admissible if $P_F\pi(z_j)P_G$ has a matrix entry of modulus at least $P^{-10}$ in the chosen block basis. Use $g_{FG}=p_F/p_G$ for such a pair. For $j=m$ use all singletons $F$ with $g_F=p_F$. Put

$$
           N=\bigcap_{g}\ker g^\#,\qquad
           \Delta=\Phi(M)-\Phi(N),
$$

where $g$ ranges over these tests.

---

<a id="22_caps/3_pairs::lem::sample_pairs"></a>`lem::sample_pairs` << [def::pairing_data](#22_caps/3_pairs::def::pairing_data), [def::rank](#22_caps/3_pairs::def::rank)

**Lemma (A bounded list of tests).**
One can choose at most $O_\gamma(a)$ tests $g$ of rank $r(g,M)\ll_\gamma\Delta$ each, such that for any $x,y\in\mathcal T$, passing these tests in the sense $g(x,y)=1$ implies $[x,y]\in A_{j+1}$. In that case all the admissible tests on the pair pass.

**Proof.**
For $j<m$ give a pair mass

$$
              \mu(F,G)=d^{-1}\|P_F\pi(z_j)P_G\|_2^2 .
$$

Its marginals are $\nu$. Inadmissible pairs have total mass at most $dP^{-20}=o(1)$. The short commutator $u=[x,y]$ has model within $O(P^{-70})$ of the unitary acting on $F$ by $p_F(x,y)$, for every $F$ simultaneously. This follows by multiplying the block unitaries and using [local_blocks](2_local.md#22_caps/2_local::lem::local_blocks).

If two such commutators $u,u'$ are in the same coset modulo $A_{j+1}$, then $u^{-1}u'$ commutes with $z_j$. Its approximating block scalars commute with $\pi(z_j)$ up to $O(P^{-70})$ in operator norm. Thus on an admissible pair the two corresponding scalars differ by $O(P^{-60})$.

They are roots of orders dividing $n_F$ and $n_G$, so either equal or at distance at least $2/(n_F n_G)\ge 2P^{-6}$. This proves that the test value depends only on the coset. Comparison with the identity also proves the last assertion of the lemma.

For $u\notin A_{j+1}$, the trace gap on $[u,z_j]$ and local multiplication imply

$$
            \sum_{F,G}\mu(F,G)|1-g_{FG}(x,y)|^2
                                  \ge 2\gamma-o(1),
$$

using the same formula for the ratios on all pairs. Indeed the sum is the squared Hilbert–Schmidt norm of the additive commutator of the block scalars with $\pi(z_j)$ divided by $d$. Hence admissible tests detecting $u$ have mass at least $\gamma/4$. At $j=m$ take the law $\nu$ and compare $\pi(u)$ directly with $I$ to get the same lower bound for every $u\ne1$. The phase on each block depends only on the group element by the root separation just used.

Assign zero cost to inadmissible pairs. Using [rank_drop](#22_caps/3_pairs::lem::rank_drop) on the admissible pairs and summing by marginals gives

$$
                    \sum_g \mu(g)r(g,M)\le 2\Delta .
$$

Here admissible tests are indexed with multiplicity, and at the last stage $\mu$ means $\nu$, with $\Phi(N)=0$. Tests of cost above $32\Delta/\gamma$ have mass at most $\gamma/16$, including the case $\Delta=0$ in which all positive-mass costs vanish.

Take $\lceil32(a+1)/\gamma\rceil$ independent draws, discarding inadmissible and expensive ones. There are at most $e^{2a}$ cosets to check. The probability of missing any nontrivial one is at most $e^{2a-4(a+1)}<1$. $\blacksquare$

---

<a id="22_caps/3_pairs::lem::two_step"></a>`lem::two_step` << [22_caps/2_local::def::alphabet](2_local.md#22_caps/2_local::def::alphabet), [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable)

**Lemma (Near-full retention in class two).**
Suppose a local alphabet $S$ generates a group $H$ of class at most two. There is a symmetric set $S'\subseteq S^2$ containing $1$ and a commuting set $B$ such that

$$
       h(S')\ge h(S)-O_\gamma(aW_g),\qquad
       h(B)\ge a,\qquad B\subseteq Z(\langle S'\rangle)
                       \cap (S')^{\lceil e^{O_\gamma(W_g)}\rceil}.
$$

The set $B$ is stable at cost $a$ on $U_{P^{10}}$.

**Proof.**
Use [central_series](#22_caps/3_pairs::lem::central_series) with $A=Z(H)$ and $n=8$. In the first case take $S'=S$ and the given $B$. Otherwise use the chain and block data of [pairing_data](#22_caps/3_pairs::def::pairing_data). Every element of $H$ in the block domain fixes all blocks. For a symmetric test set $\mathcal T\subset S^2$ each phase-column group generated by its columns has order at most $2n_F^2$.

Indeed if larger, its ball of radius $2n_F^2$ would contain more than $2n_F^2$ elements, since every proper ball grows at the next step. Such column products are the columns of the corresponding group products by the phase rules. The lengths are at most $4d^2$ and all the commutators are central, so this contradicts the column bound in [local_blocks](2_local.md#22_caps/2_local::lem::local_blocks).

Record for each $y\in S$ its phase column against $S^2$ on every block with $n_F>R_g$. By the same column bound a largest class $Y_1$ costs $O(Kd/R_g)=o(a)$. On those blocks all pairings on $\partial Y_1$ are trivial, by multiplication of phases.

Induct with $Y_j\subseteq Y_1$ decreasing and $\mathcal T_j=\partial Y_j$ satisfying $[\mathcal T_j,\mathcal T_j]\subseteq A_j$. The commutator lengths are at most eight. Write $M_j=\mathbb Z[\mathcal T_j]$ and $\Phi_j=\Phi(M_j)$, so $\Phi_1\le\log(2R_g^2)$. For stage $j$ choose the list of [sample_pairs](#22_caps/3_pairs::lem::sample_pairs) with cost parameter $\Delta_j$. Fix $y_0\in Y_j$ and record for $y\in Y_j$ and every selected $g$ the column

$$
                         \big(g(y_0^{-1}y,x)\big)_{x\in\mathcal T_j}.
$$

Keeping a largest class $Y_{j+1}$ costs $O_\gamma(a\Delta_j)$ by the definition of rank. Multiplication of phases shows that all selected tests pass on $\mathcal T_{j+1}\times\mathcal T_j$, so the commutators there lie in $A_{j+1}$. Every admissible test therefore passes on this whole rectangle. In particular $M_{j+1}\le N$ for the intersection at stage $j$. This gives $\Delta_j\le\Phi_j-\Phi_{j+1}$ and also maintains the induction hypothesis.

After the last stage $S'=\partial Y_{m+1}$ commutes pairwise and has log size at least $h(S)-o(a)-O_\gamma(a\Phi_1)$. Apply [restrict](#22_caps/3_pairs::lem::restrict) to $S'$ to produce $B$ in the assertion, using $aW_g=o(\Gamma)$ and $h(S)\ge\Gamma/2$. $\blacksquare$
