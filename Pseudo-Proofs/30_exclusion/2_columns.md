---
namespace: 30_exclusion/2_columns
imports:
  - ../1_foundations/1_notation.md
  - ../29_selection/1_data.md
  - 1_data.md
---

# Spectral columns and commuting tests

Fix an admissible choice<sup>[scales](1_data.md#30_exclusion/1_data::def::scales)</sup>. For the selected commuting set<sup>[selected](../29_selection/1_data.md#29_selection/1_data::def::selected)</sup> we partition a common diagonal basis before making a second choice of basis inside each part. This preserves a separation test between distinct parts and permits a rank estimate in the new basis. We use unnormalized Hilbert–Schmidt norms<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>.

---

<a id="30_exclusion/2_columns::def::columns"></a>`def::columns` << [30_exclusion/1_data::def::scales](1_data.md#30_exclusion/1_data::def::scales), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Definition (Columns of a tensor projection).**
Set $L_w z=R(w\otimes z)$ for $w\in\mathcal H$, $z\in\overline{\mathcal H}$. Write $\alpha(w)$ for the Hilbert–Schmidt distance of $L_w$ to the matrices of rank at most $\ell$. In any orthonormal basis $(e_i)$ of $\mathcal H$ set

$$
 \begin{aligned}
       L_i&=L_{e_i}, & T_i&=L_i^*L_i, &
       S_i&=L_i(T_i+\zeta^2 I)^{-1/2},\\
       g_i&=\|S_i\|_2^2, &
       \mathcal J&=\{i:g_i>\ell/2\}, &
       q&=1/R_b .
 \end{aligned}
$$

For an orthogonal projection $J'$ in $\mathcal H$ write $r_{J'}(x)=\|(\pi(x)-I)J'\|_2$ on the model domain.

---

<a id="30_exclusion/2_columns::lem::marks"></a>`lem::marks` << [def::columns](#30_exclusion/2_columns::def::columns)

**Lemma (A small set of coordinates).**
For $i\notin\mathcal J$ one has $\alpha(e_i)^2\le\ell\zeta^2$. There is a subset $M$ of at most $4qd$ coordinates such that every diagonal unitary $U=\operatorname{diag}(u_i)$ with $|u_i-1|\le\tau$ on $M$ satisfies

$$
 \sum_{i\in\mathcal J}|u_i-1|^2
      \ll \tau^2d+\frac{\|[R,U\otimes\overline U]_{\rm add}\|_2^2}
                             {\ell q^3\zeta^2}.
$$

**Proof.**

1. **Regularization.** For eigenvalues $t'$ of $T_i$ counted with multiplicity we have $g_i=\sum_{t'} t'/(t'+\zeta^2)$. When $g_i\le\ell/2$, at most $\ell$ of them are at least $\zeta^2$. All the smaller eigenvalues sum to at most $2\zeta^2 g_i$, proving the rank estimate by singular value truncation.

   Put $w_{ijlh}=|\langle e_l\otimes\overline e_h,S_i\overline e_j\rangle|^2$. At fixed $i$ the weights sum to $g_i$. Their marginal at each $j$ is at most one since $S_i$ is a contraction. Each marginal at $l$ or $h$ is at most $\beta$ by $S_i S_i^*\le R$ and the partial trace bounds.

   For any diagonal unitary $U=\operatorname{diag}(u_i)$,

   $$
      \sum_{i,j,l,h} w_{ijlh}|u_i\bar u_j-u_l\bar u_h|^2
            \le\zeta^{-2}\|[R,U\otimes\overline U]_{\rm add}\|_2^2 .
   $$

   Indeed apply $L\mapsto L(L^*L+\zeta^2 I)^{-1/2}$ to $L_i$ and $\bar u_i(U\otimes\overline U)L_i\overline U^*$. This map is $\zeta^{-1}$-Lipschitz in Hilbert–Schmidt norm. On the Hermitian dilation with off-diagonal blocks $L,L^*$ the map comes from $\phi(x)=x/\sqrt{x^2+\zeta^2}$ by functional calculus, as seen in singular vector bases. Since $|\phi'|\le\zeta^{-1}$, for Hermitian matrices $D_1,D_2$ with orthonormal eigenbases $(v_i),(w_j)$ and eigenvalues $a_i,b_j$, respectively, we get

   $$
      \begin{aligned}
      \|\phi(D_1)-\phi(D_2)\|_2^2
        &=\sum_{i,j}|\phi(a_i)-\phi(b_j)|^2|\langle v_i,w_j\rangle|^2\\
        &\le \zeta^{-2}\sum_{i,j}|a_i-b_j|^2|\langle v_i,w_j\rangle|^2
           =\zeta^{-2}\|D_1-D_2\|_2^2.
      \end{aligned}
   $$

   Both squared norms include a common factor of two when passing from the off-diagonal matrices to the dilation. Before applying the map the sum over $i$ of squared differences is the squared commutator norm, by evaluating on $e_i\otimes\overline e_j$. After applying it the sum is the left hand side.

2. **Sampling.** Take three independent subsets by including each coordinate independently with probability $q$. Retain triples $(j,l,h)$ for which the three coordinates lie in the respective subsets. For each $i$ the retained weight $G_i$ has expectation $q^3 g_i$ and variance at most $3\beta g_i$. In fact two retention indicators are independent unless the triples agree in at least one position. For each position the sum of the products of the corresponding weights over pairs agreeing there is the sum of the squared marginals, at most $\beta g_i$.

   Add to the three subsets' union the indices $i\in\mathcal J$ with $G_i<q^3g_i/2$. By Chebyshev's inequality the expected number added is at most $24\beta d/(\ell q^6)=o(qd)$, since $\log\beta+W=o(\log\ell)$. Fix a realization with total size at most $4qd$ and take this union for $M$.

   For $i\in\mathcal J\setminus M$, retained triples have total weight at least $q^3\ell/4$. On each,

   $$
                  |u_i-1|\le |u_i\bar u_j-u_l\bar u_h|+3\tau .
   $$

   Square, average with these weights for each $i$, and use the commutator bound after summing in $i$. The indices in $M$ contribute at most $\tau^2d$, giving the result. $\blacksquare$

---

<a id="30_exclusion/2_columns::def::partition"></a>`def::partition` << [30_exclusion/1_data::def::scales](1_data.md#30_exclusion/1_data::def::scales), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Definition (A partition and its tests).**
Choose a simultaneous diagonal approximation $Z_x$ to $\pi(x)$ for $x\in B$, in the basis supplied by the selected data. A partition of this basis gives coordinate blocks, denoted by their orthogonal projections $C$. A choice of tests $b_1,\ldots,b_j\in B$ and partition is suitable if

$$
           j\le J_* = 4\tau^{-2}\log(2d),
$$

if outside a common set of $O(J_*\tau^9d)$ basis indices any two indices in distinct blocks have entries differing by at least $\tau^{10}/2$ in some $Z_{b_l}$, and if for each $x\in B$

$$
          \left\|Z_x-\sum_C
                 \frac{\operatorname{tr}(C Z_x)}{\operatorname{rank}C}C
                 \right\|_2\le\tau\sqrt d.
$$

---

<a id="30_exclusion/2_columns::lem::partition"></a>`lem::partition` << [def::partition](#30_exclusion/2_columns::def::partition)

**Lemma (Separation between blocks).**
A suitable partition exists. For such a partition, every contraction $T_0$ on $\mathcal H$ satisfies

$$
  \left\|T_0-\sum_C CT_0C\right\|_2^2
    \ll J_*\tau^9d+
         \tau^{-20}\sum_{l=1}^j\|[T_0,Z_{b_l}]_{\rm add}\|_2^2.
$$

**Proof.**
Start with one block. Whenever the last condition of [partition](#30_exclusion/2_columns::def::partition) fails, use the corresponding label as the next test. Divide the unit circle into equal arcs of length between $\tau/4$ and $\tau/2$ and refine each block by the arc of the test entry. A uniform random rotation gives expected $O(\tau^9 d)$ indices within angular distance $\tau^{10}$ of an endpoint. Choose a rotation attaining this bound.

Choose a uniform index and then another uniformly and independently conditional on the same current block. The mean squared difference of the two test entries exceeds $2\tau^2$, twice the squared error per coordinate. The squared difference is at most $\tau^2/4$ within an arc and always at most four. Hence the probability of separation in the refinement is at least $\tau^2/4$.

The entropy of the block containing a uniform index increases by at least this probability. In a block with new proportions $p_l$ the conditional entropy is at least $1-\sum_l p_l^2$, by $-\log x\ge1-x$. The entropy never exceeds $\log d$, so at most $J_*$ tests suffice. Outside the union of the endpoint exceptions two indices in different blocks were separated by some test with both entries at least $\tau^{10}$ from its endpoints. Their chordal distance exceeds $\tau^{10}/2$, as required.

To bound the off-diagonal entries of $T_0$, first sum the squares in all exceptional rows or columns using the contraction bound. On every other entry between distinct blocks use a separating test and divide the commutator entry by the difference of the two test entries. This gives the asserted inequality. $\blacksquare$

---

<a id="30_exclusion/2_columns::def::retained"></a>`def::retained` << [def::columns](#30_exclusion/2_columns::def::columns), [def::partition](#30_exclusion/2_columns::def::partition)

**Definition (Retained blocks).**
For a suitable partition put

$$
      E_0=\mathbf 1_{[1/2,\infty)}
                        \left(\sum_C CE_{\rm hi}C\right).
$$

Use a basis $(e_i)$ diagonalizing $E_0$ inside each block, and determine $\mathcal J$ in this basis by [columns](#30_exclusion/2_columns::def::columns). Use all the nonzero $CE_0$ for blocks $C$ of rank at most $R_b$ that contain no index of $\mathcal J$. Denote them by $P_1,\ldots,P_n$ in any order, with total projection $J_0$ and basis index set $\mathcal I$ in the new basis. A sum of any subset of these projections is denoted by $J'$.

---

<a id="30_exclusion/2_columns::lem::retained"></a>`lem::retained` << [def::retained](#30_exclusion/2_columns::def::retained), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Lemma (A nontrivial difference and its columns).**
There is $1\ne p_0\in\partial B$ with

$$
 \begin{gathered}
   \|(\pi(p_0)-I)(I-J_0)\|_2\le(\kappa+o(1))\sqrt d,\qquad
   [p_0,x]=1\quad(x\in V_2,\ r_{J_0}(x)\le s).
 \end{gathered}
$$

Moreover, uniformly for all the indicated sums $J'$,

$$
 \begin{aligned}
    \|E_0-E_{\rm hi}\|_2
       +\|[J',\pi(u)]_{\rm add}\|_2&\ll\tau^3\sqrt d
                     && (u\in\mathcal D\cup B\cup\partial B),\\
    \sum_{i\in\mathcal I}
             \big(\alpha(e_i)^2+\|(I-E_{\rm hi})e_i\|^2\big)
       &\le u_0^2 d,
        & u_0&=\exp(-k^{A+31t}).
 \end{aligned}
$$

**Proof.**

1. **The change of basis.** Apply [partition](#30_exclusion/2_columns::lem::partition) to $T_0=E_{\rm hi}$ and to $T_0=\pi(u)$ with $u\in\mathcal D\cup B\cup\partial B$. In the former case the test commutator norms are at most $(\varepsilon+2P^{-30})\sqrt d$. In the latter case they are at most $(2P^{-D}+2P^{-30})\sqrt d$ since the group elements commute. Thus the sum of squared entries across blocks is $O(\tau^6 d)$ in both cases. Here $J_*\tau^9\ll\tau^6$ and $J_*\tau^{-20}(\varepsilon+P^{-30})^2=o(\tau^6)$ by [scales](1_data.md#30_exclusion/1_data::def::scales).

   Put $M_0=\sum_C CE_{\rm hi}C$. Scalar rounding on $[0,1]$ gives

   $$
        \|E_0-M_0\|_2^2\le\operatorname{tr}(M_0-M_0^2)
                            =\|E_{\rm hi}-M_0\|_2^2.
   $$

   The equality follows because block compression preserves trace and is an orthogonal projection for the Hilbert–Schmidt inner product. This yields the estimate on $E_0$. Write $J'=C_{\rm sum}E_0$ with $C_{\rm sum}$ a sum of blocks $C$. Use the bound across blocks for $[C_{\rm sum},\pi(u)]_{\rm add}$, and the given commutator estimate on $E_{\rm hi}$ together with the estimate just proved on $E_0-E_{\rm hi}$ for $[E_0,\pi(u)]_{\rm add}$. This proves the uniform commutator bound. By [marks](#30_exclusion/2_columns::lem::marks) the sum in the last assertion is at most $(\ell\zeta^2+O(\tau^6))d\le u_0^2 d$.

2. **Recording phases.** For $x\in B$ replace each block mean of $Z_x$ by a nearest point of the unit circle, obtaining a unitary $D_x$ scalar on every block. Rounding costs no more in Hilbert–Schmidt norm than the error in taking means, since the distance from a mean to the circle is bounded by its distance from each individual entry. Hence

   $$
     \|D_x-\pi(x)\|_2\le3\tau\sqrt d,\qquad
     \|D_x^*D_y-\pi(x^{-1}y)\|_2\le7\tau\sqrt d\qquad(x,y\in B).
   $$

   For $U=D_x^*D_y$, the partial traces give

   $$
             \|[R,U\otimes\overline U]_{\rm add}\|_2
                                      \ll\sqrt\beta\;\tau\sqrt d .
   $$

   Indeed $\|(M\otimes I)R\|_2\le\sqrt\beta\|M\|_2$ for any $M$, with corresponding bounds on the other side and for the second factor by adjoints and the other partial trace. Replace the two unitary factors one at a time by those for $\pi(x^{-1}y)$ and use the selected data.

   Take the set $M$ from [marks](#30_exclusion/2_columns::lem::marks) in the new basis. Record entries of $D_x$ on $M$ and one entry per block of rank greater than $R_b$, using $O(1/\tau)$ arcs of diameter at most $\tau$. The log number of records is

   $$
               O((qd+d/R_b)\log(2/\tau))=o(m)
   $$

   by [sizes](1_data.md#30_exclusion/1_data::lem::sizes) and $\log(2/\tau)=O(k)$. Since $h(B)\ge a$ and $m=o(a)$, some distinct $x,y$ have the same record. Set $p_0=x^{-1}y$. For the diagonal entries $u_i$ of $U=D_x^*D_y$, [marks](#30_exclusion/2_columns::lem::marks) yields

   $$
           \sum_{i\in\mathcal J}|u_i-1|^2
                 \ll\tau^2d\left(1+\frac{\beta}{\ell q^3\zeta^2}\right)
                 \le\tau d .
   $$

   The last inequality uses $\log(\beta q^{-3}\zeta^{-2})=o(\log(1/\tau))$.

3. **Concentration and centralization.** The displacement of $U$ on the large blocks is at most $\tau\sqrt d$. On the small blocks meeting $\mathcal J$ its squared norm is at most $R_b\tau d$ since $U$ is scalar on each. These bounds cover the range of $E_0-J_0$. On $I-E_0$ use the selected estimate for $F=I-E_{\rm hi}$, and $\|E_0-E_{\rm hi}\|_2\ll\tau^3\sqrt d$. Returning from $U$ to $\pi(p_0)$ gives the error bound $(\kappa+O(\tau+\sqrt{R_b\tau}))\sqrt d=(\kappa+o(1))\sqrt d$ on $I-J_0$.

   For $x'\in V_2$ with $r_{J_0}(x')\le s$, insert $J_0+(I-J_0)$ between $\pi(x')-I$ and $\pi(p_0)-I$. For a unitary $V$ and a projection $J'$ the norms $\|(V-I)J'\|_2$ and $\|J'(V-I)\|_2$ coincide by normality of $V-I$. In either order the product of the two differences has norm at most $2s+2(\kappa+o(1))\sqrt d$. Their additive commutator equals that of the unitaries. By the product rule,

   $$
          \|\pi([p_0,x'])-I\|_2
             \le 4s+(4\kappa+o(1))\sqrt d<\sqrt{2\gamma d}.
   $$

   The trace gap proves centralization. $\blacksquare$
