---
namespace: 23_return/1_columns
imports:
  - ../22_caps/10_translates.md
  - ../22_caps/13_measurements.md
  - ../22_caps/19_width.md
  - ../22_caps/1_windows.md
  - ../22_caps/20_phases.md
  - ../22_caps/7_activity.md
---

# Partitioning the coordinates and marking tensor columns

Use nested windows and joint phase and column data<sup>[windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows), [output](../22_caps/20_phases.md#22_caps/20_phases::def::output)</sup>. Write $H=\mathbb C^d$ and $\mathscr H=H\otimes\bar H$. Keep $R,Q,E_h,F$ for the measurement projections and partial trace<sup>[measurement](../22_caps/13_measurements.md#22_caps/13_measurements::def::measurement)</sup>, so $\beta=3\Lambda^2$ bounds both partial traces of $R$. We will use a single subset of $B$ and a single sequence of projections for both sizes of return.

---

<a id="23_return/1_columns::def::scales"></a>`def::scales` << [22_caps/1_windows::def::windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows), [22_caps/10_translates::def::sampling_scale](../22_caps/10_translates.md#22_caps/10_translates::def::sampling_scale)

**Definition (Parameters for the columns).**
Use

$$
 \begin{gathered}
     R_b=\lceil e^{4W}\rceil,\quad q=1/R_b,\qquad
     l=\lceil e^{\mathcal L_{1.51}}\rceil,\qquad
     \zeta=e^{-\mathcal L_{1.52}},\quad
     \tau=e^{-\mathcal L_{1.54}} .
 \end{gathered}
$$

Call a coordinate block small if it has dimension at most $R_b$. In this chapter $\tau$ always denotes the phase precision. The letters $B,\mathcal Z$ have diagonal approximants $D_b$ in the basis of [output](../22_caps/20_phases.md#22_caps/20_phases::def::output).

---

<a id="23_return/1_columns::lem::partition"></a>`lem::partition` << [def::scales](#23_return/1_columns::def::scales), [22_caps/20_phases::def::output](../22_caps/20_phases.md#22_caps/20_phases::def::output)

**Lemma (A common partition for the tests).**
There is a list $\mathcal T$ of at most $e^{3\mathcal L_{1.54}}$ tests from $B\cup\mathcal Z$, including $\mathcal Z$, and a partition of the coordinates into nonempty blocks with projections $C$. Put $\mathscr P(M)=\sum_C CMC$. Then

* there is a set of at most $O(\tau^6 d)$ boundary coordinates. Coordinates in distinct blocks have phases separated by $\gg P^{-8}$ on some test. If at least one of the coordinates is outside the boundary set the separation on some test is $\gg\tau^{10}$,
* each $b\in B$ has a block scalar unitary $T_b$ with $\|D_b-T_b\|_2\le2\tau\sqrt d$,
* for every sum $J$ of blocks and $u\in\mathcal D$,

  $$
                 \|[J,\pi(u)]_{\rm add}\|_2\le P^{-40}\sqrt d ,
  $$

* for $M\in\{E_h,V,Z,FV\}$,

  $$
             \|M-\mathscr P(M)\|_2\le e^{-\mathcal L_{1.538}}\sqrt d .
  $$

The small blocks meeting both $\Pi$ and $I-\Pi$ have total rank $o(d)$.

**Proof.**

1. **Choosing the cuts.** For each chosen test cut its diagonal phases into equal arcs of angular width in $[\tau/4,\tau/2]$, shifting all endpoints together. Choose the shift so that $O(\tau^9d)$ coordinates are within angular distance $\tau^{10}$ of an endpoint and no coordinate is within $P^{-8}$.

   For a random shift the first count has expectation $O(\tau^9d)$, and the probability of any violation of the second condition is $O(dP^{-8}/\tau)=o(1)$ by [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons). Thus these choices can be made together. Refine the partition by each new arc index, starting with a single part. First use every test in $\mathcal Z$.

2. **Entropy increase.** If for some $b\in B$ the squared error of the phases of $D_b$ from their means on the current parts exceeds $\tau^2 d$, add this test. Take a uniform coordinate and then an independent coordinate within its current part, uniform conditional on that part.

   The mean squared difference of their phases exceeds $2\tau^2$. Since two phases in one arc differ by at most $\tau/2$, and the distance is always at most two, the probability of splitting the two coordinates is at least $\tau^2/4$.

   This is a lower bound for the entropy increase of the partition, by $-\sum p_i\log p_i\ge1-\sum p_i^2$ within each part. Thus at most $4\tau^{-2}\log(2d)$ further tests are needed. Rounding each part mean to the nearest point on the unit circle costs at most the root mean square error on that part, giving the bound on $T_b$.

3. **Boundary and matrix errors.** The union of endpoint neighborhoods gives the boundary count and the two separation statements. The small blocks meeting both sides must touch the exceptions of [output](../22_caps/20_phases.md#22_caps/20_phases::def::output), since the test separation $e^{-50W}$ there exceeds the arc width. Their total rank is at most $R_b e^{-35W}d=o(d)$. For $u\in\mathcal D$ exact commutation with all tests gives $\|[D_b,\pi(u)]_{\rm add}\|\le3P^{-60}$. By comparing entries,

   $$
          \|[J,\pi(u)]_{\rm add}\|_2^2
                      \ll P^{16}\sum_{b\in\mathcal T}
                                    \|[D_b,\pi(u)]_{\rm add}\|_2^2
                      \le P^{-80}d .
   $$

   Here $|\mathcal T|=P^{o(1)}$. For the four other matrices the off-block squared norm is at most

   $$
             O\left(\tau^6d\|M\|^2+
                     \tau^{-20}\sum_{b\in\mathcal T}\|[M,D_b]_{\rm add}\|_2^2\right),
   $$

   using the row and column norm bound at boundary indices. Since all the tests belong to $\mathcal D$, the commutator bounds of [output](../22_caps/20_phases.md#22_caps/20_phases::def::output) apply, with operator error $P^{-60}$ when passing to the diagonal approximants. For $FV$ expand the commutator, using $F=I-E_h$. The operator norms are at most $e^{\mathcal L_{1.49}}+e^{100W}$, so the claimed error follows by [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons). $\blacksquare$

---

<a id="23_return/1_columns::def::regular"></a>`def::regular` << [def::scales](#23_return/1_columns::def::scales), [22_caps/20_phases::def::output](../22_caps/20_phases.md#22_caps/20_phases::def::output)

**Definition (Regularized columns).**
Use a partition as in [partition](#23_return/1_columns::lem::partition). Let $E_0$ be $\mathscr P(E_h)$ rounded at $1/2$ to a projection. Choose an orthonormal basis $(f_i)$ within the blocks making $E_0$ diagonal. For $x\in H$ define $L_x:\bar H\to\mathscr H$ by $L_x z=R(x\otimes z)$ and let $a_l(x)$ be its Hilbert–Schmidt distance to matrices of rank at most $l$. Put

$$
             S_i=L_{f_i}(L_{f_i}^*L_{f_i}+\zeta^2 I)^{-1/2},
                         \qquad g_i=\|S_i\|_2^2 .
$$

Call $i$ heavy when $g_i>l/2$.

---

<a id="23_return/1_columns::lem::marking"></a>`lem::marking` << [def::regular](#23_return/1_columns::def::regular)

**Lemma (A common set of marked coordinates).**
We have $a_l(f_i)^2\le l\zeta^2$ for every index which is not heavy. There are at most $4qd$ marked indices such that, whenever a unitary $U$ diagonal in this basis has $|u_i-1|\le\tau$ at all marked indices,

$$
       \sum_{i:\,g_i>l/2}|u_i-1|^2
          \ll \tau^2 d+(l q^3\zeta^2)^{-1}\|[R,\widehat U]_{\rm add}\|_2^2 ,
                \qquad U f_i=u_i f_i .
$$

**Proof.**
Writing $t$ for the eigenvalues of $L_{f_i}^*L_{f_i}$ with multiplicities, $g_i=\sum t/(t+\zeta^2)$. When $g_i\le l/2$, at most $l$ eigenvalues are at least $\zeta^2$, and the sum of those below is at most $2\zeta^2g_i$. Singular value truncation gives the first assertion.

Set $w_{ijkh}=|\langle f_k\otimes\bar f_h,S_i\bar f_j\rangle|^2$. For fixed $i$ the weights sum to $g_i$. The marginal at each $j$ is at most one by $\|S_i\|\le1$. Each marginal at $k$ or at $h$ is at most $\beta$ by $S_i S_i^*\le R$ and the partial traces. We have the estimate

$$
 \sum_{i,j,k,h}w_{ijkh}|u_i\bar u_j-u_k\bar u_h|^2
                      \le\zeta^{-2}\|[R,\widehat U]_{\rm add}\|_2^2 .
$$

In fact $L\mapsto L(L^*L+\zeta^2 I)^{-1/2}$ is $\zeta^{-1}$-Lipschitz in Hilbert–Schmidt norm. Apply $t\mapsto t/\sqrt{t^2+\zeta^2}$ to the self-adjoint dilation and compare spectral entries as in [truncate](../22_caps/19_width.md#22_caps/19_width::lem::truncate). Compare $L_{f_i}$ and $\bar u_i\widehat U L_{f_i}\bar U^*$. The squared differences before the map sum to the squared commutator norm by testing on $f_i\otimes\bar f_j$, and after the map give the displayed sum.

Take three independent Bernoulli subsets of indices of density $q$. Keep a term if $j,k,h$ belong to the respective subsets. For fixed $i$ the sum $G_i$ of the retained weights has mean $q^3g_i$ and variance at most $3\beta g_i$. Indeed two indicators are independent unless one position shares an index, and the weight products for each type of sharing are at most the corresponding sum of squared marginals.

Mark the three subsets together with all heavy $i$ for which $G_i<q^3g_i/2$. By Chebyshev the expected additional count is $\le24\beta d/(lq^6)=o(qd)$, since $l q^7/\beta\to\infty$. Choose a realization marking at most $4qd$ indices. At every unmarked heavy $i$, we have $G_i\ge q^3l/4$ and on every retained term

$$
               |u_i-1|\le |u_i\bar u_j-u_k\bar u_h|+3\tau.
$$

Square and average by the retained weights. Sum over the unmarked heavy indices and use the commutator estimate, bounding marked terms directly. $\blacksquare$

---

<a id="23_return/1_columns::def::retained"></a>`def::retained` << [def::regular](#23_return/1_columns::def::regular), [22_caps/13_measurements::def::shifts](../22_caps/13_measurements.md#22_caps/13_measurements::def::shifts)

**Definition (Retained blocks).**
Fix the distribution for testing the high subspace from [output](../22_caps/20_phases.md#22_caps/20_phases::def::output). Write

$$
      d_i(U)^2=
       \|L_{U f_i}-\widehat U L_{f_i}\bar U^*\|_2^2
                      +\|[E_h,U]_{\rm add} f_i\|^2 .
$$

Retain small blocks $C\le\Pi$ meeting all of these conditions.

* The block has no original boundary coordinate, and is orthogonal to the exceptional $P_a$ in [width](../22_caps/19_width.md#22_caps/19_width::prop::width).
* Its errors satisfy

  $$
       \|(E_h-E_0)C\|_2+
        \sum_{M\in\{V,Z,FV\}}\|(M-\mathscr P(M))C\|_2
                              \le e^{-\mathcal L_{1.53}}.
  $$

* Both $\|CZC\|$ and $\|CFVC\|$ are at most $1/10$.
* No $f_i$ of the block is heavy, and for every $f_i$ in the block with $E_0 f_i=f_i$ we have $\mathbb E d_i(U)^2\le e^{-\mathcal L_{1.55}}$.

The boundary indices refer to the original coordinate basis. The final conditions use the rotated basis within each block. Let $J_0$ denote the sum of the retained blocks.

---

<a id="23_return/1_columns::lem::initial"></a>`lem::initial` << [def::retained](#23_return/1_columns::def::retained), [22_caps/7_activity::def::activity](../22_caps/7_activity.md#22_caps/7_activity::def::activity)

**Lemma (A common initial centralizer).**
There is a subset $B_1\subseteq B$ with $h(B_1)\ge \Gamma/(4E)$ such that every $p_0\in\partial B_1$ satisfies

$$
        \|(\pi(p_0)-I)(I-J_0)\|_2\le(\sqrt\gamma/100+o(1))\sqrt d .
$$

Thus $\partial B_1$ centralizes $\mathcal D$ and all $x\in V_{R_l}$ with $\|(\pi(x)-I)J_0\|_2\le o(\sqrt d)$ for any given uniform vanishing bound.

**Proof.**

First record on $B$ the scalars of $T_b$ on all marked indices and on every block of rank $>R_b$ to precision $\tau/4$. There are at most $5d/R_b$ positions. The log cost is $O(d\mathcal L_{1.54}/R_b)=o(\Gamma/E)$ by [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons). Use a largest common class $B_1$ and $h(B)\ge\Gamma/(3E)$. For $b,c\in B_1$ put $p_0=b^{-1}c$ and $U=T_b^*T_c=\sum_C u_C C$. By [partition](#23_return/1_columns::lem::partition) and the model bounds,

$$
      \|\pi(p_0)-U\|_2\le5\tau\sqrt d,\qquad
            \|[R,\widehat U]_{\rm add}\|_2\ll\sqrt\beta\,\tau\sqrt d .
$$

For the latter estimate expand the difference of tensor products from $\widehat{\pi(p_0)}$. For any matrix $M$ the norm $\|(M\otimes I)R\|_2$ and its second-factor counterpart are at most $\sqrt\beta\,\|M\|_2$, by the partial traces. Use the same estimates on adjoints and then [output](../22_caps/20_phases.md#22_caps/20_phases::def::output) for $p_0\in\mathcal D$.

1. **Small total rank.** The mixed small blocks, those meeting boundary indices and those meeting exceptional $P_a$ have total rank $o(d)$ by [partition](#23_return/1_columns::lem::partition) and [width](../22_caps/19_width.md#22_caps/19_width::prop::width). For the latter two estimates multiply the number of boundary indices or total exceptional rank by $R_b$, using the common original coordinate basis. Also

   $$
                \|E_h-E_0\|_2\le2\|E_h-\mathscr P(E_h)\|_2 .
   $$

   Indeed the squared norm on the right before the factor four equals $\operatorname{tr}(\mathscr P(E_h)-\mathscr P(E_h)^2)$, which dominates the squared change by rounding. Using [partition](#23_return/1_columns::lem::partition) and summing the squares of errors over mutually orthogonal input blocks, the blocks exceeding the error threshold have rank in total at most

   $$
                  O(R_b d e^{-2\mathcal L_{1.538}+2\mathcal L_{1.53}})=o(d)
   $$

   among the small blocks. Those with $\|CZC\|>1/10$ have total rank at most $10R_b\|Z\|_1=o(d)$, by trace norm duality applied to the direct sum of the individual tests. Finally, summing $\mathbb E d_i(U')^2$ over $i$ for the distribution of $U'$ gives the mean of the squared norms of the two commutators in [shifts](../22_caps/13_measurements.md#22_caps/13_measurements::def::shifts).

   For the first term evaluate on the basis $\overline{U'}\bar f_j$ and sum over both indices, using

   $$
        (L_{U'f_i}-\widehat{U'}L_{f_i}\overline{U'}^*)\overline{U'}\bar f_j
           =(R\widehat{U'}-\widehat{U'} R)(f_i\otimes\bar f_j).
   $$

   The total rank of small blocks removed for this reason is at most $R_b d e^{-2\mathcal L_{1.64}+\mathcal L_{1.55}}=o(d)$.

2. **Small displacement.** By [output](../22_caps/20_phases.md#22_caps/20_phases::def::output) and the approximation to $\pi(p_0)$ we have $\|FV(U-I)\|_2\le2e^{-100W}\sqrt d$, since $\tau e^{100W}=o(e^{-100W})$. Thus on small blocks with $\|CFVC\|>1/10$,

   $$
       \sum_C\operatorname{rank}(C)|u_C-1|^2
         \le 100 R_b\sum_C |u_C-1|^2\|FVC\|_2^2=o(d).
   $$

   On small blocks meeting heavy indices the same left side is bounded by $R_b$ times the sum in [marking](#23_return/1_columns::lem::marking), since $U$ is scalar on the entire block. This is $o(d)$ by

   $$
           R_b\tau^2\left(1+\beta/(l q^3\zeta^2)\right)=o(1)
   $$

   and the tensor commutator estimate. The argument applies to every pair in the one chosen class. The discarded blocks themselves are independent of that pair.

   On blocks of rank $>R_b$ the displacement of $U$ is bounded by $\tau$ in operator norm by the record. On blocks in $I-\Pi$ use the displacement bound of [output](../22_caps/20_phases.md#22_caps/20_phases::def::output) directly. Summing the estimates and replacing $U$ by $\pi(p_0)$ gives the asserted bound.

   For $x$ as in the statement, estimate $(\pi(x)-I)(\pi(p_0)-I)$ by splitting through $J_0$ and its complement. The norm is at most $(2\sqrt\gamma/100+o(1))\sqrt d$, since $\|(I-J_0)(\pi(p_0)-I)\|_2=\|(\pi(p_0)-I)(I-J_0)\|_2$ by unitarity. The reverse product has the same bound.

   Subtraction and local multiplication give $\|\pi([x,p_0])-I\|_2<\sqrt{2\gamma d}$. All products are in $J_{\rm loc}^4$ and the trace gap gives exact commutation. The assertion for $\mathcal D$ already holds by centralizer activity. $\blacksquare$
