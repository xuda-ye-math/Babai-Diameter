---
namespace: 9_commuting/6_phases
imports:
  - 2_stability.md
  - 5_decoding.md
---

# Grouping phases and recording coordinates

Fix the parameters<sup>[scales](2_stability.md#9_commuting/2_stability::def::scales)</sup>, a tensor average<sup>[moments](5_decoding.md#9_commuting/5_decoding::def::moments)</sup> and its cuts<sup>[cuts](5_decoding.md#9_commuting/5_decoding::def::cuts)</sup>. We start with a finite nonempty set $B$ of labels for diagonal unitaries $D_x^0\in\mathcal Y$ in a common basis. Different labels may specify the same matrix. We will make a new choice of basis for each such family, keeping the same tensor average and spectral cuts.

---

<a id="9_commuting/6_phases::lem::partition"></a>`lem::partition` << [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window)

**Lemma (Random partitions of phases).**
Let $S$ be a matrix on at most $d^2$ coordinates with $\|S\|_2\le\Lambda^{O(1)}\sqrt d$. Let $U_x$ be diagonal unitaries on these coordinates, with phases $\phi_p(x)$ for $x$ uniform on a finite set. Suppose $\|[S,U_x]_{\rm add}\|_2\le\epsilon_i\sqrt d$ for every $x$, where $0\le i<10$. There is a partition with the following properties. Identical phase functions are in the same class, and within each class

$$
             \mathbb E_x|\phi_p(x)-\phi_{p'}(x)|^2\le u,
                    \qquad u=\epsilon_{i+1}.
$$

Deleting the entries of $S$ between different classes gives $S_0$ with $\|S-S_0\|_2\le u\sqrt d$.

**Proof.**
Take $\lceil u^{-3}\rceil$ independent test labels. At each test partition the unit circle into equal arcs of length between $u/2$ and $u$ with an independent uniformly random starting angle. Use the lists of arcs as class labels. If the mean squared phase difference exceeds $u$, the probability of a difference greater than $u$ at one test is at least $(u-u^2)/4$. This difference forces separation. The union bound over at most $d^4$ pairs tends to zero since $\log(2d)=O(k)$.

At any fixed test value, the probability that two coordinates are separated by the random arc endpoints is $O(|\phi_p-\phi_{p'}|/u)$, since shorter arc distance is at most a constant times chordal distance. Also

$$
 \sum_{p,p'} |S_{pp'}|^2|\phi_p(x)-\phi_{p'}(x)|
             \le\|S\|_2\|[S,U_x]_{\rm add}\|_2 .
$$

Summing over tests gives $\mathbb E\|S-S_0\|_2^2\le\Lambda^{O(1)}u^{-4}\epsilon_i d=o(u^2d)$ by [scales](2_stability.md#9_commuting/2_stability::def::scales). Markov's inequality now gives a partition satisfying both requirements. $\blacksquare$

---

<a id="9_commuting/6_phases::def::pair_data"></a>`def::pair_data` << [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales), [5_decoding::def::moments](5_decoding.md#9_commuting/5_decoding::def::moments), [5_decoding::def::cuts](5_decoding.md#9_commuting/5_decoding::def::cuts)

**Definition (Coordinate pairs).**
For the family $(D_x^0)_{x\in B}$, consider a subset $B_1\subseteq B$ of size at least $|B|/2$, an orthonormal basis $(e_i)$ and diagonal unitaries $D_x$ in that basis for $x\in B_1$. Write $\chi_i(x)$ for the $i$-th phase. The data include a positive operator $Q_0$ diagonal in this basis and $E_0=\mathbf1_{[t,\infty)}(Q_0)$ at the fixed cut $t$. Require

$$
 \|Q-Q_0\|_2\le\epsilon_2\sqrt d,\qquad
 \|E-E_0\|_2\le\epsilon_3\sqrt d,\qquad
 \|D_x-D_x^0\|_2\le\epsilon_3\sqrt d .
$$

A partition of ordered coordinate pairs is denoted by its classes $C(i,j)$, with $C(i,j)=C(j,i)$. In the same class require

$$
   C(i,j)=C(l,h)
        \ \Longrightarrow\
   \mathbb E_{x\in B_1}|\chi_i(x)\chi_j(x)-\chi_l(x)\chi_h(x)|^2
        \le\epsilon_5 .
$$

An orthogonal projection $P$ on the tensor square must preserve the coordinate subspace of each class, with

$$
 \|P-R\|_2\le 2\epsilon_5\sqrt d,\qquad
 \operatorname{rank}P\le 2\beta_0d,\qquad
 \|[R,D_x^{\otimes2}]_{\rm add}\|_2\le\epsilon_4\sqrt d\quad(x\in B_1).
$$

For $w\in\mathcal H$ put

$$
       L_w z=P(w\otimes z),\qquad L_w^0 z=R(w\otimes z).
$$

We abbreviate $L_{e_i},L_{e_i}^0$ by $L_i,L_i^0$, and put $p_{ij}=L_i e_j$.

---

<a id="9_commuting/6_phases::lem::pair_projection"></a>`lem::pair_projection` << [def::pair_data](#9_commuting/6_phases::def::pair_data), [5_decoding::def::cuts](5_decoding.md#9_commuting/5_decoding::def::cuts), [5_decoding::def::moments](5_decoding.md#9_commuting/5_decoding::def::moments)

**Lemma (A projection respecting phase products).**
The data of [pair_data](#9_commuting/6_phases::def::pair_data) exist for every such family. They satisfy

$$
 \begin{gathered}
   \sum_i L_iL_i^*=P,\qquad
   \sum_i (L_i^0)^*L_i^0\preceq\beta_0 I,\qquad
   \|L_w^0\|_2^2=\langle w,Qw\rangle,\\
   \sum_i\|L_i-L_i^0\|_2^2\le 4\epsilon_5^2d .
 \end{gathered}
$$

**Proof.**
Apply [partition](#9_commuting/6_phases::lem::partition) to $Q$ with $D_x^0$ and $i=1$, using [spectral](5_decoding.md#9_commuting/5_decoding::lem::spectral). Indeed $\|Q\|_2\le\beta_0\sqrt d$. This gives $Q_0$. Diagonalize it within each class and replace each $D_x^0$ on that class by the phase of a fixed original representative times the identity, obtaining $D_x$. We have

$$
                 \mathbb E_{x\in B}\|D_x-D_x^0\|_2^2\le\epsilon_2d.
$$

Removing labels with error greater than $\epsilon_3\sqrt d$ leaves at least $(1-o(1))|B|$ labels by Markov's inequality. Use these as $B_1$.

To compare $E$ and $E_0$, use a spectral basis of $Q$ for rows and a spectral basis of $Q_0$ for columns. For eigenvectors $v,w$ with eigenvalues $\lambda,\mu$ we have

$$
   \langle v,(Q-Q_0)w\rangle=(\lambda-\mu)\langle v,w\rangle.
$$

Only opposite sides of $t$ contribute to $\|E-E_0\|_2^2$. Rows with $|\lambda-t|\le\epsilon_2^{1/2}$ contribute at most their number, and all other entries across the cut use the displayed identity. Thus

$$
       \|E-E_0\|_2^2\le2\Lambda\epsilon_2^{1/2}d+\epsilon_2d
                  \le\epsilon_3^2d.
$$

Next, for a matrix $A$ and unitary $U$, the partial trace gives

$$
       \|R(A\otimes U)\|_2^2
          =\operatorname{tr}(QAA^*)\le\beta_0\|A\|_2^2 .
$$

The analogous inequalities hold for the other tensor factor and for multiplication on the left. Replacing $D_x^0$ by $D_x$ in the commutator with $R$ therefore adds at most $4\sqrt{\beta_0}\epsilon_3\sqrt d$. Together with [spectral](5_decoding.md#9_commuting/5_decoding::lem::spectral) this proves the $\epsilon_4$ estimate.

Apply [partition](#9_commuting/6_phases::lem::partition) to $R$ and the $D_x^{\otimes2}$ on $B_1$ at $i=4$. The two orders of a pair have identical phases. The resulting block compression $R_0$ is a positive contraction with trace $\operatorname{rank}R$ and distance at most $\epsilon_5\sqrt d$ from $R$. Take $P=\mathbf1_{[1/2,\infty)}(R_0)$. This is a nearest orthogonal projection to $R_0$ in Hilbert–Schmidt norm. Indeed the variable term of the squared distance to a projection $P'$ is $\operatorname{tr}((I-2R_0)P')$, minimized in a spectral basis by this choice. Hence $\|P-R\|_2\le2\epsilon_5\sqrt d$ and $\operatorname{rank}P\le2\operatorname{tr}R_0$.

Finally summing over tensor basis vectors gives $\sum_iL_iL_i^*=P^2=P$ and $\sum_i(L_i^0)^*L_i^0=\operatorname{Tr}_1R$. The two other identities follow from the second partial trace and $\sum_i\|L_i-L_i^0\|_2^2=\|P-R\|_2^2$. $\blacksquare$

---

<a id="9_commuting/6_phases::def::groups"></a>`def::groups` << [def::pair_data](#9_commuting/6_phases::def::pair_data), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Definition (Groups of coordinates).**
For the coordinate pair data write

$$
      q_0=\Lambda^{-12},\quad r_0=\lceil\Lambda^{30}\rceil,\quad
      s_0=\lceil\Lambda^{200}\rceil,\qquad \sigma_0=\Lambda^{-1}.
$$

Use $P_I$ for projection onto the coordinate set $I$. We seek a partition of the indices into $B_0,J$ and a collection $\mathcal U$ of disjoint subsets of $J$, each of size at most $r_0$. Write $J_*=\bigcup_{U\in\mathcal U}U$ and $A=\{i\in J_*:E_0 e_i=e_i\}$. We impose the following requirements.

* Each $i\in J$ has $\operatorname{rank}L_i\le s_0$. It has at most $s_0$ neighbors $j\in J$ for which $p_{ij}\ne0$ or $p_{ji}\ne0$, counting itself if applicable.
* For $i,l$ in different members of $\mathcal U$ we have $C(i,j)\ne C(l,j)$ for every $j$, and $C(i,j)\ne C(l,h)$ whenever $j,h\in B_0$.
* Each $U\in\mathcal U$ satisfies

  $$
        \sum_{i\in U}\big(\|L_i-L_i^0\|_2^2+\|(Q-Q_0)e_i\|^2\big)
                                  \le\epsilon_6^2 .
  $$

---

<a id="9_commuting/6_phases::lem::records"></a>`lem::records` << [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [def::pair_data](#9_commuting/6_phases::def::pair_data), [def::groups](#9_commuting/6_phases::def::groups), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Lemma (Few recorded phases).**
There are groups of coordinates as specified and a subset $B_*\subseteq B_1$ such that

$$
 \begin{aligned}
 \log|B_*|&\ge\log|B|-\log 2-d\Lambda^{-8},\\
 \|(D_x-D_y)(E_0-P_A)\|_2&\le\epsilon_7\sqrt d
                              \qquad(x,y\in B_*).
 \end{aligned}
$$

Moreover if $w$ is supported on $U\cap A$ for some $U\in\mathcal U$, then $\|L_w\|_2^2\ge(\sigma_0/2)\|w\|^2$.

**Proof.**
In constructing [pair_projection](#9_commuting/6_phases::lem::pair_projection) one may retain at least $(1-o(1))|B|$ labels. To allow even $|B_1|=|B|/2$ in the definition, we will pay the further small proportional loss from the allowance $d\Lambda^{-8}$. This quantity tends to infinity by the dimension lower bound in [window](2_stability.md#9_commuting/2_stability::as::window).

1. **Choosing indices.** View each class $C$ of pairs as an undirected graph, allowing loops. Call the class large if it contains a matching of at least $r_0$ edges, meaning that the sets of endpoints are disjoint. Let $\mathcal G$ be the union of all large classes.

   There is a set $I$ of at most $4dq_0$ indices containing both endpoints of some edge of each large class. In addition, every vertex with at least $r_0$ neighbors in $\mathcal G$ has a neighbor in $I$ there, and the same assertion holds separately in every class. To see this, choose each vertex independently with probability $q_0$. The respective failure bounds are $e^{-q_0^2 r_0}$ for a matching and $e^{-q_0 r_0}$ for a neighborhood. The union bound over $O(d^3)$ conditions is $o(1)$ because $\log d=O(k)$ and $q_0^2 r_0\ge\Lambda^6$. Markov's inequality controls the size.

   Start $B_0$ with $I$. Add all vertices of degree at least $r_0$ in $\mathcal G$. Also, for each vertex of degree at least $r_0$ in any one class, add its entire neighborhood in that class. Each new coordinate phase has a fixed prediction by a product of at most three phases from $I$ and their inverses, with mean squared error at most $\epsilon_5$ on $B_1$.

   Indeed, in the first case a vertex $i$ has an edge to $j\in I$ in a large class containing an edge $l,h$ with both endpoints in $I$. Use $\chi_l\chi_h\overline{\chi_j}$ to predict $\chi_i$. In the second case a neighbor $i$ and a selected neighbor $l\in I$ of the same vertex $j$ have $C(i,j)=C(l,j)$, so use $\chi_l$. Both estimates are precisely the phase product bound in [pair_data](#9_commuting/6_phases::def::pair_data). Fix one prediction in case of multiple choices.

2. **Removing high ranks and degrees.** On the current complement $J_0$ of $B_0$, each index has fewer than $r_0$ neighbors in $\mathcal G$, including neighbors outside $J_0$. In every other class at most $4r_0^2$ indices from $J_0$ occur. Indeed the endpoints of a maximal matching cover all edges and number at most $2r_0$. Each endpoint has fewer than $r_0$ neighbors or has its entire neighborhood in $B_0$. This bounds the number by $2r_0+2r_0^2$.

   The columns of $L_i$ from one class have images in the corresponding block of $P$. Summing ranks over $i\in J_0$, the large classes cost at most the number of columns involved and every other class costs at most $4r_0^2$ times its projection rank. Hence

   $$
          \sum_{i\in J_0}\operatorname{rank}L_i
                      \le r_0 d+4r_0^2\operatorname{rank}P.
   $$

   The sum of the degrees within $J_0$ under the neighbor rule of [groups](#9_commuting/6_phases::def::groups) is at most $r_0d+16r_0^4\operatorname{rank}P$. Indeed there are at most $\operatorname{rank}P$ classes with nonzero projection, and each of the nonlarge ones has at most $(4r_0^2)^2$ ordered pairs within $J_0$. Since $\operatorname{rank}P\le2\beta_0d$, fewer than $dq_0$ indices have rank or degree greater than $s_0$. Add these indices to $B_0$, recording their phases directly. Call the remaining complement $J$.

3. **Keeping prediction paths short.** On $J$, join $i,l$ when $C(i,j)=C(l,j)$ for some $j$, or when $C(i,j)=C(l,h)$ for some $j,h\in B_0$. In the first case predict $\chi_i/\chi_l$ by one. In the second case use the predictions or direct records for $\chi_h/\chi_j$. On $B_1$ the $L^2$ error of each ratio prediction is at most $3\sqrt{\epsilon_5}$ by the triangle inequality, since every factor has modulus one. Each prediction uses at most six directly recorded phases or their inverses.

   On every component of size greater than $r_0$ choose a maximal set of centers at pairwise graph distances greater than $2r_0$. Balls of radius $r_0$ about them are disjoint and each contains at least $r_0$ vertices, by connectivity. Record the phases at these at most $d/r_0$ centers directly. Every other point in these components has a path of length at most $2r_0$ to a center. Predict its phase by multiplying the ratio predictions along one such path and the phase at the center. The length is at most $12r_0+1$ factors and the $L^2$ error at most $6r_0\sqrt{\epsilon_5}$.

   Of the components of size at most $r_0$, record every index in each component violating the squared error requirement in [groups](#9_commuting/6_phases::def::groups). By [pair_projection](#9_commuting/6_phases::lem::pair_projection) and the bound on $Q-Q_0$ this adds at most

   $$
          r_0(4\epsilon_5^2+\epsilon_2^2)d/\epsilon_6^2\le dq_0
   $$

   direct records. Take the remaining small components for $\mathcal U$. The two separation properties hold because the components were taken in the graph just defined. For $w$ supported on $U\cap A$, Cauchy–Schwarz and the error requirement give

   $$
    \|L_w^0\|_2^2=\langle w,Qw\rangle
                 \ge(\sigma_0-\epsilon_6)\|w\|^2,\qquad
    \|L_w-L_w^0\|_2\le\epsilon_6\|w\| .
   $$

   This proves the asserted lower bound.

4. **Fixing the records.** All predictions outside $J_*$ are now fixed. The expected sum of their squared errors on $B_1$ is $O(dr_0^2\epsilon_5)$. Discard the labels where the sum exceeds $d\epsilon_6^2$. By [scales](2_stability.md#9_commuting/2_stability::def::scales) the discarded fraction is $o(1)$. Partition each of the at most $7dq_0$ directly recorded phases into $O(1/\epsilon_6)$ arcs of length at most $\epsilon_6$ and take a largest common class $B_*$. The logarithm of the record count is $O(dq_0 k)=o(d\Lambda^{-8})$. This gives the size bound including the loss from discarding labels.

   The predictions at any two labels of this class differ by at most $(12r_0+1)\epsilon_6$ at every predicted coordinate. The total Hilbert–Schmidt error of each label relative to its predictions is at most $\epsilon_6\sqrt d$. Hence

   $$
       \|(D_x-D_y)(I-P_{J_*})\|_2
           \le(12r_0+3)\epsilon_6\sqrt d\le\epsilon_7\sqrt d .
   $$

   Since $E_0-P_A$ is supported outside $J_*$, the conclusion follows. $\blacksquare$
