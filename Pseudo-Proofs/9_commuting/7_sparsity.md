---
namespace: 9_commuting/7_sparsity
imports:
  - ../1_foundations/1_notation.md
  - 2_stability.md
  - 5_decoding.md
  - 6_phases.md
---

# Sparse columns in two different bases

The first lemma uses only Hilbert–Schmidt distance<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>. After it we work with coordinate pairs<sup>[pair_data](6_phases.md#9_commuting/6_phases::def::pair_data)</sup> and the groups of coordinates<sup>[groups](6_phases.md#9_commuting/6_phases::def::groups)</sup>. The argument will use one family of pairs for the input basis and a second one for the output basis.

---

<a id="9_commuting/7_sparsity::lem::original_columns"></a>`lem::original_columns` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Approximation by original columns).**
If a matrix $V$ is within Hilbert–Schmidt distance $\delta$ of a matrix of rank at most $l$, the span $W$ of at most $l$ original columns satisfies

$$
                         \|(I-P_W)V\|_2^2\le(l+1)\delta^2
$$

for some such choice of columns, where $P_W$ denotes orthogonal projection onto $W$.

**Proof.**
If $\operatorname{rank}V\le l$, take a column basis. Otherwise let $\lambda_1\ge\lambda_2\ge\cdots$ be the eigenvalues of $V^*V$ and $e_j$ their elementary symmetric functions, including $e_0=1$. To each set $I$ of $l$ columns assign weight $\det(V_I^*V_I)$. Their sum is $e_l>0$ by the expansion of $\det(I+tV^*V)$ into principal minors.

The weight times the squared residual from the span of the chosen columns is the sum over the remaining columns of the Gram determinants obtained by adjoining one column. Indeed, subtract its projection onto the chosen span before evaluating the determinant. For weight zero both sides vanish. Each set of $l+1$ columns arises $l+1$ times, so the weighted average squared residual is

$$
        (l+1)e_{l+1}/e_l\le (l+1)\sum_{i>l}\lambda_i
                             \le (l+1)\delta^2 .
$$

The first inequality holds because every product of $l+1$ eigenvalues includes an index greater than $l$. For the second, the projection onto the range of the approximating matrix has trace against $VV^*$ at most $\sum_{i\le l}\lambda_i$, by taking its diagonal in a spectral basis. The residual from this range is at most $\delta$. A choice at most the average gives the claim. $\blacksquare$

---

<a id="9_commuting/7_sparsity::lem::sparse_vector"></a>`lem::sparse_vector` << [6_phases::def::pair_data](6_phases.md#9_commuting/6_phases::def::pair_data), [6_phases::def::groups](6_phases.md#9_commuting/6_phases::def::groups), [5_decoding::def::cuts](5_decoding.md#9_commuting/5_decoding::def::cuts), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Lemma (Concentration on few groups of coordinates).**
Use the choices of [records](6_phases.md#9_commuting/6_phases::lem::records). Suppose $w$ is supported on $A$ and $L_w$ has Hilbert–Schmidt distance at most $\delta$ from a matrix of rank at most $l=2s_0$. With $w_U=P_Uw$, there are at most $(16l^2s_0+64\beta_0 l)/\sigma_0$ exceptional members $U$ of $\mathcal U$, such that

$$
                 \sum_{U\ {\rm not\ exceptional}}\|w_U\|^2
                              \le 4(l+2)\delta^2/\sigma_0 .
$$

**Proof.**

1. **Columns indexed by $B_0$.** Right multiply the approximating matrix by $P_{B_0}$ and take the range $Z$ of its adjoint. Then $Z\subseteq\operatorname{im}P_{B_0}$, $\dim Z\le l$ and $\|L_wP_{B_0}(I-P_Z)\|_2\le\delta$. For different $U$, the sets of classes $C(i,j)$ with $i\in U$, $j\in B_0$ are disjoint. Since $P$ preserves each class, the ranges of $L_{w_U}P_{B_0}$ are mutually orthogonal. Hence

   $$
          \sum_U\|L_{w_U}P_{B_0}(I-P_Z)\|_2^2\le\delta^2.
   $$

   Write $c_U=\sum_{i\in U}\|L_i^0P_Z\|_2^2$. By [pair_projection](6_phases.md#9_commuting/6_phases::lem::pair_projection), $\sum_U c_U\le \beta_0 l$. The squared error condition on $U$ and Cauchy–Schwarz give

   $$
         \|L_{w_U}P_Z\|_2\le(\sqrt{c_U}+\epsilon_6)\|w_U\|.
   $$

   For $c_U\le\sigma_0/64$ the square is at most $(\sigma_0/16)\|w_U\|^2$.

2. **Columns indexed by $J$.** Apply [original_columns](#9_commuting/7_sparsity::lem::original_columns) to $L_wP_J$. Each selected nonzero column has the form

   $$
                 L_w e_j=\sum_{i\in A} w_i p_{ij}\qquad(j\in J),
   $$

   where $w_i$ denotes the $i$-th scalar coordinate. It is supported on at most $s_0$ classes by the degree bound on $J$. Let $\Pi_C$ denote coordinate projection onto class $C$ in the tensor square. Enlarge the selected column span $W$ to

   $$
                  W'=\bigoplus_C \Pi_C W,\qquad \dim W'\le l^2s_0 .
   $$

   Indeed at most $ls_0$ classes occur, each contributing dimension at most $l$. For each fixed $j\in J$ the class supports of $L_{w_U}e_j$ for different $U$ are disjoint. Now $P_{W'}$ preserves every class, so

   $$
      \sum_U\|(I-P_{W'})L_{w_U}P_J\|_2^2
        =\|(I-P_{W'})L_wP_J\|_2^2\le(l+1)\delta^2.
   $$

   Put $b_U=\sum_{i\in U}\|P_{W'}L_i\|_2^2$. By $\sum_iL_iL_i^*=P$ we have $\sum_U b_U\le l^2s_0$, and Cauchy–Schwarz gives

   $$
                 \|P_{W'}L_{w_U}P_J\|_2^2\le b_U\|w_U\|^2 .
   $$

3. **Combining the two sets of columns.** Declare $U$ exceptional if $b_U>\sigma_0/16$ or $c_U>\sigma_0/64$. The two sums give the asserted count. For each remaining $U$, split the squared norm of $L_{w_U}$ over $B_0,J$. In the former part split the domain into $Z$ and its orthogonal complement inside the coordinate space, and in the latter split the range using $P_{W'}$. The estimates above and the lower bound of [records](6_phases.md#9_commuting/6_phases::lem::records) imply

   $$
      (\sigma_0/2-\sigma_0/8)
             \sum_{U\ {\rm not\ exceptional}}\|w_U\|^2
                                      \le(l+2)\delta^2 .
   $$

   This gives the required bound. $\blacksquare$

---

<a id="9_commuting/7_sparsity::lem::two_bases"></a>`lem::two_bases` << [6_phases::def::pair_data](6_phases.md#9_commuting/6_phases::def::pair_data), [6_phases::def::groups](6_phases.md#9_commuting/6_phases::def::groups), [5_decoding::def::moments](5_decoding.md#9_commuting/5_decoding::def::moments), [5_decoding::def::cuts](5_decoding.md#9_commuting/5_decoding::def::cuts), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Lemma (Sparse phase differences between bases).**
Apply [pair_projection](6_phases.md#9_commuting/6_phases::lem::pair_projection) and [records](6_phases.md#9_commuting/6_phases::lem::records) independently to two families, using the same tensor average and cuts. Give the output data primes and leave the input data unprimed. For every $x,y\in B_*'$ and $Y\in\mathcal Y$, the matrix

$$
                          V=(D'_x-D'_y)Y P_A
$$

from the input basis to the output basis is within $\epsilon\sqrt d$ in Hilbert–Schmidt norm of a matrix with at most $\exp(k^{0.1035})$ entries per column. One may simply retain selected entries of $V$ and zero the rest.

**Proof.**
For $U=D'_xY$ or $D'_yY$, we have

$$
         \|P' U^{\otimes2}-U^{\otimes2}P\|_2\le\epsilon_6\sqrt d .
$$

Indeed the two projections are each within $2\epsilon_5\sqrt d$ of $R$ and the commutators of $R$ with the two tensor factors of this product are bounded by [pair_data](6_phases.md#9_commuting/6_phases::def::pair_data) and [spectral](5_decoding.md#9_commuting/5_decoding::lem::spectral). Evaluating on the tensor basis $e_i\otimes U^*e_j$ gives

$$
        \sum_i\|L'_{Ue_i}-U^{\otimes2}L_iU^*\|_2^2
              \le\epsilon_6^2d.
$$

For $i\in A$ the rank of $L_i$ is at most $s_0$. Taking the difference of the two formulas gives approximations to $L'_{Ve_i}$ by maps of rank at most $2s_0$, with sum of squared errors at most $4\epsilon_6^2d$.

For the output restriction put $N=(I-P_{A'})V$. Since $P_A\preceq E_0$, the two bounds on the distances of $E_0,E_0'$ to $E$ and the commutator estimate for $E$ yield

$$
 \|(I-E'_0)YP_A\|_2\le3\epsilon_3\sqrt d .
$$

The output diagonal matrices commute with $E'_0$. On $E'_0-P_{A'}$ use their phase difference bound from [records](6_phases.md#9_commuting/6_phases::lem::records). Thus $\|N\|_2\le2\epsilon_7\sqrt d$ and $\|N\|\le2$. To estimate the additional error we use the partial trace of $R$, for which an operator bound is available. Namely

$$
 \begin{aligned}
 \left(\sum_{i\in A}\|L'_{Ne_i}\|_2^2\right)^{1/2}
      &=\|P'(N\otimes I)\|_2\\
      &\le\sqrt{\beta_0}\|N\|_2+\|P'-R\|_2\|N\|
         \le\epsilon_8\sqrt d .
 \end{aligned}
$$

Consequently for $w_i=P_{A'}Ve_i$, the distances $\delta_i$ of $L'_{w_i}$ to rank at most $2s_0$ satisfy $\sum_{i\in A}\delta_i^2\le\epsilon_9^2d$. Apply [sparse_vector](#9_commuting/7_sparsity::lem::sparse_vector) in the output data to each $w_i$. Retain only entries in its exceptional groups. With $l=2s_0$ the number per column is at most

$$
      r_0(16l^2s_0+64\beta_0 l)/\sigma_0
                 =\Lambda^{O(1)}\le\exp(k^{0.1035}).
$$

The total error, including $N$, is at most

$$
 \left(2\epsilon_7+2\sqrt{(l+2)/\sigma_0}\,\epsilon_9\right)\sqrt d
            \le\epsilon\sqrt d
$$

by [scales](2_stability.md#9_commuting/2_stability::def::scales). The retained entries are entries of $V$, as asserted. $\blacksquare$
