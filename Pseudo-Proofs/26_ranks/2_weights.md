---
namespace: 26_ranks/2_weights
imports:
  - 1_actions.md
  - ../25_comparison/1_weight.md
---

# A potential on matrix algebras

We use one normalization for all subquotients of a fixed space. A decrease in the algebra can then be measured before the subquotients themselves change. All the vector spaces in this calculation are over the same infinite field.

---

<a id="26_ranks/2_weights::def::filtration"></a>`def::filtration` << [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Definition (Three weighted flags).**
Fix an input space $E$ and one of its two sides. On $E$ or an invariant subquotient $F$ use the image algebra $A$ of this side, so $\dim A\le n^2$ by [modules](1_actions.md#26_ranks/1_actions::lem::modules). Put

$$
 \lambda_E=2^{\lfloor\log_2(n^2 e^{-6u}/d_E)\rfloor},\qquad
 g(v)=v+\tfrac1{10}(v+e^{-v}-1).
$$

A weighted flag is given by a basis with real weights. Its spaces at threshold $c$ are spanned by the vectors of weight at least $c$. Two choices giving the same spaces at every threshold define the same weighted flag. A basis adapted to a flag is always given the corresponding weights.

Take nonnegative weights $u_l,s_i,t_j$ on bases of $A,F,F^*$ respectively. In $F\otimes F^*=\operatorname{End}(F)$ require that a nonzero coefficient of the $l$-th matrix at position $(i,j)$ implies $u_l\le s_i+t_j$. Equivalently

$$
      A_{\ge c}\subseteq
            \sum_{a+b\ge c} F_{\ge a}\otimes (F^*)_{\ge b}
                    \qquad(c\in\mathbb R).
$$

Thus the two tensor bases may be chosen independently. Define

$$
 \Psi_E(A;F)=
     \min\left(\sum_i g(s_i)+\sum_j g(t_j)
                       +\frac1{\lambda_E\log 2}\sum_l 2^{-u_l}\right).
$$

We keep $\lambda_E$ unchanged when $F$ is replaced by one of its subquotients. The potential of the zero space is zero.

---

<a id="26_ranks/2_weights::lem::optimum"></a>`lem::optimum` << [def::filtration](#26_ranks/2_weights::def::filtration), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family)

**Lemma (Invariant minimizing flags).**
There is a unique minimizing triple of weighted flags. The two flags on $F,F^*$ are invariant under the group and both sides. The spaces $A_{\ge c}$ are two-sided ideals invariant under $T$. The weights of the matrix flag are at most $6\log_2 n$ for large $n$.

**Proof.**
For fixed bases only the pattern of nonzero coefficients matters, and there are finitely many patterns. On each pattern the constraints are closed. On bounded sublevels $g(v)\ge v$ bounds both tensor weights and the constraint then bounds each matrix weight. The zero weights are feasible, proving attainment.

Any two weighted flags have a common adapted basis as in [flags](1_actions.md#26_ranks/1_actions::lem::flags). For two minimizers take one such basis on each space. The average of the two weight lists in these bases is feasible. All three cost functions are strictly convex, forcing the lists to agree at each position. Hence the flags are unique.

Conjugation by the group and independent left and right multiplication by the chosen side preserve the tensor description and the cost. They therefore preserve the flags. In particular the left multipliers preserve the flag on $F$ and the duals of the right multipliers preserve that on $F^*$. Spanning gives two-sided ideals, and invariance under the other side follows by [modules](1_actions.md#26_ranks/1_actions::lem::modules).

For a positive weight $s_i$ decrease it by a sufficiently small $h>0$. Decrease all $u_l$ with a tight constraint at this row by $h$ as well. Each is at least $s_i$. The modified weights are feasible, and the gain at the row has derivative $g'(s_i)\ge1$. Optimality therefore implies

$$
          1\le(\dim A)2^{-s_i}/\lambda_E.
$$

The column calculation is identical. Since $\lambda_E\ge e^{-6u}/2$, $n>e^{10u}$ and $\dim A\le n^2$, each positive tensor weight is at most $3\log_2 n$. Indeed $2n^2e^{6u}<n^3$ eventually. The matrix bound follows from feasibility. $\blacksquare$

---

<a id="26_ranks/2_weights::lem::mass"></a>`lem::mass` << [def::filtration](#26_ranks/2_weights::def::filtration)

**Lemma (Mass and matrix rank).**
For $B\le A$ define $m_A(B)=\lambda_E^{-1}\sum_{l:b_l\in B}2^{-u_l}$ using a basis $b_l$ adapted simultaneously to $B$ and the minimizing flag. This number is independent of the basis, and

$$
 m_A(A)\le1.1\dim F,\qquad
 m_A(B)\le2.2\operatorname{urk}B,\qquad
 \operatorname{urk}B=\max_{b\in B}\operatorname{rank} b.
$$

**Proof.**
The weights on $B$ are determined with multiplicities by $\dim(B\cap A_{\ge c})$. Increasing all matrix and row weights together by $h$ preserves feasibility. The right derivative is nonnegative and $g'\le1.1$, proving the first bound.

Choose $b\in B$ of maximum rank $r$. Then $B\ker b\subseteq\operatorname{im} b$. Indeed in bases putting $b$ in rank normal form, for each $c\in B$ the coefficient of $z$ in the minor of $b+zc$ extending the identity block by any one row and column is the corresponding lower right entry of $c$. These minors vanish identically since the field is infinite.

Use the basis adapted to $B$, and choose bases for the other two flags adapted also to $\operatorname{im} b$ and $(\ker b)^\circ$ respectively, where the superscript denotes an annihilator. Each nonzero position of a matrix in $B$ uses at least one of these two sets of indices. Raise the weights of the corresponding $2r$ basis vectors and those of the matrix basis vectors in $B$ by $h$. The derivative bound now gives $m_A(B)\le2.2r$. $\blacksquare$

---

<a id="26_ranks/2_weights::def::measured"></a>`def::measured` << [def::filtration](#26_ranks/2_weights::def::filtration), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family)

**Definition (Ranks on overlapping intervals).**
Use the minimizing flags from [optimum](#26_ranks/2_weights::lem::optimum). For integers $j\ge0$ put

$$
 M_j=A_{\ge j}/A_{\ge j+2},\qquad b_j=2^{-j}/\lambda_E,\qquad
 L_A(y)=\sum_{j\ge0} b_j\operatorname{rank}_{M_j}(T_y-I).
$$

Only nonzero layers are used. Their number is $O(1+\log n)$ and each $b_j$ is a power of two in $[n^{-15},n^{15}]$, since $0\le j\le 6\log_2 n$ on these layers and $e^{-6u}/2\le\lambda_E\le n^2$.

---

<a id="26_ranks/2_weights::lem::decrease"></a>`lem::decrease` << [def::measured](#26_ranks/2_weights::def::measured), [def::filtration](#26_ranks/2_weights::def::filtration), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family)

**Lemma (Change of algebra).**
The following estimates hold.

$$
 \sum_j b_j\dim M_j\le7\dim F,\qquad
                      L_A(y)\le16s_A(y).
$$

If $A'\subseteq A$ is a smaller image algebra on $F$, then $\Psi_E(A';F)\le\Psi_E(A;F)$. If also $T_x$ is the identity on $A'$, then

$$
      \Psi_E(A';F)\le\Psi_E(A;F)-\frac{L_A(x)}{6\log 2}.
$$

**Proof.**
An index with weight $z$ occurs at the integers $j\ge0$ with $j\le z<j+2$, of total weight at most $6\cdot 2^{-z}/\lambda_E$. Hence the dimension sum is at most $6m_A(A)$. For $B=(T_y-I)A$ the rank on $M_j$ is at most

$$
           \dim(B\cap A_{\ge j})-\dim(B\cap A_{\ge j+2}).
$$

Thus $L_A(y)\le6m_A(B)$ and [mass](#26_ranks/2_weights::lem::mass) gives both estimates.

For $A'$ use the intersections with the old flag and keep both tensor flags. This saves $(m_A(A)-m_A(A'))/\log 2$. When $T_x$ fixes $A'$ the rank on $M_j$ is at most the codimension of the image of $A'\cap A_{\ge j}$ there. In a basis adapted also to $A'$ the weighted sum of these codimensions is at most $6(m_A(A)-m_A(A'))$. Reoptimizing can only decrease the cost. $\blacksquare$

---

<a id="26_ranks/2_weights::lem::change"></a>`lem::change` << [def::filtration](#26_ranks/2_weights::def::filtration), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family)

**Lemma (Change of space).**
If $G$ is an invariant subspace or quotient of $F$ and $q=\dim F-\dim G$, then

$$
 0\le\Psi_E(A;F)-\Psi_E(A_G;G)
             \ll q\big(1+u+\log(d_E/q)\big).
$$

For $q=0$ the upper bound is understood as zero.

**Proof.**
For a subspace use tensor bases adapted to the subspace and its annihilator, and for a quotient use the kernel and its annihilator. Adapt the matrix basis also to the kernel of $A\to A_G$. These choices can all respect the minimizing flags. The induced matrix entries come from the retained rows and columns with unchanged weights. Omitting the kernel basis vectors therefore gives feasible weights on the image. All discarded costs are nonnegative.

Conversely let $q>0$. From optimal bases on the smaller space extend or lift the two tensor bases to the larger space, giving every added vector weight

$$
          H=\left\lceil\log_2\left(1+\frac{n^2}{q\lambda_E}\right)\right\rceil.
$$

Lift the matrix basis of $A_G$, truncating its weights from above at $H$, and complete it by a basis of the kernel of weight $H$. Every entry outside the retained rectangle uses at least one added position. Kernel matrices vanish in the rectangle, so this is feasible. The increase in matrix cost is at most $n^2 2^{-H}/(\lambda_E\log 2)=O(q)$. The extra rows and columns cost $O(qH)$ and $H=O(1+u+\log(d_E/q))$ by [filtration](#26_ranks/2_weights::def::filtration). $\blacksquare$
