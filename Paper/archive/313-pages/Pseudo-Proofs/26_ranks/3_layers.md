---
namespace: 26_ranks/3_layers
imports:
  - 1_actions.md
  - 2_weights.md
  - ../24_flags/1_data.md
  - ../25_comparison/1_weight.md
---

# From the matrix algebra to its module

We recover ranks on a short flag of the space on which the algebra acts. Intervals of width two in the matrix filtration are needed even though the module itself is divided into intervals of width one.

---

<a id="26_ranks/3_layers::lem::multiplication"></a>`lem::multiplication` << [26_ranks/2_weights::def::filtration](2_weights.md#26_ranks/2_weights::def::filtration), [26_ranks/2_weights::def::measured](2_weights.md#26_ranks/2_weights::def::measured), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family)

**Lemma (A one-sided comparison).**
For $Z\in A$ write $Z_L$ and $Z_R$ for left and right multiplication by $Z$. On the minimizing flags,

$$
 \begin{aligned}
  \sum_{h\ge1} \operatorname{rank}_{F_{\ge h}/F_{\ge h+1}} Z
        &\le\sum_{j\ge0} b_j\operatorname{rank}_{M_j} Z_L,\\
  \sum_{h\ge1} \operatorname{rank}_{(F^*)_{\ge h}/(F^*)_{\ge h+1}} Z^*
        &\le\sum_{j\ge0} b_j\operatorname{rank}_{M_j} Z_R .
 \end{aligned}
$$

All indices are integers, and $Z^*$ denotes the dual endomorphism.

**Proof.**
The indicated maps preserve the flags by [optimum](2_weights.md#26_ranks/2_weights::lem::optimum). In each row layer $[h,h+1)$ with $h\ge1$ take a basis adapted to the finer flag and to the kernel of $Z$ on this layer. Mark the row vectors outside the kernel. Thus the number of marked vectors is the left side of the first inequality.

On the matrix layer $[j,j+1)$ use a basis adapted to the finer flag and to

$$
   \operatorname{im}\left(
    \{b\in A_{\ge j}:Zb\in A_{\ge j+2}\}
                           \to A_{\ge j}/A_{\ge j+1}\right).
$$

For the vectors in this image use lifts $b_l$ with $Zb_l\in A_{\ge j+2}$. Such a lift retains its weight in $[j,j+1)$ since lifts differ in $A_{\ge j+1}$. Call the other vectors of this layer exceptional. Their number is at most $\operatorname{rank}_{M_j} Z_L$.

Consider a nonzero coefficient of $b_l$ in a marked row $i$ and column $c$ at which $u_l=s_i+t_c$. Every nonzero entry in that column has row weight at least $s_i$ by feasibility. For $h=\lfloor s_i\rfloor$ its projection to the row layer $[h,h+1)$ is outside the kernel of $Z$, since its coordinate at the marked row is nonzero. Thus $Zb_l$ has in this column a nonzero entry with row and column weights summing to less than

$$
                   h+1+t_c\le u_l+1<j+2,\qquad j=\lfloor u_l\rfloor.
$$

Thus $Zb_l\notin A_{\ge j+2}$ and $b_l$ is exceptional.

Decrease all marked row weights and all positive exceptional matrix weights by the same sufficiently small amount. All tight constraints on a marked row are covered, since there $u_l\ge1$. The remaining strict constraints have positive slack. The row cost saved per unit decrease is at least one per mark. The matrix cost derivative per exceptional vector is at most $b_j$ on its layer. Optimality gives the first inequality. Interchange the two tensor factors to obtain the second. $\blacksquare$

---

<a id="26_ranks/3_layers::lem::layers"></a>`lem::layers` << [26_ranks/2_weights::def::filtration](2_weights.md#26_ranks/2_weights::def::filtration), [26_ranks/2_weights::def::measured](2_weights.md#26_ranks/2_weights::def::measured), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Lemma (A flag of length proportional to $u$).**
There is a flag on $F$ of length $O(u)$ invariant under the group and both sides such that, over its layers $G$,

$$
                \sum_G s_{A_G}(y)
                      \le4L_A(y)+4d_E e^{-7u}\qquad(y\in\Gamma).
$$

**Proof.**

1. **A trivial middle action.** Let $W=F_{\ge1}$ and $U=((F^*)_{\ge1})^\circ$ for the minimizing flags. Consider

   $$
                      0\le W\le W+U\le F .
   $$

   All spaces are invariant by [optimum](2_weights.md#26_ranks/2_weights::lem::optimum). Every matrix in $A_{\ge2}$ sends $U$ into $W$. Thus on $(W+U)/W$ the image algebra has dimension at most the number of matrix weights below two, which is at most

   $$
                4\lambda_E m_A(A)\le4.4\lambda_E\dim F
                   \le4.4n^2 e^{-6u}<(ne^{-u})^2
   $$

   by [mass](2_weights.md#26_ranks/2_weights::lem::mass). A nontrivial simple constituent would have dimension at least $ne^{-u}$ by [modules](1_actions.md#26_ranks/1_actions::lem::modules). The algebra would map onto its full matrix algebra by the irreducible matrix algebra theorem over the algebraic closure, as proved in [trace_test](../24_flags/1_data.md#24_flags/1_data::lem::trace_test). Hence all constituents are trivial. The side acts through a unitriangular group and is perfect, so it acts trivially. All matrices in the image are scalar, giving zero contribution to $s$.

2. **Ends.** Refine $W$ by its integer thresholds and the last quotient using the dual of the intersection flag on $(W+U)^\circ\le(F^*)_{\ge1}$. For $a\in A$ put $Z=a-T_y a$. For $b\in A$,

   $$
      \begin{aligned}
       Zb&=(I-T_y)(ab)+(T_y a)(T_y b-b),\\
       bZ&=(I-T_y)(ba)+(T_y b-b)(T_y a).
      \end{aligned}
   $$

   Multiplication descends to every $M_j$ because its defining spaces are ideals. Each of $Z_L,Z_R$ therefore has rank at most $2\operatorname{rank}_{M_j}(T_y-I)$ there. Apply [multiplication](#26_ranks/3_layers::lem::multiplication) to the two ends, where restriction to the dual intersection flag can only reduce the ranks. Use the simultaneous choice of a maximizing $a$ in [flags](1_actions.md#26_ranks/1_actions::lem::flags) to get the bound $4L_A(y)$ before shortening.

3. **Shortening.** Set $h_*=\lceil20u\rceil$. Decrease all row weights at least $h_*$ by a common sufficiently small amount, and decrease all matrix weights at least $h_*$ by the same amount. This is feasible since tight constraints at those rows involve only such matrix weights. The derivative at the optimum gives

   $$
         \dim F_{\ge h_*}\le n^2 2^{-h_*}/\lambda_E
                              \le 2d_E e^{-7u}.
   $$

   Here $20\log 2-6>7$. The same holds for the column flag. On each end keep the part at and above $h_*$ as one layer. Its dimension bounds its new contribution, giving the stated inequality and length. $\blacksquare$
