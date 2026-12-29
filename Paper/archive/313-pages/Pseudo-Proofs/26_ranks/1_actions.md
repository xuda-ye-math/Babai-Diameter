---
namespace: 26_ranks/1_actions
imports:
  - ../12_coordinates/1_modules.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/5_perfect.md
---

# Two commuting actions on each space

At each restriction the natural cover stays fixed. We keep both left and right multiplication on the algebras used for measuring a group element. This allows a rank bound on a conjugation action to be returned to the spaces on which the matrices act.

---

<a id="26_ranks/1_actions::def::family"></a>`def::family` << [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Definition (A family of representations).**
Assume $\log n>20a$. Then the selection parameter $u=a+(\log n)/v$ satisfies

$$
     \log K=o(u),\qquad 10u<\log n,\qquad u=O(K^{.5001}).
$$

These estimates follow from $a=K^{.20}$, $v=K^{.4999}$, $\log n\le\log Z_b=o(K)$ and [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size). We keep this same $u$ at all levels. Work with a current action $(\Gamma,Y)$ and the algebraic closure of the defining field. Write $V$ for the natural module of the cover of $P$. Use a finite list of nonzero spaces $E$, with weights $a_E$ that are powers of two with integer exponents. The group may permute its selected factors. Each space has dimension $d_E\le n^2$ and carries three representations

$$
 R_E:\widehat\Gamma\to\mathrm{GL}(E),\qquad
 \theta_{E,s}:\widehat P_\Gamma\to\mathrm{GL}(E)\quad(s=1,2).
$$

Often we omit $E$ in subscripts. The requirements are as follows.

* The kernel of the natural cover acts by scalars in $R$. The two $\theta_s$ commute elementwise, and $R(g)=\theta_1(g)\theta_2(g)$ for $g\in\widehat P_\Gamma$.
* For $\widehat y\in\widehat\Gamma$ and $g\in\widehat P_\Gamma$ we have
  $R(\widehat y)\theta_s(g)R(\widehat y)^{-1}=\theta_s(g^{\widehat y})$.
* For each $E,s$ separately the action $\theta_s$ is trivial or its module is a subquotient of a direct sum of copies of $V$, or of a direct sum of copies of $V^*$, restricted to $\widehat P_\Gamma$.

Write $A_s$ for the linear span of $\theta_s(\widehat P_\Gamma)$ in $\operatorname{End}(E)$, a unital algebra. On it use the conjugation action $T_y=\operatorname{Ad}_{R(\widehat y)}$ for $y\in\Gamma$. It is independent of the lift. For any such algebra and any invariant subquotient $F$ of $E$ write

$$
 s_{A}(y)=\max_{b\in A}\operatorname{rank}(T_y b-b),\qquad
                    A_F=\operatorname{im}(A\to\operatorname{End}(F)).
$$

When using $s_{A_F}$ we require invariance under the group and $A$. Unsubscripted ranks on a space of matrices refer to the rank of a matrix on its underlying space. The rank of a linear operator on the matrix space itself will carry that space as subscript.

---

<a id="26_ranks/1_actions::def::entry"></a>`def::entry` << [def::family](#26_ranks/1_actions::def::family), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action)

**Definition (Input at a rank level).**
For $0\le j\le J_*$ an input at level $j$ consists of a current action and a family with

$$
       a_E\ge n^{-15j},\qquad \sum_E a_E d_E\le n,\qquad
       \sum_{E,s}a_E s_{A_s}(y)\le\rho_j\qquad(y\in\Gamma).
$$

We use the rank condition on the whole group. At level zero the natural module of the parent with weight one works, with the first action the natural restriction and the other trivial. Restricting to a subgroup with its own perfect subgroup preserves the conditions at the same level by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal), since the two algebras shrink.

---

<a id="26_ranks/1_actions::lem::modules"></a>`lem::modules` << [def::family](#26_ranks/1_actions::def::family), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action)

**Lemma (Inheritance on subquotients).**
For each side of each space we have $\dim A_s\le n^2$. Every nontrivial simple constituent for $\theta_s$ has dimension at least $n e^{-u}$. The family requirements persist under restriction of groups, duality and passage to subquotients invariant under all three actions. A flag invariant under $R$ and one side is invariant under both.

On the space $A_s$, with group action $T_y$, the independent actions

$$
        b\mapsto\theta_s(g)b,\qquad b\mapsto b\theta_s(g)^{-1}
                      \qquad (g\in\widehat P_\Gamma)
$$

again satisfy the family requirements. This also holds on each invariant quotient of two invariant two-sided ideals.

**Proof.**
For copies of $V$ the group algebra acts through its image on $V$ alone, of dimension at most $n^2$. Its kernel still acts as zero on subquotients. The same is true for $V^*$ and the trivial representation.

On a simple constituent of $V$ or $V^*$ the soluble kernel is scalar by [scalar_kernel](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::scalar_kernel) and [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). If the constituent is nontrivial, perfectness excludes a scalar action.

A nontrivial tensor factor therefore gives a projective module for a selected simple group. Its dimension is at least $n_i$ by [projective_degree](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::projective_degree), since the constituent has dimension at most $n\le X$. Here $n_i\ge ne^{-u}$ by [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size). These descriptions persist for the smaller perfect group, by restriction of the subquotient description and a new application of the same argument.

For an invariant flag use $\theta_2(g)=\theta_1(g)^{-1}R(g)$, and likewise with the two sides interchanged. Duality preserves all conditions, interchanging $V$ and $V^*$ in the subquotient condition.

On $A_s$ the two indicated actions have product $T_g$ because the other side centralizes $A_s$. They are equivariant by the corresponding identity for $\theta_s$. For the left action, the matrix space embeds in $d_E$ copies of the $\theta_s$-module. For the right action use $d_E$ copies of its dual. The scalar kernel acts trivially by conjugation. If $F$ is already an invariant subquotient of $E$, this argument applies to $A_{s,F}$ by replacing $E$ by $F$. It also applies to the ideal quotients by taking subquotients again. $\blacksquare$

---

<a id="26_ranks/1_actions::lem::flags"></a>`lem::flags` << [def::family](#26_ranks/1_actions::def::family)

**Lemma (Combining two flags).**
On a space $E$ let $F_i$ and $G_j$ be increasing flags from zero to $E$ of lengths $l,m$, invariant under the three actions. There is a flag of length at most $l+m$ invariant under the same actions such that the following hold.

1. For every endomorphism preserving both flags, the sum of ranks on the new layers is at most the sum on the layers of either original flag.
2. The same comparison holds for the sum of $s_{A_H}(y)$ over the layers $H$, for either side. It also holds for the corresponding image algebras of any further subgroup containing $y$.

**Proof.**

1. **The new layers.** Set $F_0=G_0=0$ and $H_k=\sum_{i+j\le k} F_i\cap G_j$. There are natural isomorphisms

   $$
    H_k/H_{k-1}\simeq
    \bigoplus_{i+j=k,\ i,j\ge1}
    \frac{F_i\cap G_j}{(F_{i-1}\cap G_j)+(F_i\cap G_{j-1})}.
   $$

   Indeed choose complements to the denominators inside their numerators. Their bases together give a common adapted basis. This follows by induction on $i+j$, using $(F_{i-1}\cap G_j)\cap(F_i\cap G_{j-1})=F_{i-1}\cap G_{j-1}$. The direct sum map given by addition is independent of these choices and respects all operators preserving both flags. For fixed $i$ the summands over $j$ are the successive quotients of the induced flag on $F_i/F_{i-1}$. Ranks on the quotients add to at most the original rank by block triangularity. Reversing the roles gives the other inequality.

2. **The maxima.** Apply part 1 to $T_y b-b$. For every finite set of layers the greatest possible ranks on them are attained by the same $b$ in the given algebra. Indeed choose one nonvanishing maximal minor for each positive rank, viewed as a polynomial on the algebra. Their product is nonzero and the field is infinite. This applies also to a smaller algebra normalized by $y$. Taking the maxima gives part 2. $\blacksquare$

---

<a id="26_ranks/1_actions::lem::equality"></a>`lem::equality` << [def::family](#26_ranks/1_actions::def::family), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight)

**Lemma (Action at small displacement).**
In a current action, for $y,y'\in\Gamma$ of parent displacements at most $DX^{-7\mathscr R}/2$ and with $\alpha_\Gamma(y)=\alpha_\Gamma(y')$, the operators $T_y,T_{y'}$ agree on each current algebra and all its invariant quotients. If $x\in\Gamma$ centralizes $\widehat P_{H}$ by conjugation of lifts, where $H\le\Gamma$, then $T_x$ fixes the image algebras for the two sides of $H$ pointwise.

**Proof.**
By symmetry and subadditivity $\ell_P(y^{-1}y')\le DX^{-7\mathscr R}$. The difference $y^{-1}y'$ centralizes $\widehat P_\Gamma$ on lifting by [kernel](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::kernel). Apply the equivariance in [family](#26_ranks/1_actions::def::family) on each spanning set. The second assertion follows identically from equivariance, using [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal) to restrict the actions. $\blacksquare$
