---
namespace: 12_coordinates/3_adjoint
imports:
  - ../1_foundations/3_classical.md
  - ../10_rank/5_compression.md
  - 1_modules.md
  - 2_sections.md
---

# A sum of adjoint ranks

The action on a matrix algebra avoids choosing a best scalar separately at each multiplication. The additional factor $n_i$ in the sum turns shorter flags into a strict saving.

---

<a id="12_coordinates/3_adjoint::def::cost"></a>`def::cost` << [12_coordinates/2_sections::def::selected](2_sections.md#12_coordinates/2_sections::def::selected), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Definition (Weighted adjoint rank).**
For a projective transformation $x$ on a vector space $V$ of dimension $a$, put

$$
 a_V(x)=\operatorname{rank}(\operatorname{Ad}_x-I)
   \quad\text{on }\operatorname{End} V,\qquad
 \operatorname{Ad}_x Z=X_1 Z X_1^{-1}
$$

using any linear lift $X_1$. For a stable subgroup<sup>[selected](2_sections.md#12_coordinates/2_sections::def::selected)</sup> with selected natural modules $V_i$ write

$$
       N=\sum_i n_i^3,\qquad
       \ell(y)=\sum_i n_i a_{V_i}(y_i)\quad (y\in A_0).
$$

On group elements with inner selected actions we abbreviate $\ell(\alpha(g))$ to $\ell(g)$. Primes indicate the corresponding functions after restriction to a subgroup.

---

<a id="12_coordinates/3_adjoint::lem::rank_bounds"></a>`lem::rank_bounds` << [def::cost](#12_coordinates/3_adjoint::def::cost), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Lemma (Comparison with support).**
For $\dim V=a$ we have $a p(x)\le a_V(x)\le 2a p(x)$, using the same definition of support on any projective space. The function $a_V$ is subadditive under multiplication and invariant under inversion, duality and Frobenius twists. In particular $0\le\ell\le N$.

**Proof.**
Over the algebraic closure let $d_{\lambda,j}$ count the Jordan blocks of eigenvalue $\lambda$ and size at least $j$. Intertwiners from a block of size $u$ to a block of size $v$ have dimension zero between different eigenvalues and $\min(u,v)$ between equal ones, by the cyclic module description. Hence

$$
          a_V(x)=a^2-\sum_{\lambda,j}d_{\lambda,j}^2 .
$$

The entries sum to $a$ and their maximum is $a-p(x)$. Bound the sum of squares above by $a(a-p(x))$ and below by $(a-p(x))^2$. The listed transformations preserve the block sizes up to relabeling. Subadditivity follows by expanding $AB-I=(A-I)B+B-I$. $\blacksquare$

---

<a id="12_coordinates/3_adjoint::lem::allocate"></a>`lem::allocate` << [def::cost](#12_coordinates/3_adjoint::def::cost), [12_coordinates/2_sections::def::selected](2_sections.md#12_coordinates/2_sections::def::selected)

**Lemma (Assignment to invariant subquotients).**
Let $\Gamma'\le\Gamma$ be stable groups with $\alpha(\Gamma')\le A_0$. On each old natural space, allowing extension of scalars to the algebraic closure, use any flag invariant under the lifts of $\alpha(\Gamma')$, with successive quotients denoted by $E$. One can assign each new selected factor to one $E$ so that for every $y\in\Gamma'$ with $\alpha'(y)\in A'_0$,

$$
 \sum_{j\mapsto E} n'_j\le\dim E,\qquad
 \sum_{j\mapsto E}a_{V'_j}(\alpha'_j(y))\le a_E(y).
$$

Here $a_E(y)$ refers to the action of an old lift. In particular $N'\le N$ and $\ell'(y)\le\ell(y)$.

**Proof.**
Take the finite central extension of $\Gamma'$ obtained by adjoining the full linear lifts in the old natural covers, using the fiber product over $\Gamma'$. In it take the preimage of the new selected product under $q_{\Gamma'}$ and then the last stable derived subgroup $J$. This is normal and perfect with soluble kernel over $A'_0$. Using the preimage under the radical quotient is important, since the kernel of the action on the selected factors may contain other simple factors.

Extend scalars to an algebraic closure, which preserves all ranks and dimensions. On each $E$ take the ascending socle series for $J$, obtained by taking the sum of all simple submodules in each successive quotient. This series is invariant under the extension of $\Gamma'$. In a semisimple layer, [scalar_kernel](1_modules.md#12_coordinates/1_modules::lem::scalar_kernel) and [natural](2_sections.md#12_coordinates/2_sections::lem::natural) describe the nontrivial simple types as the individual new natural modules up to duality and Frobenius twist. The tensor product of two nontrivial types would have dimension greater than $n$.

Each $j$ occurs somewhere. Otherwise the stable derived group above that single factor would be trivial on all composition factors by perfectness, hence unitriangular and perfect on every old space. Its image would then lie in the old kernel, contrary to [factor_through](2_sections.md#12_coordinates/2_sections::lem::factor_through). Assign one occurrence per $j$. This proves the dimension bound independently of $y$.

Lift $y$ and choose $u\in J$ giving the same inner actions on $A'_0$. Conjugation by $u^{-1}y$ induces the identity on this product. On every simple representation of $J$ occurring in the layer the transformed matrices therefore differ from the originals only by scalars. These scalars give a character of $J$, necessarily trivial.

Thus $u^{-1}y$ preserves the isotypic components and acts on each through its multiplicity space. On a component of type $M$ the action of $y$ is $R_M(u)\otimes D$ for an invertible multiplicity matrix $D$. Triangularizing $D$ gives a flag, possibly depending on $y$, with the required projective action on each copy of $M$.

For any operator preserving a flag the conjugation action on the endomorphisms preserving the flag has a quotient given by the direct sum of the endomorphism spaces of the layers. Rank after subtracting the identity cannot increase on passing to a subquotient. This proves the rank assertion by retaining the chosen copies and applying [rank_bounds](#12_coordinates/3_adjoint::lem::rank_bounds). The same argument on the original flag gives $\sum_{E\text{ in }V_i}a_E(y)\le a_{V_i}(y)$. Since $n'_j\le n_i$ for each assignment to $V_i$, weighting and summing gives the two conclusions. $\blacksquare$

---

<a id="12_coordinates/3_adjoint::lem::pivots"></a>`lem::pivots`

**Lemma (Common pivots).**
Let $A,B$ be commuting invertible linear operators on $E$. Put $C=A-I$, and let $F=\ker C/(\ker C\cap\operatorname{im}C)$. Then

$$
 2\operatorname{rank}((B-I)|_F)
    \le \operatorname{rank}(B-I)+\operatorname{rank}(AB-I)
                   -\operatorname{rank}(A-I).
$$

**Proof.**
Write $D=B-I$. The difference between $AB-I$ and $D$ is $CB$, with kernel $\ker C$ and image $\operatorname{im} C$. Use separate bases for source and target, putting $\ker C$ last and $\operatorname{im} C$ first. The matrices share their lower rows and right columns. Their common lower right rectangle has rank $t=\operatorname{rank}((B-I)|_F)$, because $B$ preserves the kernel and image.

With common row and column operations use $t$ pivots in that rectangle, clearing all other entries of the pivot rows and columns. These operations leave the difference unchanged since its pivot rows and columns vanish. Removing those rows and columns subtracts $t$ from each rank. The remaining difference has rank $\operatorname{rank} C$, proving the bound. $\blacksquare$

---

<a id="12_coordinates/3_adjoint::lem::drop"></a>`lem::drop` << [def::cost](#12_coordinates/3_adjoint::def::cost), [12_coordinates/2_sections::def::selected](2_sections.md#12_coordinates/2_sections::def::selected)

**Lemma (Strict saving inside a centralizer).**
Suppose $\Gamma'\le\Gamma$ are stable with $\alpha(\Gamma')\le A_0$. Let $x\in A_0$ and suppose in every old coordinate the linear lifts of the new group commute with a fixed linear lift of $x_i$. For $y\in\Gamma'$ with $\alpha'(y)\in A'_0$,

$$
 \ell'(y)\le
 \frac{\ell(\alpha(y))+\ell(x\alpha(y))}{2}-\frac{\ell(x)}{64}.
$$

**Proof.**
Work on one old space $V$ of dimension $a$, with lifts $X_1,Y_1$ of $x_i,\alpha_i(y)$ and $s=p(x_i)$. Use [allocate](#12_coordinates/3_adjoint::lem::allocate) simultaneously on the following flags.

If $s\ge a/32$, filter each generalized eigenspace of $X_1$ by kernels of powers as in [central_dimension](1_modules.md#12_coordinates/1_modules::lem::central_dimension). Each layer has dimension at most $a-s$ and $X_1$ is scalar there. Thus the new terms assigned to this space sum to at most

$$
 (a-s)\min\{a_V(Y_1),a_V(X_1Y_1)\}
 \le \frac a2\big(a_V(Y_1)+a_V(X_1Y_1)\big)-\frac a{64}a_V(X_1).
$$

Here subadditivity gives $a_V(X_1)\le a_V(Y_1)+a_V(X_1Y_1)$.

If $s<a/32$, make the principal eigenvalue one by rescaling and put $C=X_1-I$. Take the invariant flag

$$
     0\le \ker C\cap\operatorname{im}C\le\ker C\le V
$$

with middle quotient $E$. Put $A=\operatorname{Ad}_{X_1}$ and $B=\operatorname{Ad}_{Y_1}$. There is a $B$-equivariant surjection

$$
 \ker(A-I)/\big(\ker(A-I)\cap\operatorname{im}(A-I)\big)
       \longrightarrow\operatorname{End}E .
$$

Indeed an endomorphism commuting with $X_1$ acts on $E$, which identifies with the sum of the size-one Jordan blocks for eigenvalue one. Any endomorphism of these blocks extends by zero on the other blocks and commutes with $X_1$. Every element of $\operatorname{im}(A-I)$ has zero rectangle from these size-one blocks to themselves, so the map factors as claimed.

By [pivots](#12_coordinates/3_adjoint::lem::pivots) we have $2a_E(Y_1)\le a_V(Y_1)+a_V(X_1Y_1)-a_V(X_1)$. The two remaining layers contribute rank at most $4s^2\le a_V(X_1)/8$ in total, as their combined dimension is at most $2s$. Weight all layers by at most $a$ and use the assignment. This gives the same saving, including when $s=0$. Summation proves the lemma. $\blacksquare$

---

<a id="12_coordinates/3_adjoint::cor::compress"></a>`cor::compress` << [def::cost](#12_coordinates/3_adjoint::def::cost), [12_coordinates/2_sections::def::selected](2_sections.md#12_coordinates/2_sections::def::selected)

**Corollary (Compression for all selected factors).**
Use one stable group with $1\le m\le K^{1/10}$, where $K=\log X$. Let $S\subseteq A$ be symmetric and contain the identity. Real powers of sets denote product sets with the exponent rounded down. Let

$$
 NK^{-12}\le p<r\le N,\qquad p/r<c_*,\qquad
 \log M\ge(\log K)^6,\qquad v\ge1,\qquad U\ge vM^{C_*'} .
$$

For absolute $c_*>0$ sufficiently small and $C_*'$ sufficiently large the following holds. If $\varnothing\ne\mathcal D\subseteq A_0\cap S^v$ has $\ell(x)\le p$ throughout, some nonempty $\mathcal D'\subseteq\mathcal D$ satisfies

$$
 \log|\mathcal D'|\ge\log|\mathcal D|-1-
       C\frac p r\log\left(\frac{\mathrm e r}{p}\right)\log|S^U| .
$$

Every product of up to $\lfloor M\rfloor$ conjugates of elements of $(\mathcal D')^{-1}\mathcal D'$ by elements of $S^M$ has $\ell\le r$.

**Proof.**
All natural fields have the same characteristic by [natural](2_sections.md#12_coordinates/2_sections::lem::natural). Let $e_i$ be their degrees over the prime field and $D=\prod_i e_i$. Regard the $i$-th matrix algebra as a vector space over that prime field and take $D n_i/e_i$ copies of its conjugation representation. The direct sum is an ordinary linear representation of $A_0$ of dimension $DN$, with rank after subtracting the identity equal to $D\ell(x)$.

Induce this representation from $A_0$ to $A$. On restricting back to $A_0$ it is the direct sum of its conjugates by coset representatives. Conjugating by $A$ acts on each factor by an automorphism. The natural module pulled back by any such automorphism is again simple of the same dimension, so is natural up to duality and twist by [natural](2_sections.md#12_coordinates/2_sections::lem::natural). Therefore each conjugate has the same rank function by [rank_bounds](#12_coordinates/3_adjoint::lem::rank_bounds). The resulting representation has dimension $D_1 N$ and rank function $D_1\ell$ on $A_0$, where $D_1=D[A:A_0]$. We do not need a choice of semilinear representatives for outer automorphisms.

We have $e_i=O(X)$, and [stabilize](2_sections.md#12_coordinates/2_sections::lem::stabilize) gives $\log(D_1N)=O((m+1)K)=o(K^2)$. Invoke [rank_compression](../10_rank/5_compression.md#10_rank/5_compression::lem::rank_compression) with auxiliary bound $X'=\lceil e^{K^2}\rceil$, dimension $D_1N$ and ranks $D_1p,D_1r$. Indeed $p/N\ge(\log X')^{-10}$ and $(\log\log X')^5\le(\log K)^6$ eventually. Every output word is in the normal subgroup $A_0$. Canceling $D_1$ proves the result. $\blacksquare$
