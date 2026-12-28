---
namespace: 12_coordinates/1_modules
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../4_sections/6_simple.md
  - ../6_diameter/1_record.md
---

# Small projective degrees and soluble kernels

We use natural dimensions as in [support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support). The standard field parameter is $q$ even when the natural scalar field has order $q^2$. All module arguments in positive characteristic take place over the algebraic closure of a finite field. We may increase the absolute cutoffs in the definition of a large factor<sup>[large](../6_diameter/1_record.md#6_diameter/1_record::def::large)</sup> once and for all. The uniform bounds in [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small) allow these fixed cutoffs.

---

<a id="12_coordinates/1_modules::lem::projective_degree"></a>`lem::projective_degree` << [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Lemma (Low degree representations).**
Let $T$ be a large factor at scale $X$, of natural dimension $m$ and defining characteristic $p$. Every nontrivial irreducible projective representation of degree $s\le X$ over the algebraic closure of a finite field is in characteristic $p$ and has $s\ge m$. If $s<m^2/100$, it is a natural module or its dual, up to a Frobenius twist and projective equivalence.

**Proof.**
Put $a=\lfloor m/4\rfloor$. There is a copy of $\mathrm{SL}_a(q)$ inside $T$. Use a coordinate block in the linear case. In the other cases use $a$ hyperbolic pairs, acting on one side by the given matrix and on the opposite side by its inverse transpose. In the unitary case the entries are in the parameter field. The image in an orthogonal group lies in $\Omega$ by perfectness. The unused coordinates show that projectivization is injective.

Let $E$ be the group of first-row shears in this copy. In characteristic different from $p$, a faithful linear representation contains a nontrivial character of $E$ on restriction to $E$. The lower right $\mathrm{SL}_{a-1}(q)$ is transitive on its nontrivial characters, by the nondegenerate field trace pairing. Such a representation has degree at least $q^{a-1}-1$. The conjugation action on endomorphisms of a nontrivial projective representation is faithful and has degree $s^2$. By the order formulas<sup>[Wilson](../references.md#references::ref::Wilson)</sup>,

$$
 \log |T|\ll m^2\log q\ll ((a-1)\log q)^2.
$$

The lower cutoff $\log|T|>C_*(\log X)^2$ with $C_*$ sufficiently large gives $q^{a-1}-1>X^2$. This proves the characteristic assertion.

In characteristic $p$, take a finite field $k$ containing the entries of matrix representatives of all projective images. Pull back $\mathrm{GL}_s(k)\to\mathrm{PGL}_s(k)$ along the action of $T$. This is a central extension of $T$. By the universal property we obtain a linear action of the universal central extension inducing the specified projective action. The kernel over the finite simply connected group is a central $p$-group by [Luebeck](../references.md#references::ref::Luebeck). It acts by scalars, hence trivially since there is no scalar $p$-torsion.

Steinberg's theorems in the same reference give a tensor product of Frobenius twists of simple modules of $p$-restricted highest weight. This covers the twisted unitary and even-dimensional orthogonal groups as well. In rank $l>11$, the nonzero restricted weights of degree below $l^2/3$ in the cited table are as follows, with the weight numbering of that reference.

| Type | Weights | Degree |
|---|---|---|
| $A_l$ | $\omega_1,\omega_l$ | $l+1$ |
| $B_l$ in odd characteristic | $\omega_l$ | $2l+1$ |
| $C_l$ | $\omega_l$ | $2l$ |
| $D_l$ | $\omega_l$ | $2l$ |

These are the natural module and, where needed, its dual. In even characteristic we use type $C_l$ for odd orthogonal groups. The table covers this range since its cutoff is at least $l^3/8$. For sufficiently large $l$, we have $m<m^2/100<l^2/3$. Every nontrivial tensor factor therefore has degree at least $m$. In the stated small range there can be just one, of one of the displayed types. $\blacksquare$

---

<a id="12_coordinates/1_modules::lem::scalar_kernel"></a>`lem::scalar_kernel` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large)

**Lemma (A perfect group above a product).**
Let $J$ be a finite perfect group with soluble normal subgroup $R$ and $J/R$ a direct product of large factors at scale $X$. Work over an algebraic closure of a finite field. On each simple $J$-module of dimension at most $X$, the action of $R$ is scalar. Each such module is a tensor product of simple modules for commuting perfect central extensions of the factors that act nontrivially.

**Proof.**
Any action of $J$ on at most $X^2$ points is trivial. Indeed, a nontrivial image is perfect, and after quotienting by the image of $R$ it is still nontrivial. It then surjects onto one large factor, by the normal subgroup structure of a direct product of nonabelian simple groups. By [permutation_quotient](../4_sections/6_simple.md#4_sections/6_simple::lem::permutation_quotient) the factor would have a nontrivial permutation action of degree at most $X^2$, hence a complex representation of this degree, contrary to [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree).

Write $R_0$ for the image of $R$ on a simple module of dimension $s\le X$. Any characteristic abelian subgroup of $R_0$ is scalar. Its common eigenspaces span a nonzero invariant subspace, hence the whole module. They form a direct sum and $J$ cannot permute them nontrivially. This argument also applies when the characteristic divides the group order.

If $R_0$ is nonscalar, let $E$ be its last nonscalar derived subgroup. Both $Z(E)$ and $E'$ are scalar. Representatives of different cosets of $Z(E)$ in $E$ are common eigenvectors for conjugation by $E$ on the matrix algebra, with different eigencharacters. Indeed equal characters make their quotient central. These matrices are linearly independent, so $|E/Z(E)|\le s^2$. Conjugation by $J$ acts trivially on this set. Consequently each element of $E$ commutes with $J$ up to scalars. The scalar discrepancy is a character of the perfect group $J$ and vanishes. Schur's lemma now contradicts the choice of $E$.

In the linear image of $J$ take the last, stable terms of the derived series of the inverse images of the surviving factors modulo scalars. They surject onto their factors. Pairwise commutators between distinct such groups are central, hence trivial by perfectness, and the product is the full image since the remaining quotient is abelian and perfect.

For the tensor product assertion, restrict to one perfect group and choose a simple submodule. Its translates under the others are isomorphic simple modules, and their sum is invariant, hence is the full module. This sum is isotypic. Factoring off the first module leaves a simple multiplicity space for the remaining groups. Iterate. $\blacksquare$

---

<a id="12_coordinates/1_modules::lem::central_dimension"></a>`lem::central_dimension` << [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (A centralizer bounds natural dimensions).**
Let $P$ be a large factor at scale $X$ with $\log|P|\le X$, of natural dimension $n$. If $\Gamma\le C_P(x)$, each large simple factor $T$ of the socle of $\Gamma/\operatorname{Rad}\Gamma$ has natural dimension at most $n-p(x)$. Here $\operatorname{Rad}$ denotes the largest soluble normal subgroup.

**Proof.**
Lift the preimage of $T$ to the natural cover of $P$ and take its stable derived subgroup $J$. It maps onto $T$ with soluble kernel. Since $J$ is perfect, its commutation up to scalars with a lift of $x$ implies actual commutation. Use the generalized eigenspaces of that lift and, on each, the kernels of successive powers after subtracting the eigenvalue. Each successive quotient embeds into the ordinary eigenspace by the previous power, so has dimension at most $n-p(x)$.

Refine to a composition series for $J$. Some simple constituent is nontrivial, since a perfect subgroup acting trivially on all constituents would be upper unitriangular and thus trivial. By [scalar_kernel](#12_coordinates/1_modules::lem::scalar_kernel) it gives a projective representation of $T$, nontrivial by perfectness. As $n\le X$ for large $X$, [projective_degree](#12_coordinates/1_modules::lem::projective_degree) gives the result. $\blacksquare$

---

<a id="12_coordinates/1_modules::lem::section"></a>`lem::section` << [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Lemma (Natural dimension under passage to a section).**
Let a finite group $U$ have a faithful projective representation of degree $m\le X$ over a finite field. If a large factor $T$ is a section of $U$, its defining characteristic is the characteristic of the field, and $n_T\le m$.

**Proof.**
Restrict a map from a subgroup onto $T$ to a minimal subgroup $J$ still mapping onto $T$. It is perfect, since its derived group still maps onto $T$. For each Sylow subgroup $B$ of the kernel $R$, conjugacy in $R$ gives $J=R N_J(B)$. Thus $N_J(B)$ still maps onto $T$ and equals $J$. So $R$ is nilpotent.

Take the inverse image of $J$ in the finite general linear group and then its stable derived subgroup. This is perfect, maps onto $T$ and has soluble kernel over $T$. Extend scalars to the algebraic closure. Some composition factor has nontrivial action, since otherwise this perfect matrix group would be unitriangular. On that constituent the kernel acts by scalars by [scalar_kernel](#12_coordinates/1_modules::lem::scalar_kernel), and perfectness excludes scalar action of the entire group. Apply [projective_degree](#12_coordinates/1_modules::lem::projective_degree) to the resulting nontrivial irreducible projective representation of $T$. $\blacksquare$
