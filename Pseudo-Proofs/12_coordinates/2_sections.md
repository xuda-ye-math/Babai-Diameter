---
namespace: 12_coordinates/2_sections
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../4_sections/6_simple.md
  - ../6_diameter/1_record.md
  - ../6_diameter/3_socle.md
  - 1_modules.md
---

# Selected factors and restriction to subgroups

We fix a single threshold in the original group. An action on all selected factors can be restricted to many different subgroups. At each restriction we must account for new simple factors, including those on which the previous generators had small diameter.

---

<a id="12_coordinates/2_sections::def::selected"></a>`def::selected` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Definition (Selected factors).**
Let $P$ be a large classical group at scale $X$, with natural dimension $n$, field parameter $q$ and $B=\log|P|\le X$. Let $0<\xi<1$ satisfy

$$
  \frac{\xi B}{(\log X)^2}\longrightarrow\infty,\qquad
                  n\xi^2\longrightarrow\infty .
$$

For $\Gamma\le P$ form the quotient $q_\Gamma:\Gamma\to \Gamma/\operatorname{Rad}\Gamma$ and its socle<sup>[socle](../6_diameter/3_socle.md#6_diameter/3_socle::def::socle)</sup>. A selected factor is a nonalternating simple factor $T_i$ of this socle with $\log|T_i|\ge\xi B$. Write $A_0=\prod_i T_i$ for the selected product and $m$ for the number of selected factors. All coordinates not listed in this product are set to the identity when regarding it as a subgroup of the socle.

A group $\Gamma$ is called stable here if it fixes each selected factor setwise. For stable $\Gamma$ write $\alpha_i:\Gamma\to L_i\le\operatorname{Aut}T_i$ for the induced action, $\alpha$ for the product of these maps and $A=\alpha\Gamma$. We identify $T_i$ with its inner automorphisms, so $T_i\le L_i$ and $A_0\le A$. Primes denote the corresponding data for a subgroup $\Gamma'\le\Gamma$ at the same threshold.

---

<a id="12_coordinates/2_sections::lem::stabilize"></a>`lem::stabilize` << [def::selected](#12_coordinates/2_sections::def::selected), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (Fixing the factors).**
We have $m\le1/\xi$. The subgroup $\Gamma^\circ$ fixing every selected factor setwise has index at most $m!$ and is stable with the same radical and the same socle modulo that radical. Moreover

$$
    [\alpha(\Gamma^\circ):A_0]\le (C X)^m ,
$$

where the action in this formula is that of $\Gamma^\circ$. For a symmetric generating set $Y$ containing $1$ of $\Gamma$, one may take $\Gamma^\circ\cap Y^{2m!+1}$ as generators of $\Gamma^\circ$.

**Proof.**
The order bound follows by multiplying the selected factor orders. The permutation kernel contains the preimage of the full socle. In the radical quotient the full socle has trivial centralizer. A normal subgroup of the permutation kernel modulo the old radical that has trivial intersection with the socle must centralize it, so must be trivial.

A soluble normal subgroup does have trivial intersection since a normal subgroup of the socle is a subproduct. Also each orbit of the kernel on the old factors gives a minimal normal subgroup by taking its product, and all minimal normal subgroups arise this way. This proves the assertions about the radical and socle.

The index in the displayed formula is bounded by the product of the outer automorphism orders, each $O(X)$ by [Kohl](../references.md#references::ref::Kohl). For the generators use [schreier](../6_diameter/3_socle.md#6_diameter/3_socle::lem::schreier) on the permutation quotient. $\blacksquare$

---

<a id="12_coordinates/2_sections::lem::natural"></a>`lem::natural` << [def::selected](#12_coordinates/2_sections::def::selected), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Lemma (Natural modules for the selected factors).**
All selected factors are large classical groups of the defining characteristic of $P$. Their natural dimensions $n_i$ satisfy, for an absolute $c_0>0$,

$$
            c_0\xi n\le n_i,\qquad \sum_i n_i\le n.
$$

The natural action of each covering group is absolutely irreducible. Every nontrivial simple projective module for $T_i$ in that characteristic of dimension at most $n$ is its natural module or its dual up to Frobenius twist.

**Proof.**
The log order of every element of $P$ is $O(n\log q)=O(B/n)$. Indeed take a lift to the natural cover. Its semisimple part has order dividing the product of $q_0^{a}-1$ over the distinct irreducible factors of its characteristic polynomial, with $a$ the corresponding degree and $q_0\le q^2$ the scalar field order. The degrees sum to at most $n$ and the unipotent order is at most $n$ times the characteristic. Each element of a section has order dividing an element order in $P$.

No sequence of selected factors can have bounded Lie rank. To justify this uniformly, suppose a nonabelian simple group $U$ has a nontrivial linear representation of bounded degree and maximum element order $M$. Over an algebraic closure take a faithful simple constituent of degree $a$, which exists since an action trivial on all constituents is soluble. There are at most $\sum_{j\le M}j\le M^2$ possible eigenvalues and thus at most $M^{2a}$ traces.

The matrices span the full matrix algebra by the irreducible matrix algebra theorem. This also follows by factoring the finite-dimensional group algebra by its radical and taking the simple matrix summand. Pairing with a basis of $a^2$ group matrices under the nondegenerate trace pairing distinguishes the elements, so $|U|\le M^{2a^3}$.

For bounded rank and growing field, a bounded degree representation exists. In [Luebeck](../references.md#references::ref::Luebeck) take a fixed fundamental weight in the defining characteristic. In the notation of that reference a coefficient must be below $q$ in the ordinary cases. For Suzuki and Ree the bounds are $q/\sqrt p$ at a long root and $q\sqrt p$ at a short root, with $q$ in the convention of that reference. Thus a fundamental weight is allowed for large parameter.

For the chosen weight $\omega$, the simple module $L(\omega)$ is a quotient of its Weyl module. The integral construction gives the latter its characteristic-zero dimension, bounded in terms of the rank. The restriction of $L(\omega)$ to the finite cover is simple and nontrivial. The center acts by scalars by Schur's lemma. The whole cover cannot act by scalars since it is perfect. Thus conjugation on $\operatorname{End} L(\omega)$ gives a nontrivial representation of the simple quotient.

The preceding estimate would give $\xi B\ll B/n$, impossible. Bounded orders and sporadic groups are excluded by $\xi B\to\infty$. By classification<sup>[Wilson](../references.md#references::ref::Wilson)</sup>, the selected factors are therefore classical of growing rank, hence large.

Write $q_i$ for the standard field parameter and put $a_i=\lfloor n_i/4\rfloor$. Inside the special linear subgroup used in [projective_degree](1_modules.md#12_coordinates/1_modules::lem::projective_degree), the norm-one elements of $\mathbb F_{q_i^{a_i}}^\times$ act by multiplication with determinant one. Their group is cyclic of order $(q_i^{a_i}-1)/(q_i-1)$. It follows that

$$
 n_i\log q_i\ll n\log q,\qquad
 n_i^2\log q_i\gg \xi n^2\log q .
$$

This gives the asserted individual lower bound. In particular $n/n_i^2=O(1/(n\xi^2))=o(1)$.

Take the preimage of $A_0$ under $q_\Gamma$, lift to the natural cover, and take the stable derived subgroup $J$. It is perfect with soluble kernel over $A_0$. On every simple constituent of the ambient module, [scalar_kernel](1_modules.md#12_coordinates/1_modules::lem::scalar_kernel) and [projective_degree](1_modules.md#12_coordinates/1_modules::lem::projective_degree) identify the nontrivial tensor factors as natural, dual or twisted and of the ambient characteristic. At most one factor can act nontrivially on a constituent, since two would require dimension at least $c_0^2\xi^2 n^2>n$.

Every selected factor occurs. Otherwise the stable derived subgroup over that single factor would act by scalars on each constituent, hence trivially by perfectness. This would put a group surjecting onto that factor in a unitriangular group. Counting one constituent per selected factor proves the sum bound.

On the natural module for the cover of $T_i$, extended to an algebraic closure, some simple constituent has nonscalar action. Otherwise the full image would be triangular and soluble. The scalar kernel of the cover acts by scalars on that constituent, giving a nontrivial irreducible projective representation of $T_i$. By [projective_degree](1_modules.md#12_coordinates/1_modules::lem::projective_degree) its dimension is at least $n_i$, so it exhausts the module. The same lemma applies to every nontrivial simple projective module of dimension at most $n$, since $n<n_i^2/100$ eventually. $\blacksquare$

---

<a id="12_coordinates/2_sections::lem::factor_through"></a>`lem::factor_through` << [def::selected](#12_coordinates/2_sections::def::selected)

**Lemma (Restriction of the full action).**
If both $\Gamma$ and $\Gamma'\le\Gamma$ are stable, then

$$
                   \Gamma'\cap\ker\alpha\le\ker\alpha'.
$$

In fact $\ker\alpha$ has no section isomorphic to a selected factor of $\Gamma'$.

**Proof.**
Modulo the soluble radical the kernel acts faithfully on the remaining socle factors, by triviality of the centralizer of the full socle. Its permutation quotient has degree at most $X$. Lying above a nontrivial inner action on a factor costs at most a soluble outer group by [NikolovSegal](../references.md#references::ref::NikolovSegal). Thus any proposed nonabelian simple section must be a section of the permutation quotient or of a remaining individual factor. Indeed for a subgroup surjecting onto a simple group, intersection with a normal subgroup either still surjects or is in the kernel. Apply this through the permutation kernel, the outer quotient and successive coordinate projections.

An unselected nonalternating factor has too small an order. The permutation quotient and all alternating factors have permutation degree $O(X)$, hence are excluded by [permutation_quotient](../4_sections/6_simple.md#4_sections/6_simple::lem::permutation_quotient), [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) and $\xi B\gg(\log X)^2$ with divergent ratio. This proves the stronger assertion. A nontrivial image of $\Gamma'\cap\ker\alpha$ in $L'_j$ is normal and must contain $T'_j$, since the centralizer of the inner group in its automorphism group is trivial. Its preimage would supply the excluded section. $\blacksquare$
