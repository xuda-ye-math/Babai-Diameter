---
namespace: 4_sections/6_simple
imports:
  - 1_setup.md
  - 3_columns.md
  - 5_lifting.md
  - ../1_foundations/3_classical.md
---

# A simple quotient with short lifts

---

<a id="4_sections/6_simple::lem::permutation_quotient"></a>`lem::permutation_quotient`

**Lemma (A permutation representation of a quotient).**
If a subgroup of the symmetric group on $n$ points maps onto a nontrivial finite group $T$, then $T$ has a nontrivial permutation representation on at most $n$ points.

**Proof.**
Among the subgroups still mapping onto $T$, choose one of least order and call it $H$. Take a point moved by $H$. Its stabilizer in $H$ is proper, so its image is a proper subgroup of $T$. The index of that image is at most the size of the point orbit, hence at most $n$. The coset action gives the claim. $\blacksquare$

---

<a id="4_sections/6_simple::thm::simple_section"></a>`thm::simple_section` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [4_sections/1_setup::def::section](1_setup.md#4_sections/1_setup::def::section)

**Theorem (Restriction on simple quotients).**
Let $J\le G$ map onto a nonabelian simple group $T$ with soluble kernel and with lifts in $V_s$. Then $T$ has a nontrivial complex representation of degree at most $2d^2$. If $T$ is not isomorphic to an alternating group, then

$$
              \log|T|\ll\log^2(2d),\qquad \log|T|\le C_* (\log X)^2 ,
$$

with $C_*$ as in [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree). The conclusions apply separately to every factor of a product with such lifts and soluble kernel.

**Proof.**
For a product, restrict the homomorphism to the preimage of the given factor. All its elements still have lifts in the same set, and the kernel is unchanged. Apply [three_actions](5_lifting.md#4_sections/5_lifting::lem::three_actions) to this single simple quotient.

For the block action there are at most $d$ points. For the column action the target embeds into the symmetric group on the disjoint union of the groups $F_E$, whose size by [column_action](3_columns.md#4_sections/3_columns::lem::column_action) is at most

$$
                      \sum_E2n_E^2\le2d^2.
$$

In either case [permutation_quotient](#4_sections/6_simple::lem::permutation_quotient) gives a nontrivial permutation action of $T$. Take its complex permutation matrices.

In the remaining case the quasisimple cover has a faithful complex representation of degree $d$. In an irreducible summand with nontrivial action, the center acts by scalars, by Schur's lemma. The action on the endomorphisms by conjugation factors through $T$. It is nontrivial since a perfect group cannot act nontrivially through scalars. Its degree is at most $d^2$. The order estimates follow from [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) since $2d^2\le X^{10}$. $\blacksquare$
