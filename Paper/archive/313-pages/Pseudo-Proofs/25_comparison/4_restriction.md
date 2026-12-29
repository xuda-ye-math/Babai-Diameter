---
namespace: 25_comparison/4_restriction
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../4_sections/6_simple.md
  - ../6_diameter/1_record.md
  - ../6_diameter/2_socle.md
  - ../12_coordinates/1_modules.md
---

# Nested perfect preimages

---

<a id="25_comparison/4_restriction::def::parts"></a>`def::parts` << [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [6_diameter/2_socle::def::socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Definition (Perfect preimages).**
Fix a real dimension threshold $\nu\ge1$ for all groups of log order at most $X$. Select the large factors of natural dimension at least $\nu$ in the socle of $q_HH=H/\operatorname{Rad}H$. Let $A_0(H)$ be their product, with identity in all remaining coordinates, and $\alpha_H$ the full conjugation action on it. The selection is invariant by [section](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::section). Put

$$
 U_H=q_H^{-1}(A_0(H)),\qquad J_H=U_H^{(\infty)}.
$$

The stable derived subgroup $U^{(\infty)}$ is the eventual value of the derived series and contains every perfect subgroup of $U$. With $\nu=1$ write $A^+(H),\alpha_H^+,U^+(H),P^+(H)$ for the same four objects.

---

<a id="25_comparison/4_restriction::lem::nesting"></a>`lem::nesting` << [def::parts](#25_comparison/4_restriction::def::parts)

**Lemma (Restriction of the perfect group).**
For $H'\le H$ the following assertions hold.

1. $J_H$ is normal in $H$ and perfect, maps onto $A_0(H)$ and has soluble kernel. Moreover $J_{H'}\le J_H$.
2. Neither $H/U_H$ nor $\ker\alpha_H$ has a large simple section of dimension at least $\nu$. In particular $H'\cap\ker\alpha_H\le\ker\alpha_{H'}$.

**Proof.**

1. **Perfect preimages.** The selected product is normal in the radical quotient, so $U_H$ is normal in $H$. Derived groups continue to surject onto the product by perfectness. Any nontrivial image of $J_{H'}$ is perfect, so quotienting that image by the image of its soluble kernel leaves a nontrivial quotient of $A_0(H')$. It therefore has a selected factor of $H'$ as a section.

   For both $H/U_H$ and $\ker\alpha_H$, all possible nonabelian simple sections come from a permutation group of degree at most $X$ or from an unselected socle factor. Indeed modulo the radical $H$ acts faithfully on its socle. Remove the permutations, then the outer actions, which are soluble<sup>[NikolovSegal](../references.md#references::ref::NikolovSegal)</sup>. In the inner product the selected factors have been divided out for $H/U_H$ and are trivial for $\ker\alpha_H$. For a simple section, intersection of its source with a normal subgroup either surjects or lies in the kernel, justifying this passage through the series.

   A large section has log order above $C_*(\log X)^2$. This excludes all factors below the order cutoff. It also excludes sections of permutation groups and alternating factors of degree $O(X)$, by [permutation_quotient](../4_sections/6_simple.md#4_sections/6_simple::lem::permutation_quotient) and [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) applied to the permutation matrices. Every remaining classical factor outside the selection has natural dimension below $\nu$ or below the absolute dimension cutoff. Apply [section](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::section) to exclude any selected section.

   The exceptional Lie types admit faithful projective representations in defining characteristic of bounded degree. Indeed their fixed rank constructions in [Wilson](../references.md#references::ref::Wilson) realize the simple group inside the fixed points of an adjoint group, apart from a finite list. Restriction of a faithful linear realization of this fixed algebraic group gives a faithful projective action on a centerless simple subgroup. Choose the absolute dimension cutoff in [large](../6_diameter/1_record.md#6_diameter/1_record::def::large) above all these degrees. Apply [section](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::section) again. Thus $J_{H'}\le U_H$, giving $J_{H'}\le J_H$ by perfectness.

2. **Kernels.** The same argument proves both exclusions in the statement. The image of $H'\cap\ker\alpha_H$ in the action of $H'$ is normal. If nontrivial it has a nontrivial commutator with $A_0(H')$, since the centralizer of the group of inner automorphisms of a centerless group in its automorphism group is trivial. Its intersection with $A_0(H')$ then contains a whole factor, contradicting the exclusion just proved. $\blacksquare$
