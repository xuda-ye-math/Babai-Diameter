---
namespace: 25_comparison/4_restriction
imports:
  - 1_weight.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - 2_windows.md
  - 3_records.md
  - ../4_sections/6_simple.md
  - ../6_diameter/3_socle.md
  - ../12_coordinates/1_modules.md
  - ../12_coordinates/2_sections.md
---

# Matching factors during restriction

The group before a restriction can permute its selected factors. We need a way of fixing them while keeping all short conjugates of certain differences. The sum of the cubes of the natural dimensions controls the number of changes of permutation action.

---

<a id="25_comparison/4_restriction::def::parts"></a>`def::parts` << [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [12_coordinates/2_sections::def::selected](../12_coordinates/2_sections.md#12_coordinates/2_sections::def::selected), [6_diameter/3_socle::def::socle](../6_diameter/3_socle.md#6_diameter/3_socle::def::socle)

**Definition (Selected product and its perfect preimage).**
Suppose $n>e^{10w}$. For every $H\le P$, including groups that permute the selected factors, let $I(H)$ be the set of these factors and write

$$
 \begin{gathered}
  A_0(H)=\prod_{i\in I(H)} T_i,\quad U_H=q_H^{-1}(A_0(H)),\quad
  J_H=U_H^{(\infty)},\quad J_{H,i}=(q_H^{-1}(T_i))^{(\infty)},\\
  N(H)=\sum_{i\in I(H)}n_i^3,\qquad \epsilon_*=n^3e^{-6w}.
 \end{gathered}
$$

Here $q_H$ is the map modulo the soluble radical, and the stable derived group is the eventual value of the derived series. The product in the quotient has all other socle coordinates trivial. Let $H^\circ$ be the kernel of the permutation action on $I(H)$. We call $H$ stable when $H^\circ=H$. Write $\alpha_H$ for the action on the selected product, including permutations if necessary.

---

<a id="25_comparison/4_restriction::lem::nesting"></a>`lem::nesting` << [def::parts](#25_comparison/4_restriction::def::parts), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [12_coordinates/2_sections::def::selected](../12_coordinates/2_sections.md#12_coordinates/2_sections::def::selected)

**Lemma (Restriction of the perfect group).**
For $H'\le H$ the following assertions hold.

1. $J_H$ is normal in $H$ and perfect, maps onto $A_0(H)$ and has soluble kernel. Moreover $J_{H'}\le J_H$.
2. The kernel of $\alpha_H$ has no section isomorphic to any selected factor of $H'$. In particular $H'\cap\ker\alpha_H\le\ker\alpha_{H'}$.

**Proof.**

1. **Perfect preimages.** The selected product is normal in the radical quotient, so $U_H$ is normal in $H$. Derived groups continue to surject onto the product by perfectness. Any nontrivial image of $J_{H'}$ is perfect, so quotienting that image by the image of its soluble kernel leaves a nontrivial quotient of $A_0(H')$. It therefore has a selected factor of $H'$ as a section.

   For both $H/U_H$ and $\ker\alpha_H$, all possible nonabelian simple sections come from a permutation group of degree at most $X$ or from an unselected socle factor. Indeed modulo the radical $H$ acts faithfully on its socle. Remove the permutations, then the outer actions, which are soluble<sup>[NikolovSegal](../references.md#references::ref::NikolovSegal)</sup>. In the inner product the selected factors have been divided out for $H/U_H$ and are trivial for $\ker\alpha_H$. For a simple section, intersection of its source with a normal subgroup either surjects or lies in the kernel, justifying this passage through the series.

   As in [factor_through](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::factor_through), order excludes the unselected nonalternating factors. The permutation groups and alternating factors have degree $O(X)$, so [permutation_quotient](../4_sections/6_simple.md#4_sections/6_simple::lem::permutation_quotient) and [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) exclude a nonalternating section of log order at least $\xi B$ by [size](1_weight.md#25_comparison/1_weight::lem::size). It follows that $J_{H'}\le U_H$ and hence $J_{H'}\le J_H$ by perfectness.

2. **Kernels.** The same exclusion applies to the action kernel. The image of $H'\cap\ker\alpha_H$ in the action of $H'$ is normal. If nontrivial it has a nontrivial commutator with $A_0(H')$, since the centralizer of the group of inner automorphisms of a centerless group in its automorphism group is trivial. Its intersection with $A_0(H')$ then contains a whole factor, contradicting the exclusion just proved. $\blacksquare$

---

<a id="25_comparison/4_restriction::lem::match"></a>`lem::match` << [def::parts](#25_comparison/4_restriction::def::parts), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal)

**Lemma (Equivariance at a small drop).**
For $H'\le H$ one has $N(H')\le N(H)\le n^3$. If $N(H)-N(H')<\epsilon_*$ there is an $H'$-equivariant bijection $I(H')\to I(H)$, so $(H')^\circ=H'\cap H^\circ$.

**Proof.**

1. **Incidences.** For $i\in I(H')$, join $i$ to $j\in I(H)$ if $J_{H',i}$ acts nontrivially on $T_j$. By [nesting](#25_comparison/4_restriction::lem::nesting) its action is inner in every coordinate, and there is at least one edge from $i$. Conjugation by $H'$ preserves the graph. For any choice of one edge $i\mapsto j(i)$ from each $i$ we claim

   $$
                            \sum_{i:j(i)=j} n_i\le n_j .
   $$

2. **Dimensions.** On each old natural module of dimension $n_j$, pull the action of $J_{H'}$ back to the natural cover of $T_j$ and take the stable derived group of this fiber product. This adds a central kernel and the resulting group still maps onto $J_{H'}$. It is perfect over $A_0(H')$ with soluble kernel. Use [scalar_kernel](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::scalar_kernel) and [natural](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::natural) on its simple constituents over the algebraic closure. Each nontrivial one comes from a single new factor, of the corresponding dimension. Indeed the product of any two such dimensions exceeds $n$, since $n e^{-4w}>1$ by hypothesis. A constituent with trivial projective action is trivial by perfectness.

   For an incident $i$, if the factor never occurred, take the stable derived group over $J_{H',i}$ in the same pullback. It would act by scalars and hence trivially on every constituent. Its image would be unitriangular and perfect, hence trivial. This contradicts the incidence, proving the claim. This argument uses the perfect group alone and requires no linear lifts of the permutations.

3. **Cubes.** The dimension bound gives monotonicity after cubing and summing. Also $\sum_j n_j\le n$ by [size](1_weight.md#25_comparison/1_weight::lem::size). If any old factor receives no edge, the drop is at least $\epsilon_*$ by the individual dimension bound there. Two factors assigned to the same one also give this drop by the cross terms of the cube. Thus in the stated range every choice gives a bijection. No vertex on the new side can have two choices since changing just one would destroy bijectivity. The unique matching is equivariant, giving the kernel identity. $\blacksquare$

---

<a id="25_comparison/4_restriction::lem::refine"></a>`lem::refine` << [def::parts](#25_comparison/4_restriction::def::parts), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (One simultaneous refinement).**
Let $A=A^{-1}\subseteq P$ contain $1$. For a partition $\mathscr P$ of $A$ put

$$
 D(\mathscr P)=\bigcup_{U\in\mathscr P} U^{-1}U,\qquad
 H_j(\mathscr P)=\langle d^a:d\in D(\mathscr P),\ a\in A^j\rangle.
$$

For any integer $l\ge1$ there is a refinement $\mathscr Q$ and an integer $j$ with

$$
 \begin{gathered}
 l\le j\le T=l+\lceil e^{6w}\rceil+1,\qquad
 \log|\mathscr Q|\le\log|\mathscr P|+O(Ke^{7w}),\\
 H_j(\mathscr Q)\ \text{stable}.
 \end{gathered}
$$

Its indicated generators have $A$-length at most $2T+2$ and belong to the normal closure of the original differences in $\langle A\rangle$.

**Proof.**
Start at $j=T$ and update the partition and $j$. Write $H_i$ for the groups before an update. Stop when $H_j$ is stable. If $N(H_j)-N(H_{j-1})\ge\epsilon_*$ decrease $j$ by one. Otherwise refine each class by the left cosets of $H_j^\circ$. An old class lies in a single left coset of $H_j$. The cost in log size is therefore at most $\log(|I(H_j)|!)=O(Ke^w)$ by [size](1_weight.md#25_comparison/1_weight::lem::size).

We claim the refined group at the same $j$ lies in $H_j^\circ$. By [match](#25_comparison/4_restriction::lem::match) for $H_{j-1}$ and each $H_{j-1}^a\le H_j$ with $a\in A$,

$$
        H_{j-1}\cap H_j^\circ=H_{j-1}^\circ,\qquad
                       (H_{j-1}^\circ)^a\le H_j^\circ .
$$

Here conjugation carries the radical, socle and selected factors to the corresponding ones and preserves $N$. Start with a new difference, which lies in $H_j^\circ$. After fewer than $j$ successive conjugations by letters of $A$ the word is in the old $H_{j-1}$. If also in $H_j^\circ$, it is therefore in $H_{j-1}^\circ$, and the next conjugate remains in $H_j^\circ$. This proves the claim by induction.

If the new group is unstable, [match](#25_comparison/4_restriction::lem::match) applied to it and $H_j$ gives a drop of at least $\epsilon_*$ since it lies in $H_j^\circ$. Each nonterminating update thus decreases $N$ by at least $\epsilon_*$. There are at most $\lfloor e^{6w}\rfloor$ such updates, so the procedure cannot pass $l$ and the total cost, including a final refinement, has the required bound. The last assertions follow directly from refinement and the definition of $H_j$. $\blacksquare$

---

<a id="25_comparison/4_restriction::lem::subset"></a>`lem::subset` << [def::parts](#25_comparison/4_restriction::def::parts), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [25_comparison/3_records::def::cost](3_records.md#25_comparison/3_records::def::cost)

**Lemma (Stabilization by restriction).**
For a nonempty set $\mathcal A\subseteq P$ one can take $\mathcal A'\subseteq\mathcal A$ with

$$
 H'=\langle (\mathcal A')^{-1}\mathcal A'\rangle\ \text{stable},\qquad
 \log|\mathcal A'|\ge\log|\mathcal A|-O(Ke^{7w}).
$$

In particular, let $Z'\subseteq A_0\cap\Sigma^a$ be nonempty in a current action, for an integer $a\ge1$. Suppose its intersection with any left coset of any soluble subgroup has size at most $e^b$. Use one lift to $Y^a$ for each member of $Z'$ as $\mathcal A$. If $Y'=(\mathcal A')^{-1}\mathcal A'\subseteq B_{X^F}$, then

$$
  Y'\subseteq Y^{2a},\quad\alpha_\Gamma(H')\le A_0,\qquad
  \log|\alpha_{H'} Y'|\ge\log|Z'|-b-O(Ke^{7w}+E_{\rm rec}).
$$

**Proof.**
At each stage form $H$ from all left differences of the current subset. If $H$ is unstable, restrict the subset to its largest intersection with a left coset of $H^\circ$. Since it lay in a single coset of $H$ this costs $O(Ke^w)$ in log size by [size](1_weight.md#25_comparison/1_weight::lem::size). The next group lies in $H^\circ$. If still unstable, [match](#25_comparison/4_restriction::lem::match) gives a drop of at least $\epsilon_*$. At most $1+\lfloor e^{6w}\rfloor$ restrictions are needed.

For the second claim divide $\mathcal A'$ on the left by one member. The resulting elements of $Y'$ still have distinct old actions. Inside a fiber of $q_{H'}$ their old actions lie in a coset of the soluble image of $\operatorname{Rad}H'$. Translating back gives at most $e^b$ such elements. Now use [fibers](3_records.md#25_comparison/3_records::cor::fibers) for the new action to count its images modulo the radical over any one new label. This proves the estimate. $\blacksquare$
