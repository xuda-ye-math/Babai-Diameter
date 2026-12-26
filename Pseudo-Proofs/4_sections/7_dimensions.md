---
namespace: 4_sections/7_dimensions
imports:
  - 1_setup.md
  - 2_blocks.md
  - 3_columns.md
  - 5_lifting.md
---

# Dimensions used by the simple factors

---

<a id="4_sections/7_dimensions::as::displacement"></a>`as::displacement` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data)

**Assumption (Minimum squared displacement).**
Take a number $\kappa\ge1$ such that

$$
                \|\pi(y)-I\|_2^2\ge\kappa
                     \qquad(1\ne y\in V_{sX^{200}}).
$$

---

<a id="4_sections/7_dimensions::def::weights"></a>`def::weights` << [4_sections/1_setup::def::section](1_setup.md#4_sections/1_setup::def::section), [as::displacement](#4_sections/7_dimensions::as::displacement)

**Definition (Dimension bounds for a product).**
Consider a set of indices $i$ of simple factors. Use finitely many labels $E$ with positive integer weights $n_E$ summing to $d$. Assign a set $\mathcal E_i$ of labels to each factor. The bounds we require are

$$
     \#\{i:E\in\mathcal E_i\}\ll\log^2(2n_E),\qquad
                 w_i=\sum_{E\in\mathcal E_i}n_E\gg\kappa .
$$

For $T_i\simeq A_m$ of sufficiently large degree we also require

$$
            \max_{E\in\mathcal E_i}n_E\gg m^2
                  \quad\text{or}\quad w_i\gg m\kappa .
$$

---

<a id="4_sections/7_dimensions::lem::permutation_weights"></a>`lem::permutation_weights` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [4_sections/1_setup::def::section](1_setup.md#4_sections/1_setup::def::section), [as::displacement](#4_sections/7_dimensions::as::displacement), [def::weights](#4_sections/7_dimensions::def::weights)

**Lemma (The action on blocks).**
Suppose $P$ has lifts in $V_s$ with soluble kernel. The first product of [three_actions](5_lifting.md#4_sections/5_lifting::lem::three_actions) satisfies the dimension bounds.

**Proof.**

Let $L/N$ be the first product. Take the orbits $E$ of $L$ on the blocks as labels, with weight the sum of the dimensions of the blocks in the orbit. The block dimensions are constant within each orbit. Denote restrictions to $E$ by subscripts. The quotient $L_E/N_E$ is a product of some of the factors, by [coordinate_kernels](1_setup.md#4_sections/1_setup::lem::coordinate_kernels). Assign $E$ to these factors.

**Factors in an orbit.** On a fixed $E$, let $t$ be the number of $N_E$-orbits and $a$ their common size. Then $ta\le n_E$. The image and kernel of $L_E/N_E$ on the $t$ orbits are complementary coordinate products.

The image acts faithfully and transitively. It contains a minimal transitive coordinate product, chosen by inclusion. When its factors are added one at a time the orbit of a fixed point grows strictly at every step. Otherwise that orbit is stable under the new factor. Since the remaining factors commute with it, the new factor could be omitted. The earlier subgroup is normal in the enlarged one, so each strict growth at least doubles the orbit size. At most $\log_2 t$ factors were used. The other factors centralize this transitive subgroup, hence act freely as a product. Their product has order at most $t$.

Let $W$ be the kernel in $L_E$ of the action on the $t$ orbits. For any $N_E$-orbit $D$, restriction induces a surjection

$$
                        W/N_E\longrightarrow W^D/N_E^D ,
$$

where the superscript denotes the permutation image on $D$. The kernels for the different $D$ are conjugate under $L_E/N_E$. Each is a normal subgroup of the coordinate product $W/N_E$, hence a coordinate subgroup, so they coincide. Their common preimage in $W$ embeds into the product of all $N_E^D$. It is soluble, and $W/N_E$ has no nontrivial soluble normal subgroup. Thus the displayed map is an isomorphism.

When $a>1$, apply [GuralnickMarotiPyber](../references.md#references::ref::GuralnickMarotiPyber) to the transitive normal subgroup $N_E^D$ of $W^D$. The quotient is a product of nonabelian simple groups, so $\log|W/N_E|\ll\log^2(2a)$. For $a=1$ the quotient is trivial. This proves the claimed bound on the number of factors assigned to $E$.

**Weight of a factor.** Fix one factor $T_i$ and take lifts as in the last assertion of [three_actions](5_lifting.md#4_sections/5_lifting::lem::three_actions), with $B=T_i$. The commutator condition holds by [NikolovSegal](../references.md#references::ref::NikolovSegal). On every unassigned orbit the preimage of $T_i$ acts through $N_E$, whose $\ell$-th derived group is trivial. Hence these lifts act trivially on all such orbits simultaneously. A lift of a nonidentity element moves some block. By [block_action](2_blocks.md#4_sections/2_blocks::lem::block_action) there is a nonidentity element of $V_{sX^{120}}$ with squared displacement at most four times the weight moved, plus $o(1)$. Thus $w_i\gg\kappa$.

**Large alternating factors.** Suppose $T_i=A_m$ with $m$ sufficiently large and all assigned weights less than $m^2/10$. In every assigned orbit $E$ this factor acts nontrivially on the $t$ orbits of $N_E$. Otherwise it would lie in $W/N_E$, whose log order is $O(\log^2(2m))$, less than $\log|A_m|$.

By normality and transitivity all $A_m$-orbits on these $t$ points have equal size greater than one. Since $t<\binom m2$, the small-index result of [DixonMortimer](../references.md#references::ref::DixonMortimer) makes each orbit the natural $m$-point action. In particular $a\le n_E/m<m/10$.

Take the same $B=A_5$ on the first five letters of $A_m$ for all assigned $E$. On each natural orbit $B$ fixes the other $m-5$ points. For each such point, the preimage in $L$ of its stabilizer $A_{m-1}\le T_i$ preserves the corresponding set $D$ of $a$ blocks. Its permutation image on $D$, modulo the image of $N$, is a quotient of $A_{m-1}$. This quotient is trivial since $A_{m-1}$ is simple and has order greater than $a!$.

It follows that the preimage of $B$ acts on each of these sets through the image of $N$. The same holds on unassigned orbits. The lifts for $B$ given by [three_actions](5_lifting.md#4_sections/5_lifting::lem::three_actions) therefore fix every one of these blocks. Choose a lift with nonidentity image in $B$. It moves weight at most $5w_i/m$, since blocks in each $E$ have equal weight. Applying [block_action](2_blocks.md#4_sections/2_blocks::lem::block_action) again gives $\kappa\le20w_i/m+o(1)$. This proves the required alternative. $\blacksquare$

---

<a id="4_sections/7_dimensions::lem::column_weights"></a>`lem::column_weights` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [4_sections/1_setup::def::section](1_setup.md#4_sections/1_setup::def::section), [as::displacement](#4_sections/7_dimensions::as::displacement), [def::weights](#4_sections/7_dimensions::def::weights)

**Lemma (The action on columns).**
Suppose $P$ has lifts in $V_s$ with soluble kernel. The second product of [three_actions](5_lifting.md#4_sections/5_lifting::lem::three_actions) satisfies the dimension bounds.

**Proof.**
Use the blocks $E$ themselves as labels and their dimensions as weights. Write $L_E,N_E$ for the images in $\operatorname{Aut}(F_E)$. Assign $E$ to those coordinates that survive in $L_E/N_E$. By [column_action](3_columns.md#4_sections/3_columns::lem::column_action),

$$
                     \log|L_E/N_E|\ll\log^2(2n_E),
$$

so the number of factors assigned to $E$ satisfies the bound.

Take the lifts of $B=T_i$ in the last assertion of [three_actions](5_lifting.md#4_sections/5_lifting::lem::three_actions), using [NikolovSegal](../references.md#references::ref::NikolovSegal). On each unassigned block their column action is trivial since $N_E^{(\ell)}=1$. For an element of nontrivial image, part 2 of [phase_witness](3_columns.md#4_sections/3_columns::lem::phase_witness) gives $\kappa\le4w_i+o(1)$.

In particular some block is assigned to each factor. If $T_i=A_m$, then $\log(m!/2)\ll\log^2(2n_E)$ on any such block. This implies $n_E\ge m^2$ for all sufficiently large $m$. $\blacksquare$

---

<a id="4_sections/7_dimensions::lem::central_weights"></a>`lem::central_weights` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [4_sections/1_setup::def::section](1_setup.md#4_sections/1_setup::def::section), [as::displacement](#4_sections/7_dimensions::as::displacement), [def::weights](#4_sections/7_dimensions::def::weights)

**Lemma (The central cover).**
Suppose $P$ has lifts in $V_s$ with soluble kernel. The third product of [three_actions](5_lifting.md#4_sections/5_lifting::lem::three_actions) satisfies the dimension bounds.

**Proof.**

Pull back the representation $\omega$ of the central cover $M$ to the external direct product of the quasisimple groups $M_i$. For $1\ne y\in M$, [unitary_correction](5_lifting.md#4_sections/5_lifting::lem::unitary_correction) and $d\le X^3$ give

$$
               \|\omega(y)-I\|_2^2\ge\kappa-O(dX^{-1000})\ge\kappa/2.
$$

Use the irreducible summands $E$ as labels, counting repeated copies separately. Each is a tensor product of irreducible representations of the individual groups. Indeed, on restricting to the first group its isotypic spaces are preserved by all the others, so there is only one type. Its multiplicity space carries an irreducible representation of the remaining groups by Schur's lemma. Repeat on that space.

Assign $E$ to $T_i$ when $M_i$ acts nontrivially there. Each such tensor factor has dimension at least two by perfectness, so there are at most $\log_2 n_E$ of them. For a nonidentity element of $M_i$, its squared displacement is at most $4w_i$, proving the second bound.

**Lifts of disjoint cycles.** Suppose $T_i=A_m$ for $m$ sufficiently large. Form $p=\lfloor m/5\rfloor$ disjoint ordered sets of five letters. In the first set take $x=(123)$ and $t=(12)(45)$. For lifts $a,b\in M_i$ define $z_1=[a,b]$, which is independent of the lifts by centrality. Write $bab^{-1}=a^{-1}c$ with $c$ central. Since $a^3$ is central,

$$
        c^3=a^6,\qquad z_1=a^2c^{-1},\qquad
        z_1^3=1,\qquad bz_1 b^{-1}=z_1^{-1}.
$$

The image of $z_1$ is $x^2$. Define $z_j$ in the same way on each set. A lift of any permutation commuting with both $x,t$ fixes $z_1$ by conjugation, since it changes $a,b$ only by central elements. Consequently the $z_j$ commute and generate an elementary abelian group of order $3^p$, as their images are independent.

Conjugation permits independent inversions and all permutations of these generators. Inversion was shown above. Any permutation of the ordered sets can be made even, if necessary, by a transposition of positions four and five in one target set. That transposition commutes with both prescribed permutations there.

**Small summands.** If any assigned $E$ has $n_E\ge p^2$, the first alternative for $A_m$ holds. Otherwise decompose each assigned summand into character spaces for the group generated by the $z_j$. A character nontrivial at exactly $v$ positions brings with it $2^v\binom pv$ characters of equal multiplicity by the conjugations just constructed. For $2\le v\le p$ this number is at least $p^2$ when $p$ is sufficiently large. Indeed, the ratio of consecutive terms is $2(p-v)/(v+1)$, so the minimum is at an endpoint.

Thus at most one position is nontrivial in any character. Symmetry gives

$$
               \operatorname{rank}((\omega(z_1)-I)|_E)\le n_E/p .
$$

The other summands are fixed. The nontrivial cube roots of unity have squared distance three from one, so $\kappa/2\le3w_i/p$. This proves the second alternative and finishes the proof. $\blacksquare$
