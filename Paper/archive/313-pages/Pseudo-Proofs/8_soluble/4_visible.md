---
namespace: 8_soluble/4_visible
imports:
  - ../1_foundations/3_classical.md
  - ../4_sections/1_setup.md
  - ../4_sections/2_blocks.md
  - ../4_sections/3_columns.md
  - ../4_sections/5_lifting.md
  - ../7_local/2_trace.md
---

# Total order of simple factors with short lifts

A fixed trace gap forces each simple factor to use a positive fraction of the dimension. We count the orders of the factors sharing a block before we sum over the blocks.

---

<a id="8_soluble/4_visible::lem::visible_size"></a>`lem::visible_size` << [4_sections/1_setup::as::local_data](../4_sections/1_setup.md#4_sections/1_setup::as::local_data), [4_sections/1_setup::def::section](../4_sections/1_setup.md#4_sections/1_setup::def::section), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Total order of the lifted factors).**
Assume [local_data](../4_sections/1_setup.md#4_sections/1_setup::as::local_data), in particular operator separation on $V_R$ for $R\ge sX^{300}$. Suppose the model has fixed trace gap $\gamma>0$ on $V_{sX^{200}}$, and a product $P=\prod_{i\in I}T_i$ of nonabelian simple groups has lifts in $V_s$ with soluble kernel. Put $l=\log(2d)$ and denote the indices of nonalternating factors by $I_0$. Then

$$
 \begin{aligned}
      |I|+\sum_{i\in I_0}\log|T_i|&\ll_\gamma l^2,\\
      \log|P|+\log(|I|!)&\ll_\gamma l^2\log(2+l).
 \end{aligned}
$$

**Proof.**

1. **Reduction.** In each alternating factor $A_m$ use the subgroup formed by $\lfloor m/5\rfloor$ copies of $A_5$ on disjoint supports. Restricting to the preimage gives the same kernel, and every element of the smaller product still has a lift in $V_s$. It suffices to bound the log order of this product by $O_\gamma(l^2)$. Indeed, this bounds both the number of factors and the sum of the original alternating degrees since $\lfloor m/5\rfloor\ge m/10$. Now use $\log|A_m|\le m\log m$ and $\log(|I|!)\le |I|\log(2+|I|)$. The empty product satisfies the bounds directly.

   In the reduced product, still indexed by $i$, every factor admitting a nontrivial complex representation of degree $b$ satisfies $\log|T_i|\ll\log^2(2b)$ by [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) or the fixed order of $A_5$.

2. **Counting with weights.** Split this product using [three_actions](../4_sections/5_lifting.md#4_sections/5_lifting::lem::three_actions). In each of its three parts we assign labels $E$ of weights $n_E\ge1$ summing to $d$. A factor may have several labels, and several factors may share a label. We show that

   $$
      \sum_{i\ \mathrm{at}\ E}\log |T_i|\ll\log^2(2n_E),
      \qquad w_i=\sum_{E\ \mathrm{at}\ i} n_E\gg\gamma d .
   $$

   The trace gap gives $\|\pi(y)-I\|_2^2\ge 2\gamma d$ for every $1\ne y\in V_{sX^{200}}$. In either of the first two parts with quotient $L/N$, take the derived lifts of [three_actions](../4_sections/5_lifting.md#4_sections/5_lifting::lem::three_actions) for a single factor $T_i$. This is possible by the commutator theorem in [NikolovSegal](../references.md#references::ref::NikolovSegal). On any invariant component whose restricted quotient kills $T_i$ these lifts act trivially, since the restricted kernel has derived length at most $\lceil4\log_2 X\rceil$.

3. **Block permutations.** For each orbit $E$ of $L$ on blocks take $n_E$ to be the sum of their dimensions. Write $L_E,N_E$ for the restricted permutation groups and assign $E$ to all factors surviving in $L_E/N_E$, a coordinate product by [coordinate_kernels](../4_sections/1_setup.md#4_sections/1_setup::lem::coordinate_kernels). For a nonidentity element of $T_i$ the lift moves some blocks, all in assigned orbits. By [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action) a nonidentity element of $V_{sX^{120}}$ has squared displacement at most $4w_i+o(1)$. This proves the weight bound.

   Let the $N_E$-orbits have common size $a$ and number $v$, so $av\le n_E$. The image of $L_E/N_E$ on these orbits is a transitive coordinate product. In this image take a transitive subproduct minimal by inclusion, and add its factors one at a time. At each step the orbit of a fixed point grows by an integer factor $b_j>1$. Indeed, the preceding product is normal and the new factor permutes the old orbits transitively inside the new one. If the orbit did not grow, the remaining commuting factors would achieve transitivity with this factor omitted.

   Each factor used at step $j$ thus has a nontrivial permutation action of degree $b_j$. Their combined log order is $O(\sum_j\log^2 b_j)=O(\log^2 v)$. The remaining image factors centralize a transitive subgroup, so their product acts freely and has order at most $v$.

   Let $W$ be the kernel in $L_E$ of the action on the $v$ orbits. On each $N_E$-orbit $D$ restriction gives a surjection $W/N_E\to W^D/N_E^D$, using superscripts for permutation images. The kernels are conjugate under $L_E/N_E$. They are coordinate subgroups of $W/N_E$ and hence normal in $L_E/N_E$, so they coincide. Their common preimage in $W$ embeds in the product of the soluble groups $N_E^D$. Its image in $W/N_E$ is therefore a soluble normal subgroup, hence trivial.

   For $a>1$ apply [GuralnickMarotiPyber](../references.md#references::ref::GuralnickMarotiPyber) to the transitive normal subgroup $N_E^D$ of $W^D$. This gives $\log|W/N_E|\ll\log^2(2a)$, also valid for $a=1$ when $W=1$. Adding the image estimate proves the first bound at $E$.

4. **Column actions.** Use the blocks themselves, weighted by their dimensions. Assign $E$ to the factors surviving in the quotient $L_E/N_E$ of the actions on the column group $F_E$. Since $|F_E|\le2n_E^2$ by [column_action](../4_sections/3_columns.md#4_sections/3_columns::lem::column_action), the images of at most $\log_2 |F_E|$ generators determine an automorphism. Thus this quotient has log order $O(\log^2(2n_E))$. The derived lift again acts only on assigned blocks. By part 2 of [phase_witness](../4_sections/3_columns.md#4_sections/3_columns::lem::phase_witness) a lift of a nonidentity element yields $2\gamma d\le4w_i+o(1)$.

5. **Central cover.** Pull the representation in [central_cover](../4_sections/5_lifting.md#4_sections/5_lifting::lem::central_cover) back to the external product of its quasisimple groups $M_i$. Take its irreducible summands $E$ with multiplicities and weights $n_E=\dim E$. Assign $E$ to $i$ if $M_i$ acts nontrivially there. For $1\ne y\in M_i$, [unitary_correction](../4_sections/5_lifting.md#4_sections/5_lifting::lem::unitary_correction) gives

   $$
            4w_i\ge\|\omega(y)-I\|_2^2
                       \ge 2\gamma d-O(dX^{-1000}).
   $$

   Each summand is a tensor product of irreducibles. Indeed, the other groups preserve the isotypic spaces of the first, so only one type occurs. Its multiplicity space is simple for the others by Schur's lemma and irreducibility. Repeat on that space. Each nontrivial tensor factor for $M_i$ has dimension $m_i\ge2$ by perfectness. Its endomorphism space gives a nontrivial representation of $T_i$ of degree $m_i^2$, since the center acts by scalars and a perfect group cannot act nontrivially by scalars alone. Thus the first bound at $E$ follows from $\sum_i\log^2 m_i\le\log^2 n_E$.

Multiplying the log order bound at each label by $n_E$ and summing the three lists gives

$$
   \gamma d\sum_i\log|T_i|\ll\sum_E n_E\log^2(2n_E)
                           \le 3d\log^2(2d).
$$

This proves the required estimate for the reduced product. $\blacksquare$
