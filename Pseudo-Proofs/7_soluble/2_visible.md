---
namespace: 7_soluble/2_visible
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../3_sections/1_setup.md
  - ../3_sections/2_blocks.md
  - ../3_sections/3_columns.md
  - ../3_sections/5_lifting.md
  - ../6_local/2_trace.md
---

# Orders of simple factors with short lifts

We bound the sum of the logarithmic orders of the simple factors detected on each component of an action. A fixed trace gap forces each factor to act on components of large total dimension. For a permutation action the components will be the individual orbits.

---

<a id="7_soluble/2_visible::lem::orbit_quotient"></a>`lem::orbit_quotient` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Lemma (A product of simple groups on one orbit).**
Let $L\le\operatorname{Sym}(\Omega)$ be transitive on a nonempty finite set and let $N\triangleleft L$ be soluble. Suppose that $L/N$ is a direct product of nonabelian simple groups, each either nonalternating or isomorphic to $A_5$. Then

$$
                  h(L/N)\ll\log^2(2|\Omega|).
$$

**Proof.**
The $N$-orbits have a common size $a_0$ since $L$ permutes them transitively. Write $v$ for their number and $W$ for the kernel in $L$ of this permutation action. Thus $a_0v=|\Omega|$ and $N\le W$. By [coordinate_kernels](../3_sections/1_setup.md#3_sections/1_setup::lem::coordinate_kernels), $W/N$ is a coordinate subgroup of $L/N$ and $L/W$ identifies with the complementary product.

1. **Action on the orbits.** If $v=1$, then $L/W=1$. For $v>1$ choose a product $C_1\cdots C_t$ of simple factors of $L/W$ minimal by inclusion among the transitive subproducts. Fix an $N$-orbit $D_0$ and denote its orbit under $C_1\cdots C_j$ by $\mathcal O_j$, where $\mathcal O_0=\{D_0\}$. On $\mathcal O_j$ the preceding subproduct is normal in the acting product, so its orbits all have size $|\mathcal O_{j-1}|$. The factor $C_j$ acts transitively on these orbits. Their number is

   $$
                   b_j=\frac{|\mathcal O_j|}{|\mathcal O_{j-1}|}.
   $$

   If $b_j=1$, then $\mathcal O_j=\mathcal O_{j-1}$. Applying the remaining commuting factors to either set gives the full orbit, contradicting minimality. Thus $b_j\ge2$ and $\prod_{j=1}^t b_j=v$.

   The permutation matrices on these $b_j$ points give a nontrivial complex representation of $C_j$. By [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) for nonalternating groups and $|A_5|=60$ for the remaining case,

   $$
        \sum_{j=1}^t h(C_j)\ll\sum_{j=1}^t\log^2 b_j
                              \le \left(\sum_{j=1}^t\log b_j\right)^2
                              =\log^2 v .
   $$

   The product of all other factors centralizes the transitive subproduct. An element in this centralizer fixing one point fixes every point, so is trivial by faithfulness of $L/W$ on the $v$ points. The other factors therefore have combined order at most $v$. This gives $h(L/W)\ll\log^2(2v)$.

2. **Action within an orbit.** For an $N$-orbit $D$ let $W^D,N^D$ be the permutation images on $D$. Each restriction induces a surjection

   $$
                    r_D:W/N\longrightarrow W^D/N^D .
   $$

   Its kernel is a coordinate subgroup of $W/N$ by [coordinate_kernels](../3_sections/1_setup.md#3_sections/1_setup::lem::coordinate_kernels), hence normal in $L/N$. These kernels are conjugate under $L/N$, because the orbits are permuted transitively and $W,N$ are normal in $L$. Thus they coincide.

   The inverse image in $W$ of their common kernel embeds by restriction into $\prod_D N^D$, so is soluble. Its quotient by $N$ is a soluble normal subgroup of $W/N$ and is therefore trivial, since each nonempty coordinate product has a nonabelian simple quotient. Each $r_D$ is consequently an isomorphism.

   If $a_0=1$, then $W=1$. If $a_0>1$, then $1\ne N^D\triangleleft W^D\le\operatorname{Sym}(D)$ and $N^D$ is transitive. By [GuralnickMarotiPyber](../references.md#references::ref::GuralnickMarotiPyber) the product of the orders of the nonabelian composition factors of $W^D/N^D$ is less than $a_0^{\log_2 a_0}$. This product is $|W/N|$ since all the factors are nonabelian. Thus $h(W/N)\ll\log^2(2a_0)$.

Adding the two bounds gives the result. $\blacksquare$

---

<a id="7_soluble/2_visible::lem::visible_size"></a>`lem::visible_size` << [3_sections/1_setup::as::local_data](../3_sections/1_setup.md#3_sections/1_setup::as::local_data), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section), [6_local/2_trace::def::trace_gap](../6_local/2_trace.md#6_local/2_trace::def::trace_gap), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Total order of the lifted factors).**
Assume the local matrix and volume hypotheses<sup>[local_data](../3_sections/1_setup.md#3_sections/1_setup::as::local_data)</sup>. Thus $s\ge1$, $h(V_{sX^{50}})\le X$, and on $V_{sX^{300}}$ the model has dimension $1\le d\le X^3$, error at most $X^{-1000}$ and operator separation at least $10^{-5}$ from the identity on nonidentity elements.

Let $q:J\to P=\prod_{i\in\mathcal I}T_i$ be a surjection from $J\le G$ onto a product of nonabelian simple groups. Suppose we have lifts<sup>[section](../3_sections/1_setup.md#3_sections/1_setup::def::section)</sup> satisfying

$$
  1\in S=S^{-1}\subseteq J\cap V_s,\qquad q(S)=P,\qquad
  U_S=\langle S\rangle\cap\ker q,\qquad
  U_S^{(a_X)}=1,\qquad a_X=\lceil4\log_2 X\rceil .
$$

There is no further order bound on the ambient group or derived length bound on $\ker q$. Write $\mathcal I_0$ for the indices of factors not isomorphic to any alternating group and $T_i\simeq A_{m_i}$ with $m_i\ge5$ for the others. Put

$$
   l=\log(2d),\qquad
   B(P)=|\mathcal I|+\sum_{i\in\mathcal I_0}h(T_i)
                       +\sum_{i\in\mathcal I\setminus\mathcal I_0}m_i .
$$

Then

$$
    h(T_i)\ll l^2\quad(i\in\mathcal I_0),\qquad
    B(P)\ll d,\qquad
    h(P)+\log(|\mathcal I|!)\ll d l .
$$

If in addition the model has a fixed trace gap<sup>[trace_gap](../6_local/2_trace.md#6_local/2_trace::def::trace_gap)</sup> $\gamma>0$ on $V_{sX^{200}}$, then

$$
      B(P)\ll_\gamma l^2,\qquad
      h(P)+\log(|\mathcal I|!)\ll_\gamma l^2\log(2+l).
$$

**Proof.**

1. **Reduction of the alternating factors.** The empty product satisfies all conclusions. Otherwise replace each $A_{m_i}$ by $\lfloor m_i/5\rfloor$ copies of $A_5$ on disjoint sets of five letters. Keep every nonalternating factor. Denote the resulting subgroup by $P_0=\prod_{\nu\in\mathcal K}\widetilde T_\nu$ and set $H_0=h(P_0)$. We have

   $$
      H_0=\sum_{i\in\mathcal I_0}h(T_i)
              +(\log60)\sum_{i\in\mathcal I\setminus\mathcal I_0}\lfloor m_i/5\rfloor.
   $$

   Each original factor contributes at least $\log2$ and $\lfloor m_i/5\rfloor\ge m_i/10$. Consequently $B(P)\ll H_0$. Since $h(A_m)\le m\log m$ and $\log(r!)\le r\log(2+r)$ for integers $r\ge0$, it follows that

   $$
               h(P)+\log(|\mathcal I|!)\ll H_0\log(2+H_0).
   $$

   Take $S_0=S\cap q^{-1}(P_0)$. By [lift_kernel](../3_sections/1_setup.md#3_sections/1_setup::lem::lift_kernel), the restriction of $q$ to $\langle S_0\rangle$ is onto $P_0$, the lifts in $S_0$ still cover every element, and $U_{S_0}^{(a_X)}=1$. We use these lifts for the rest of the proof.

2. **Components and lifts.** Apply [three_actions](../3_sections/5_lifting.md#3_sections/5_lifting::lem::three_actions) to $P_0$. Its factors split into the products detected by block permutations, by actions on columns, and by a central cover. For the first action take the orbits of blocks as components $E$, with $n_E$ the sum of the dimensions of all blocks in the orbit. For the second take the individual blocks $E$ with their dimensions $n_E$. For the third take the irreducible summands $E$ of the representation, counting multiplicities, with $n_E=\dim E$. Each list has total dimension $d$.

   Write $\mathcal K_E$ for the indices detected on $E$ and $w_\nu=\sum_{E:\nu\in\mathcal K_E}n_E$. We will prove the bounds

   <a id="7_soluble/2_visible::ineq::component_bounds"></a>`ineq::component_bounds (?)`
   $$
      \sum_{\nu\in\mathcal K_E}h(\widetilde T_\nu)\ll\log^2(2n_E),\qquad
      w_\nu\ge1,\qquad
      w_\nu\ge\gamma d/4\quad\text{in the trace gap case}.
   $$

   In that case every $1\ne x\in V_{sX^{200}}$ satisfies

   $$
       \|\pi(x)-I\|_2^2=2d-2\operatorname{Re}\operatorname{tr}\pi(x)
                              \ge2\gamma d
   $$

   in the unnormalized Hilbert–Schmidt norm<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>.

   For each of the first two actions write $L,N$ for the corresponding finite group and normal subgroup from [three_actions](../3_sections/5_lifting.md#3_sections/5_lifting::lem::three_actions). Thus $N^{(a_X)}=1$ and $L/N$ is the corresponding product of simple groups. For a component $E$ write $L_E,N_E$ for the images upon restriction. The map $L/N\to L_E/N_E$ is onto. By [coordinate_kernels](../3_sections/1_setup.md#3_sections/1_setup::lem::coordinate_kernels) its image identifies with the product of the factors it maps nontrivially. Let $\mathcal K_E$ consist of their indices.

   For one factor $\widetilde T_\nu\le L/N$ let $L_\nu$ be its full inverse image in $L$. Every element of $\widetilde T_\nu$ is a commutator in this factor by [NikolovSegal](../references.md#references::ref::NikolovSegal). Thus for $1\ne t\in \widetilde T_\nu$ the final assertion of [three_actions](../3_sections/5_lifting.md#3_sections/5_lifting::lem::three_actions) gives a lift $y\in V_{sX^{20}}$ whose action belongs to $L_\nu^{(a_X)}$ and represents $t$. In the column case $y$ also belongs to $\mathcal W$<sup>[test_domain](../3_sections/3_columns.md#3_sections/3_columns::def::test_domain)</sup>.

   If $\nu\notin\mathcal K_E$, then $L_\nu$ restricts into $N_E$ and the action of $y$ restricts into $N_E^{(a_X)}=1$. The action of $y$ is nontrivial since its class is $t$. A permutation is determined by its restrictions to all orbits, and an element of the product of column action groups by all its coordinates. Hence at least one component detects $\nu$, giving $w_\nu\ge1$.

3. **Block permutations.** For a block orbit $E$, the group $L_E$ is transitive on at most $n_E$ blocks, $N_E$ is soluble, and $L_E/N_E$ is a product of the indicated reduced factors. By [orbit_quotient](#7_soluble/2_visible::lem::orbit_quotient),

   $$
        \sum_{\nu\in\mathcal K_E}h(\widetilde T_\nu)=h(L_E/N_E)\ll \log^2(2n_E).
   $$

   The lift $y$ above has nonidentity permutation $\sigma(y)$, and the sum of the dimensions of the blocks it moves is at most $w_\nu$. Since $sX^{20}\le sX^{90}$, [block_action](../3_sections/2_blocks.md#3_sections/2_blocks::lem::block_action) gives a nonidentity commutator $x\in V_{sX^{120}}$ with $\|\pi(x)-I\|_2^2\le4w_\nu+o(1)$. With a trace gap we obtain $2\gamma d\le4w_\nu+o(1)$, giving $w_\nu\ge\gamma d/4$ for sufficiently large $X$ since $\gamma$ is fixed and $d\ge1$.

4. **Column actions.** By [column_action](../3_sections/3_columns.md#3_sections/3_columns::lem::column_action), on an individual block $E$ we have $L_E\le\operatorname{Aut}(F_E)$ with $|F_E|\le2n_E^2$. Hence

   $$
        \sum_{\nu\in\mathcal K_E}h(\widetilde T_\nu)=h(L_E/N_E)
                    \le h(\operatorname{Aut}(F_E))\ll\log^2(2n_E).
   $$

   Here $\theta(y)\ne1$, and $\theta_E(y)=1$ on every block with $\nu\notin\mathcal K_E$. Part 2 of [phase_witness](../3_sections/3_columns.md#3_sections/3_columns::lem::phase_witness) supplies a nonidentity element $x\in V_{sX^{70}}$ with $\|\pi(x)-I\|_2^2\le4w_\nu+o(1)$. Again $w_\nu\ge\gamma d/4$ in the trace gap case.

5. **Central cover.** By [three_actions](../3_sections/5_lifting.md#3_sections/5_lifting::lem::three_actions), the third product has commuting quasisimple groups $M_\nu$ with $M_\nu/Z(M_\nu)\simeq \widetilde T_\nu$. Their product $M\subseteq V_{sX^{23}}$ carries a faithful unitary representation $\omega$ of dimension $d$ by [central_cover](../3_sections/5_lifting.md#3_sections/5_lifting::lem::central_cover).

   Pull it back along the multiplication map from the external direct product of the $M_\nu$ to $M$. Its orthogonal decomposition into irreducibles exists since orthogonal complements of invariant spaces are invariant. Let $\mathcal K_E$ consist of the $\nu$ for which $M_\nu$ acts nontrivially on $E$.

   Each $E$ is a tensor product of irreducible representations of the individual groups. To see this, restrict to the first group $M_\nu$ and choose one irreducible subspace $U$. All other groups commute with the first, so the sum of all copies of $U$ is invariant under the product and equals $E$. An intertwiner between irreducibles is zero or an isomorphism by its kernel and image, and an intertwining endomorphism is scalar by taking an eigenspace. Projecting the copies of $U$ onto each irreducible summand for $M_\nu$ shows that every such summand is isomorphic to $U$. Thus evaluation identifies

   $$
             U\otimes\operatorname{Hom}_{M_\nu}(U,E)\simeq E
   $$

   since each summand in a fixed irreducible decomposition for $M_\nu$ contributes a one-dimensional space of intertwiners. The remaining groups act on the second factor by composition on the output. That factor must be irreducible for them, since any nonzero proper invariant subspace would give one in $E$. Repeating this argument gives the tensor product description.

   For fixed $E$, a nontrivial tensor factor for $M_\nu$ has dimension $r_\nu\ge2$ by perfectness. The center acts by scalars, so the conjugation action on the endomorphisms descends to $\widetilde T_\nu$. This action is nontrivial, since a matrix commuting with every endomorphism is scalar and a perfect group acting by scalars acts trivially. Its degree is $r_\nu^2$ and $\log(2r_\nu^2)\le3\log r_\nu$. By [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) and again the fixed order of $A_5$,

   $$
       \sum_{\nu\in\mathcal K_E} h(\widetilde T_\nu)
           \ll\sum_{\nu\in\mathcal K_E}\log^2 r_\nu
           \le\left(\sum_{\nu\in\mathcal K_E}\log r_\nu\right)^2
           =\log^2 n_E .
   $$

   Every $M_\nu$ acts nontrivially somewhere by faithfulness on $M$, so $w_\nu\ge1$. For $1\ne y\in M_\nu$ the operator $\omega(y)-I$ vanishes on summands outside the components detecting $\nu$ and has norm at most two. By [unitary_correction](../3_sections/5_lifting.md#3_sections/5_lifting::lem::unitary_correction) its trace differs from that of $\pi(y)-I$ by $O(dX^{-1000})$. In the trace gap case $y\in V_{sX^{23}}\subseteq V_{sX^{200}}$ gives

   $$
      4w_\nu\ge\|\omega(y)-I\|_2^2
                  =2d-2\operatorname{Re}\operatorname{tr}\omega(y)
                  \ge 2\gamma d-O(dX^{-1000}).
   $$

   This gives the required lower bound for $w_\nu$.

6. **Summation.** By [component_bounds](#7_soluble/2_visible::ineq::component_bounds) every factor occurs at least once. Thus $h(\widetilde T_\nu)\ll\log^2(2d)$ by a single component, giving the asserted individual bound for the original nonalternating factors. Across all three lists $\sum_E n_E\le3d$. For $n\ge1$, Cauchy–Schwarz gives

   $$
       \log^2(2n)=\left(\int_1^{2n}\frac{\mathrm dt}{t}\right)^2
                   \le(2n-1)\int_1^{2n}\frac{\mathrm dt}{t^2}\le2n.
   $$

   Consequently

   $$
       H_0\le\sum_E\sum_{\nu\in\mathcal K_E}h(\widetilde T_\nu)
              \ll\sum_E \log^2(2n_E)\ll d .
   $$

   With a fixed trace gap, weighting by dimension gives

   $$
      \frac{\gamma d}{4}H_0
         \le\sum_{\nu\in\mathcal K}w_\nu h(\widetilde T_\nu)
         =\sum_E n_E\sum_{\nu\in\mathcal K_E} h(\widetilde T_\nu)
         \ll\sum_E n_E\log^2(2n_E)\le3d l^2.
   $$

   Hence $H_0\ll_\gamma l^2$ in this case. Substitution into the estimates from the reduction gives both bounds on $B(P)$ and on $h(P)+\log(|\mathcal I|!)$. $\blacksquare$
