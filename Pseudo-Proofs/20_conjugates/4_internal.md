---
namespace: 20_conjugates/4_internal
imports:
  - ../5_diameter/2_socle.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/1_generation.md
  - ../11_residuals/2_quotients.md
  - ../11_residuals/3_normal.md
  - ../11_residuals/4_tests.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
  - ../12_states/3_disjoint.md
  - ../12_states/4_sparse.md
  - ../18_freezing/4_records.md
  - ../19_paths/5_setting.md
  - 3_lists.md
---

# Projection of an intersection of conjugate tables

Continue under [active](../19_paths/5_setting.md#19_paths/5_setting::as::active). We use $A$ for an auxiliary table generating a subgroup $L$ of the current quotient $Q$. The centralizer tests in $L$ will select a list of conjugators after the intersection to be projected has been fixed.

---

<a id="20_conjugates/4_internal::lem::records"></a>`lem::records` << [19_paths/5_setting::as::active](../19_paths/5_setting.md#19_paths/5_setting::as::active), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [11_residuals/2_quotients::def::limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [12_states/3_disjoint::def::disjoint](../12_states/3_disjoint.md#12_states/3_disjoint::def::disjoint)

**Lemma (Recording cosets and conjugates).**
Let $A=A^{-1}\ni1$ have original lengths at most $2P^5$ and $f_A=h(A)\ge f/(2M)$. Let $L=\langle A\rangle$. Suppose there is no pair $x,y$ disjoint in $L$ with $x\in A^{4M+12}$ and $|y|\le P^6$.

Fix a symmetric table $1\in T_1\subseteq A^{2M+6}$ and set $J_1=\langle T_1\rangle$. Suppose that for every $G_0\subseteq A^M$ with $|G_0|\le M$ there exists $V\subseteq A^6$ such that

$$
          h(V)\ge f_A/(2M),\qquad V^g\subseteq T_1\quad(g\in G_0).
$$

Then

$$
                h(\rho_{J_1}(T_1))\ge f_A/(2M^2)\ge f/(4M^3).
$$

**Proof.**

1. **Choosing a list for a given element.**
   For any $1\ne z\in L$ of original length at most $P^6$, apply [orbit](../11_residuals/4_tests.md#11_residuals/4_tests::lem::orbit) with letters $A$, seed $z$ and candidates $A^{4M+12}$. The candidates have original lengths at most $(4M+12)2P^5<P^6$ by [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit) and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Take the inverses of the fewer than $M$ supplied conjugators and adjoin $1$ to obtain $G_0\subseteq A^M$ with $|G_0|\le M$.

   For $x\in A^{4M+12}$, the conditions $[x^g,z]=1$ for $g\in G_0$ say that $x$ commutes with the selected $z^{g^{-1}}$, hence with all of $z^L$. This implies $[x^L,z]=1$ by conjugating the relations back. Were $x\ne1$, we would have a [disjoint](../12_states/3_disjoint.md#12_states/3_disjoint::def::disjoint) pair in $L$, contrary to the hypothesis. Thus for every $x\in A^{4M+12}$,

   <a id="20_conjugates/4_internal::eq::detection"></a>`eq::detection`
   $$
      [x^g,z]=1\ \text{for every }g\in G_0
                    \quad\Longrightarrow\quad x=1 .
   $$

   This choice of $G_0$ uses only the original length bound on $z$, with no requirement on its word length in $A$.

2. **Excluding a subgroup in the small factor class.**
   Put $\sigma=f_A/(2M)$. Since $f\ge b_*$ by [large](../19_paths/5_setting.md#19_paths/5_setting::as::large) and $M=O(W)$, [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) gives

   $$
             \frac{\sigma}{W^5}\ge\frac{f}{4M^2 W^5}\longrightarrow\infty .
   $$

   Suppose $J_1\in\mathcal C$. Put $J_{\mathrm{rad}}=\operatorname{Rad}J_1$, its soluble radical<sup>[socle](../5_diameter/2_socle.md#5_diameter/2_socle::def::socle)</sup>. Every member of $T_1$ has original length at most $(2M+6)2P^5<P^6$. Thus [radical_bound](../11_residuals/3_normal.md#11_residuals/3_normal::lem::radical_bound) gives $h(J_1/J_{\mathrm{rad}})\ll W^2\log(2W)$. Taking $G_0=\{1\}$ in the hypothesis gives $h(T_1)\ge\sigma$. Two distinct members of $T_1$ therefore belong to one coset of $J_{\mathrm{rad}}$, so

   $$
             S_1=J_{\mathrm{rad}}\cap T_1^{-1}T_1\ne\{1\}.
   $$

   Apply [freezing](../18_freezing/4_records.md#18_freezing/4_records::lem::freezing) with this $A$ and $T_1$. It gives one $1\ne z\in L$ with $|z|\le P^6$ and $h(z^{S_1})\ll W^3$. The estimate holds on the entire $S_1$. Choose $G_0$ for this $z$ by step 1 and then choose the corresponding $V$ in the hypothesis.

   For $u\in V$ first record all cosets $u^gJ_{\mathrm{rad}}$ for $g\in G_0$. Fix one representative $u_*$ of each record class in $V$. Within each class also record $z^{s_g(u)}$ for all $g\in G_0$, where

   $$
                    s_g(u)=(u_*^g)^{-1}u^g=(u_*^{-1}u)^g\in S_1 .
   $$

   Membership follows from equality of the cosets and from $u_*^g,u^g\in T_1$. If $u,u'$ have both records equal, then $s_g(u)^{-1}s_g(u')=(u^{-1}u')^g$ centralizes $z$ for every $g$. Since $u^{-1}u'\in A^{12}$, [detection](#20_conjugates/4_internal::eq::detection) gives $u=u'$.

   Counting the first records and the possible second records within each class now gives

   $$
      \sigma\le h(V)\le |G_0|\big(h(J_1/J_{\mathrm{rad}})+h(z^{S_1})\big)
                        \ll M\big(W^2\log(2W)+W^3\big)\ll W^4 .
   $$

   This contradicts the lower bound on $\sigma/W^5$.

3. **Recording the projection.**
   Thus $J_1\notin\mathcal C$ and $\mathcal P(J_1)\ne1$ by [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality). We have $h(J_1)<Y$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Apply [generation](../11_residuals/1_generation.md#11_residuals/1_generation::lem::generation) directly to $J_1$ with alphabet $T_1$. We may choose $1\ne z_1\in\mathcal P(J_1)$ with

   $$
             |z_1|\le (2M+6)2P^5Y^{O(1)}\le P^6 .
   $$

   Use step 1 for $z_1$ and take a new $V$ for the resulting $G_0$. This time record just the values $\rho_{J_1}(u^g)$ for $g\in G_0$. These are defined because $u^g\in T_1$. For two elements with equal records,

   $$
              (u^{-1}u')^g\in\ker\rho_{J_1}
                               = C_{J_1}(\mathcal P(J_1))
                            \qquad(g\in G_0)
   $$

   by [projection](../12_states/1_state.md#12_states/1_state::lem::projection). Hence these conjugates commute with $z_1$ and [detection](#20_conjugates/4_internal::eq::detection) again gives $u=u'$. Consequently $\sigma\le h(V)\le M h(\rho_{J_1}(T_1))$, which proves the claimed bounds. $\blacksquare$

---

<a id="20_conjugates/4_internal::lem::advance"></a>`lem::advance` << [19_paths/5_setting::as::active](../19_paths/5_setting.md#19_paths/5_setting::as::active), [20_conjugates/3_lists::def::lists](3_lists.md#20_conjugates/3_lists::def::lists), [20_conjugates/3_lists::def::passages](3_lists.md#20_conjugates/3_lists::def::passages)

**Lemma (Advancing the centralizer tests).**
Suppose $0\le i<m$ and both $\mathsf T_i$ and $\mathsf S_i$ hold. Then either $\mathsf D$ holds or $\mathsf T_{i+1}$ holds.

**Proof.**

1. **Testing for a disjoint pair in a subgroup.**
   Fix $F\in\mathcal L_{m-i}$ and put

   $$
      A=B_i(F),\qquad f_A=h(A),\qquad L=\langle A\rangle,\qquad
      T^+=E_{i+1}(F)\cap A^{2b_0+6}
   $$

   with $b_0$ as in [radii](../11_residuals/4_tests.md#11_residuals/4_tests::def::radii). By [temporary](3_lists.md#20_conjugates/3_lists::lem::temporary),

   $$
        f_A\ge f/(2M),\qquad C_Q(\mathcal P(L))\cap q(\Omega_{P^6})=\{1\}.
   $$

   The tables $A,T^+$ are symmetric and contain $1$ by [bounds](3_lists.md#20_conjugates/3_lists::lem::bounds). The same lemma and $8b_0\le\lceil R^{30}\rceil$ give $A^{8b_0}\subseteq D_{R^{1200}}$ with original lengths at most $2P^5$.

   If there is a pair $x,y$ disjoint in $L$<sup>[disjoint](../12_states/3_disjoint.md#12_states/3_disjoint::def::disjoint)</sup> with $x\in A^{4M+12}$ and $|y|\le P^6$, apply [internal](../12_states/3_disjoint.md#12_states/3_disjoint::prop::internal). This uses $H_L=q^{-1}(L)$ first, then $H'=q_L^{-1}(L')$ for the subgroup $L'$ generated by the new table in $Q_L$. Both passages use generators with representatives of length at most $2P^5$.

   The final table has logarithmic size at least $f_A/(2M)\ge f/(4M^2)$. Every member lifts in $H'$ at length at most $2P^5$ with image under $q$ in $A^{8b_0}$. The subgroup certificate for $H'$ is at $H_L$. These are all the requirements of [passages](3_lists.md#20_conjugates/3_lists::def::passages), giving $\mathsf D$.

2. **Fixing the intersection.**
   Assume from now on that there is no such pair. If $C_Q(\mathcal P(\langle T^+\rangle))$ contains no nonidentity element of original length at most $P^6$, then the same holds for $C_Q(\mathcal P(\langle E_{i+1}(F)\rangle))$ by inclusion and [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality). This proves the test for $F$ at level $i+1$.

   Otherwise choose a nonidentity $z\in C_Q(\mathcal P(\langle T^+\rangle))$ of original length at most $P^6$. Step 1 gives $[z,\mathcal P(L)]\ne1$. Apply [external](../12_states/4_sparse.md#12_states/4_sparse::lem::external) with the alphabet $A$, allowing $z$ outside $L$. We obtain

   $$
       1\in D_z\subseteq A^{O(W^4)},\qquad
       |D_z|\ll W^8\log(2W),\qquad K_z=\langle z^{D_z}\rangle\notin\mathcal C
   $$

   with the displayed generators of $K_z$ of original lengths at most $P^9$. Form the symmetric table containing $1$ given by

   $$
           T_1=A^{2M+6}\cap\bigcap_{a\in D_z}(T^+)^a,\qquad J_1=\langle T_1\rangle .
   $$

   By [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality), for each $a\in D_z$ we have

   $$
        \mathcal P(J_1)\le \mathcal P(\langle T^+\rangle)^a .
   $$

   Thus $z^a$ centralizes $\mathcal P(J_1)$, and $K_z$ is a subgroup certificate<sup>[certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate)</sup> at $H$ for $H_{J_1}$ since $q(D_{J_1})=\mathcal P(J_1)$ by [projection](../12_states/1_state.md#12_states/1_state::lem::projection).

3. **Choosing the shifted tables.**
   With $T_1$ now fixed, take any $G_0\subseteq A^M$ with $|G_0|\le M$. Use

   $$
                     G_*=D_z^{-1}(G_0\cup\{1\}).
   $$

   Each member has $A$-length at most $O(W^4)+M\le b_0$ by [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit), and

   $$
                |G_*|\le|D_z|(M+1)\ll W^9\log(2W)=o(W^{11}).
   $$

   Apply [temporary](3_lists.md#20_conjugates/3_lists::lem::temporary) for this $G_*$. It gives $V\subseteq A^6$ with $h(V)\ge f_A/(2M)$ such that, for $u\in V$, $g\in G_0$ and $a\in D_z$,

   $$
             (u^g)^{a^{-1}}=u^{a^{-1}g}\in T^+ .
   $$

   Since also $u^g\in A^{2M+6}$, we have $V^g\subseteq T_1$ for all $g\in G_0$. This verifies the hypothesis of [records](#20_conjugates/4_internal::lem::records) for every $G_0$ and gives $h(\rho_{J_1}(T_1))\ge f/(4M^3)$.

   We have $2M+6\le8b_0$, so $T_1$ lies in the ball of step 1 and has representatives of length at most $2P^5$. They belong to the full inverse image $H_{J_1}$ by [passage](../12_states/1_state.md#12_states/1_state::def::passage). The table $\rho_{J_1}(T_1)$ generates $Q_{J_1}$, and the certificate from step 2 now gives $\mathsf D$ with one passage.

   We have therefore proved that unless $\mathsf D$ holds, the test at level $i+1$ holds for every $F\in\mathcal L_{m-i}$. This is exactly $\mathsf T_{i+1}$ by [lists](3_lists.md#20_conjugates/3_lists::def::lists). $\blacksquare$
