---
namespace: 23_return/7_successor
imports:
  - ../22_caps/1_windows.md
  - ../22_caps/7_activity.md
  - ../6_diameter/1_record.md
  - 4_return.md
  - 5_layers.md
  - 6_reset.md
---

# Centralizers along the successive deletions

Use the two systems of subgroups<sup>[layers](5_layers.md#23_return/5_layers::def::layers)</sup> under the alternating diameter bound<sup>[alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)</sup>, with $a=\Gamma/E$. We use $x^g=gxg^{-1}$, $[u,x]=uxu^{-1}x^{-1}$ and $\partial Y=Y^{-1}Y$. The centralizer activity of the original $B$<sup>[activity](../22_caps/7_activity.md#22_caps/7_activity::def::activity)</sup> applies to the fixed $p_0\in\partial B_2\subseteq\partial B$.

---

<a id="23_return/7_successor::lem::step"></a>`lem::step` << [23_return/5_layers::def::layers](5_layers.md#23_return/5_layers::def::layers), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)

**Lemma (An element in every center up to the selected index).**
For $0\le j\le i$ we have $\mathcal U_j\ne\varnothing$.

**Proof.**

1. **The next centralizer test.** The element $p_0$ commutes with $\mathcal D$ and $F'_0$ by [stable](5_layers.md#23_return/5_layers::lem::stable), so it belongs to $\mathcal U_0$. Let $j<i$ and suppose $\mathcal U_j\ne\varnothing$. Put $\Sigma'=\mathcal D\cup F'_{j+1}$.

   Test $u\in\mathcal U_j$ by asking whether it commutes with all $p_0^g$, $g\in(\Sigma')^{n_0}$. If it does, [truncate](5_layers.md#23_return/5_layers::lem::truncate) gives $u\in C_T(N'_{j+1})$. As $u\in N'_j\subseteq N'_{j+1}$ and $F'_j\subseteq F'_{j+1}$, this implies $u\in\mathcal U_{j+1}$.

2. **A class of differences in the old subgroup.** For a failure fix $g$ with $[g^{-1}ug,p_0]\ne1$. We have
   $z=g^{-1}ug\in V_{(4n_0+2)R_*}\subset V_{R_l}\subseteq J_{\rm loc}$. Use [activity](../22_caps/7_activity.md#22_caps/7_activity::def::activity) to obtain $U\in\mathscr Y$ meeting each left coset of $C_T(z)$ in proportion less than $e^{-a}$. Fix $x_*\in U$, set $c_x=x_*^{-1}x\in\mathcal D$ for $x\in U$, and delete the occurrences of $F'_{j+1}$ in a chosen expression of $g$ to obtain $g^\circ$. A letter in both sets may be assigned either role. Form

   $$
                    w_x=c_x^g(c_x^{g^\circ})^{-1}.
   $$

   Deleting those same occurrences and their inverses leaves the identity. The word has length at most $4n_0+2$, and the deleted letters have displacement at most $s_c$ on $J_{j+1}$. Thus $r_{J_{j+1}}(w_x)\le v s_c$ by [delete](4_return.md#23_return/4_return::lem::delete). All $w_x$ are in $H_i\cap V_{vR_*/4}$ since each letter belongs to $H_i\cap V_{2R_*}$ and $n_0=o(v)$.

   Right multiplication by $(c_x^{g^\circ})^{-1}\in H'_j$ preserves the left coset of $H'_j$. If the elements $c_x^g$ met at least $e^{m_1}$ such cosets, take the corresponding $w_x$ for one representative of each coset.

   By [both](5_layers.md#23_return/5_layers::lem::both) and [overlap](4_return.md#23_return/4_return::lem::overlap) the set would have a pair with left difference in $F'_j\subseteq H'_j$, impossible. Restrict to the largest class $U'\subseteq U$, costing at most $m_1$ in log size, so that all differences $(y^{-1}x)^g$ from this class belong to $H'_j$.

3. **Displacement of the commutators.** The elements $c_x^g$ from $U'$ meet at least $e^{a-m_1}$ distinct left cosets of $C_T(u)$, since two are in the same coset precisely when $y^{-1}x\in C_T(z)$. Take one element per coset as $\mathcal X$. These elements lie in $V_{v^{1/3}R_*}$ by [long](5_layers.md#23_return/5_layers::def::long), and $a-m_1\ge4m_1$. For $x,y\in U'$ the commutator

   $$
                        [u,(y^{-1}x)^g]
   $$

   has an expression of length at most $4n_0+4$ using the single letter $y^{-1}x\in\mathcal D$ and its inverse. Delete the indicated $F'_{j+1}$ letters and also $u,u^{-1}$ if $u\in F'_j$. If $u=p_0$ is retained, it commutes with $\mathcal D$, so in either case the remaining word is the identity.

   Every deleted letter has displacement at most $s_c$ on $J_{j+1}$. Thus [delete](4_return.md#23_return/4_return::lem::delete) gives the displacement condition of [reset](6_reset.md#23_return/6_reset::lem::reset). The latter lemma supplies a successful test. This proves the induction. $\blacksquare$

---

<a id="23_return/7_successor::lem::endpoint"></a>`lem::endpoint` << [23_return/5_layers::def::layers](5_layers.md#23_return/5_layers::def::layers), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)

**Lemma (The index precedes the empty mask).**
We have $i<\ell$.

**Proof.**
Suppose $i=\ell$. By [step](#23_return/7_successor::lem::step) we may apply [reset](6_reset.md#23_return/6_reset::lem::reset) to $\mathcal U_\ell$. Use the test of commuting with all $\omega(p_0)$, $\omega\in\Omega^{n_0}$. No $u\in\mathcal U_\ell$ can pass. Indeed [truncate](5_layers.md#23_return/5_layers::lem::truncate) then gives commutation with the entire orbit of $\langle\Omega\rangle$. This orbit generates $T$ since it contains the inner conjugacy class of a nonidentity element, and $T$ is nonabelian simple.

For a failure take $\omega$ with $[\omega^{-1}(u),p_0]\ne1$. Then $\omega^{-1}(u)\in V_{2R_*+c_0 n_0}\subseteq J_{\rm loc}$ by [detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data). Obtain $U\in\mathscr Y$ from [activity](../22_caps/7_activity.md#22_caps/7_activity::def::activity) for this test and fix $x_*\in U$. All $\omega(x_*^{-1}x)$, $x\in U$, belong to $V_{r_*+c_0 n_0}\subseteq V_{2R_0}$ since $n_0=o(r_*)$. This ball equals $F_\ell(R_0)$, so these elements lie in $H_\ell=H'_\ell$.

Their left cosets of $C_T(u)$ number at least $e^a$ by the activity bound, exactly by pulling the equality of two cosets back through $\omega$. Take one representative from each coset. The displacement test of [reset](6_reset.md#23_return/6_reset::lem::reset) is automatic since $J_\ell^+=0$, and $a\ge4m_1$. Hence a successful test must exist, a contradiction. Only elements of $T$ were entered into either model. $\blacksquare$

---

<a id="23_return/7_successor::def::crossing"></a>`def::crossing` << [23_return/5_layers::def::layers](5_layers.md#23_return/5_layers::def::layers)

**Definition (Alphabet at the next index).**
When $i<\ell$ put

$$
       \Sigma=\mathcal D\cup F_{i+1}(R_0),\qquad
                     L_+=\langle\Sigma\rangle=H_{i+1}.
$$

Thus $1\in\Sigma=\Sigma^{-1}\subseteq V_{2R_0}$, and $h(L_+\cap V_L)>4\Gamma$ by maximality of $i$.

---

<a id="23_return/7_successor::lem::common"></a>`lem::common` << [def::crossing](#23_return/7_successor::def::crossing), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)

**Lemma (One centralizer for the whole ball of shifts).**
There is $u\in\mathcal U_i$ with

$$
              \log|\{x C_T(u):x\in\Sigma^{3s+3}\}|<10m_0.
$$

**Proof.**
Apply [reset](6_reset.md#23_return/6_reset::lem::reset) using [step](#23_return/7_successor::lem::step) and [endpoint](#23_return/7_successor::lem::endpoint). If the asserted test fails at $u$, take one $x\in\Sigma^{3s+3}$ per left coset in question, and fix expressions in $\Sigma$. From such an expression remove all occurrences assigned to $F_{i+1}(R_0)$, leaving a word $x^\circ$ in $\mathcal D$. Then $w_x=x(x^\circ)^{-1}$ lies in $V_{4(3s+3)R_0}\subseteq V_{vR_0/4}$. By [delete](4_return.md#23_return/4_return::lem::delete),

$$
                   r_{J_{i+1}}(w_x)\le 2(3s+3)s_c+o(s_c)\le v s_c.
$$

The left cosets $w_xH_i$ and $xH_i$ agree. Hence the $x$ occupy fewer than $e^{m_0}$ left cosets of $H_i$, by applying [overlap](4_return.md#23_return/4_return::lem::overlap) to one $w_x$ per such coset, this time with $T,R_0,m_0$ from [both](5_layers.md#23_return/5_layers::lem::both).

The resulting left difference in $F_i(R_0)$ would belong to $H_i$. Choose the largest class of the $x$ to obtain $\mathcal X$. It has log size at least $9m_0\ge4m_1$, since $m_1\le3m_0/4$. Its elements belong to $V_{v^{1/3} R_*}$ and its differences belong to $H_i=H'_i$.

For $x,y\in\mathcal X$ write $[u,y^{-1}x]$ using these original expressions. This word has length at most $4(3s+3)+2=o(v)$, with each letter in $V_{2R_*}$. Remove occurrences assigned to $F_{i+1}(R_0)$ and, when $u\in F'_i$, remove the two occurrences of $u^{\pm1}$ as well.

These last letters may use the larger radius $2R_*$, but still have displacement at most $s_c$ on $J_{i+1}$. If kept, they are $p_0^{\pm1}$ and commute with $\mathcal D$. The result is the identity, so [delete](4_return.md#23_return/4_return::lem::delete) proves the required displacement bound. This gives all the failure data of [reset](6_reset.md#23_return/6_reset::lem::reset), which proves the claim. $\blacksquare$
