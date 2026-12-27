---
namespace: 21_closures/6_axis_depth
imports:
  - ../17_shifts/1_soluble.md
  - ../18_phases/1_data.md
  - ../18_phases/9_hall.md
  - ../19_nilpotent/10_orbits.md
  - ../19_nilpotent/6_corrections.md
  - ../19_nilpotent/9_axes.md
  - ../1_foundations/1_notation.md
  - ../20_rectangles/3_potential.md
  - ../20_rectangles/4_axes.md
  - ../20_rectangles/5_corrections.md
  - ../4_sections/2_blocks.md
  - ../7_local/2_trace.md
  - ../8_soluble/1_extraction.md
  - 3_graph.md
  - 4_witness.md
  - 5_columns.md
---

# A low derived length after restricting a rectangle

Fix the diagonal basis and the potential<sup>[rectangle](../20_rectangles/3_potential.md#20_rectangles/3_potential::def::rectangle)</sup> once for the original table. For a tuple of shifts we construct two local permutation actions. The first yields a preliminary derived length bound, and the second has short abelian witnesses. Both may depend on the tuple.

---

<a id="21_closures/6_axis_depth::as::shift_data"></a>`as::shift_data` << [20_rectangles/3_potential::as::matrix_data](../20_rectangles/3_potential.md#20_rectangles/3_potential::as::matrix_data), [20_rectangles/3_potential::def::rectangle](../20_rectangles/3_potential.md#20_rectangles/3_potential::def::rectangle), [21_closures/3_graph::as::block_model](3_graph.md#21_closures/3_graph::as::block_model), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Assumption (One tuple of shifts).**
Use the parameters $X,K,t,W_+,f,d,B,b,q$ of the product matrix assumption. Put $R=\lceil\exp(3W_+)\rceil$, $W'=\log R$. Suppose $B$ is pairwise commuting in a group $T$ with $\log|T|\le X$. Take $a\ge1$, $B\subseteq V_a$ and $l\ge1$ elements $g_i\in V_a$ with

$$
      Y=\bigcup_{i=1}^l D(B)^{g_i}\subseteq V_a,\qquad
      H=\langle Y\rangle,\qquad
      \log|H/\operatorname{Rad}H|\ll_\gamma K^4 .
$$

Assume a local unitary model $\pi$ on $V_{aX^{4401}}$ of dimension $d$, error at most $X^{-1000}$ and fixed trace gap $0<\gamma\le1/10$. Its restriction to $H$ gives the model on the letter ball. Use $U(\mathbf x)=\pi(\prod_i x_i)$ and any fixed diagonal unitaries $\Delta(x)$ with $\|\Delta(x)-\pi(x)\|\le X^{-340}$. These exist by [diagonal_approximation](../4_sections/2_blocks.md#4_sections/2_blocks::lem::diagonal_approximation) and the separation check in [trace_blocks](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::trace_blocks). By telescoping the product matrix error is at most $2qX^{-340}$.

For $1\le E\le W_+K^t$ and $\Gamma>0$, assume

$$
       \log\Gamma=O(K),\qquad
       \Gamma/E\ll b,\qquad
       R\log R=o(\Lambda),\qquad
       \Lambda=\frac{\Gamma}{E W_+K^{60t}} .
$$

For each fixed $c>0$ assume the two bounds

$$
 \begin{aligned}
        \log|C\cap Y^{R^c}|&\le2\Gamma
                                &&(C\le H\text{ abelian}),\\
        \log|Y^{Q_c(m)}|&\ll_c f(2m)^{1/2}
                                &&(1\le m\le R\text{ integral}),\\
        Q_c(m)&=\left\lfloor\exp\big(c(K^{.5+310t}+W'\log(2m))\big)\right\rfloor .
 \end{aligned}
$$

For a rectangle $\mathbf V$ write $A(\mathbf V)=\bigcup_{i=1}^l D(\mathbf V)^{g_i}$. Each difference here uses two entries of one coordinate. In applications of the short witness construction<sup>[seed_data](4_witness.md#21_closures/4_witness::as::seed_data)</sup>, denote its $J,b$ by $J_{\rm s}, b_{\rm s}$ to keep $b$ for $\log|B|$.

---

<a id="21_closures/6_axis_depth::lem::first_restriction"></a>`lem::first_restriction` << [as::shift_data](#21_closures/6_axis_depth::as::shift_data)

**Lemma (First graph).**
From any rectangle $\mathbf V_0$ one may take $\mathbf V_1\subseteq\mathbf V_0$ so that $U_1=\langle A(\mathbf V_1)^H\rangle$ is soluble,

$$
 \operatorname{dl} U_1\ll_\gamma W',\qquad
 \mathcal F(\mathbf V_0)-\mathcal F(\mathbf V_1)
       \ll_\gamma l\big(K^4+(d/R)\log^2(2R)\big).
$$

**Proof.**

1. **Normal permutation subgroup.** Put $U_0=\operatorname{Rad}H$, $Z=Y\cap U_0$. Apply [graph_image](3_graph.md#21_closures/3_graph::lem::graph_image) with $U=U_0$ and take its local permutations $\sigma_0$. By [graph_soluble](3_graph.md#21_closures/3_graph::lem::graph_soluble) the group

   $$
       P=\langle\sigma_0(Z)^{\Theta_0}\rangle,\qquad
       \Theta_0=\langle\sigma_0(Y)\rangle
   $$

   is soluble and normal in $\Theta_0$, because $\langle Z^H\rangle\le U_0$. By [small_orbits](3_graph.md#21_closures/3_graph::lem::small_orbits) choose $P_0\le P$ normal in $\Theta_0$ with orbits of size at most $R$ and $\log[P:P_0]\ll(d/R)\log^2(2R)$.

2. **Two labels per shift.** For each shift $g_i$ choose in each current coordinate a base point $x_0$ in that coordinate. Label $x$ by the image of $(x_0^{-1}x)^{g_i}$ in $H/U_0$. By [partition](../20_rectangles/3_potential.md#20_rectangles/3_potential::lem::partition) take a rectangle class at cost at most $\log|H/U_0|$. Now differences in that coordinate at this shift lie in $Z$.

   Choose fresh base points in the restricted coordinates and record the image of $\sigma_0((x_0^{-1}x)^{g_i})$ in $P/P_0$. Restrict again, at additional cost at most $\log[P:P_0]$. Every resulting difference at this shift has permutation in $P_0$ by exact local multiplication. Subsequent restrictions preserve these inclusions. Repeat for all $l$ shifts to obtain $\mathbf V_1$ with the displayed cost.

3. **Returning to the group.** The subgroup $P_0$ embeds into the product of its orbit images. Each is soluble of derived length $O(\log(2R))$ by [permutation_blocks](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::permutation_blocks). Thus the normal closure of $\sigma_0(A(\mathbf V_1))$ in $\Theta_0$ has that bound. Since $W'=o(K)$, [graph_image](3_graph.md#21_closures/3_graph::lem::graph_image) applies to $A(\mathbf V_1)\subseteq Y\cap U_0$. This proves the assertion using $\log K=o(W')$. $\blacksquare$

---

<a id="21_closures/6_axis_depth::def::second_graph"></a>`def::second_graph` << [as::shift_data](#21_closures/6_axis_depth::as::shift_data), [21_closures/4_witness::def::witness_blocks](4_witness.md#21_closures/4_witness::def::witness_blocks), [20_rectangles/4_axes::def::axis](../20_rectangles/4_axes.md#20_rectangles/4_axes::def::axis)

**Definition (Second graph and axes).**
Fix $\mathbf V_1,U_1$ from [first_restriction](#21_closures/6_axis_depth::lem::first_restriction). Take $U=U_1$ and a sufficiently large fixed $c_0$ in the short witness construction, using

$$
       \log K=o(W'),\qquad (W')^2\log(2W')=o(K).
$$

Keep the resulting $C,\mathcal C,\Omega,\nu,\sigma$ and write

$$
        S_\Theta=\sigma(Y),\quad \Theta=\langle S_\Theta\rangle,\quad
        P_{\rm perm}=\langle\sigma(Y\cap U_1)^\Theta\rangle,\quad
        \kappa=\gamma/1000 .
$$

The group $P_{\rm perm}$ is soluble by [graph_soluble](3_graph.md#21_closures/3_graph::lem::graph_soluble) since $U_1\triangleleft H$ is soluble. Fix $P_1\le P_{\rm perm}$ normal in $\Theta$ from [small_orbits](3_graph.md#21_closures/3_graph::lem::small_orbits) at threshold $R$. The $P_1$-orbits are the invariant sets $O$. They are permuted by $\Theta$ with their masses.

Whenever $\mathbf V\subseteq\mathbf V_1$ and $\sigma(A(\mathbf V))\subseteq P_1$, define an axis for each shift $g_i$ by choosing $a_j\in V_j$ in each coordinate and using

$$
       t_{j,x}=\sigma((a_j^{-1}x)^{g_i}),\qquad
       S_i=\sigma(D(\mathbf V)^{g_i}).
$$

These entries belong to $P_1$. They commute by local multiplication and commutativity of the original differences at this shift. The table of the axis is exactly $S_i$ by the same local multiplication. We also allow a conjugate axis with table $S_i^h$ for any $h\in\Theta$.

---

<a id="21_closures/6_axis_depth::lem::second_restriction"></a>`lem::second_restriction` << [def::second_graph](#21_closures/6_axis_depth::def::second_graph), [20_rectangles/4_axes::def::pair_condition](../20_rectangles/4_axes.md#20_rectangles/4_axes::def::pair_condition), [20_rectangles/5_corrections::def::correctable_axis](../20_rectangles/5_corrections.md#20_rectangles/5_corrections::def::correctable_axis)

**Lemma (Second graph).**
There is a rectangle $\mathbf V\subseteq\mathbf V_1$ with $\sigma(A(\mathbf V))\subseteq P_1$ such that every axis in the second graph is measurable and has the pair condition with exception $\kappa R^{-5}/100$. All axes satisfy the character bound of the orbit quotient definition for the same optimal law. The total loss, including the first graph, satisfies

$$
             \mathcal F(\mathbf V_0)-\mathcal F(\mathbf V)
                    \le l f e^{-W_+}.
$$

**Proof.**

1. **Orbit and character restrictions.** Because $A(\mathbf V_1)\subseteq Y\cap U_1$, for each shift we can start immediately with the permutation label in $P_{\rm perm}/P_1$, as in [first_restriction](#21_closures/6_axis_depth::lem::first_restriction). This costs $O(l(d/R)\log^2(2R))$ by [partition](../20_rectangles/3_potential.md#20_rectangles/3_potential::lem::partition). With $\sigma(A(\mathbf V))\subseteq P_1$ secured, restrict the $l$ original axes using [restrict_axes](../20_rectangles/4_axes.md#20_rectangles/4_axes::lem::restrict_axes). Normality of $P_1$ and invariance of the partition and masses under $\Theta$ give the pair and character conclusions for all conjugate axes too. Combining the bounds, the cost per shift is at most a constant depending on $\gamma$ times

   $$
     K^4+\frac dR\log^2(2R)+R^7\log^2(2R)
                       + d\log(2d)\log(2qd)/q .
   $$

   This is $o(f e^{-W_+})$ because $d\le f e^{o(W_+)}$, $W_+=o(\log f)$, $\log K=o(W_+)$ and $q\ge e^{10W_+}$.

2. **The measurement.** For the fixed shift $g_i$ put $z=\prod_j a_j$. The group identity

   $$
            \prod_j (a_j^{-1}x_j)^{g_i}
                =g_i z^{-1}\left(\prod_j x_j\right)g_i^{-1}
   $$

   uses pairwise commutation within $B$. All relevant prefix products lie in $V_{(4q+4)a}$. Replacing each factor on the left by its block permuting unitary gives a product $U_{\mathbf x}$ inducing $T_i(\mathbf x)$. By [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action) the operator error against the product of the original model matrices is at most $qX^{-80}$. Comparing both words with the matrix of their common value costs $O(q X^{-1000})$ more. Thus

   $$
          \|\pi(g_i)\pi(z)^* U(\mathbf x)\pi(g_i)^*-U_{\mathbf x}\|
                          \le X^{-50}.
   $$

   This proves measurability with the original product matrices, on any of the restricted rectangles. The conclusion for all conjugate axes follows from [axes_restrict](../20_rectangles/4_axes.md#20_rectangles/4_axes::lem::axes_restrict). $\blacksquare$

---

<a id="21_closures/6_axis_depth::lem::selected_axes"></a>`lem::selected_axes` << [def::second_graph](#21_closures/6_axis_depth::def::second_graph)

**Lemma (Depth for a selected family).**
Use the rectangle of [second_restriction](#21_closures/6_axis_depth::lem::second_restriction). Select any $O((1+W')^2)$ whole axes of the form $S_i^h$ with $h\in S_\Theta^{J_{\rm s} b_{\rm s}}$. The group $P'$ generated by their union $S'$ satisfies $\operatorname{dl}P'\ll\log(2K)$ uniformly for a fixed constant in the size bound.

**Proof.**

1. **Lifts and invariant sets.** We may assume the family nonempty. We have $P'\le P_1$ by normality of $P_1$ in $\Theta$. On each set $O$ the image of $P_1$ is soluble and transitive, so has exponent at most $R^{O(1)}$ by [orbit_exponent](../17_shifts/1_soluble.md#17_shifts/1_soluble::lem::orbit_exponent). This also bounds the exponent of $P'_O$. The separate pair bounds follow from [second_restriction](#21_closures/6_axis_depth::lem::second_restriction), and [union_pairs](../20_rectangles/4_axes.md#20_rectangles/4_axes::lem::union_pairs) gives the pair condition for $P'$ with exception $\kappa/100$.

   For a selected axis choose one lift of the conjugating word $h$ by lifting its $S_\Theta$ letters to $Y$. Lift each member of $S_i^h$ using a corresponding element of $D(\mathbf V)^{g_i}$ conjugated by this same lifted word. Inverse letters use inverse lifts, keeping markings when needed. These lifts commute within the axis and have length at most

   $$
             l_*=1+2J_{\rm s}b_{\rm s}=R^{O(1)}=X^{o(1)}.
   $$

   Every lifted word of $S'$ length at most $X^{3800}$ has all prefixes in $Y^{X^{3900}}$, so its permutation is the indicated product by local multiplication.

2. **Phase hypotheses.** For [phase_data](../18_phases/1_data.md#18_phases/1_data::as::phase_data) use the model on the letter ball on $H$ and the abelian group $C$ from the second graph. Its required bound in $Y^{R^c}$ is in the shift assumptions. The block and scalar approximations hold by [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action) at base radius $s_*$. The single table $\mathcal C$ of [witness](4_witness.md#21_closures/4_witness::lem::witness) detects every required moving permutation. Its length, the lift length and the bound on the exponents on $O$ are all covered by a common fixed power of $R$. The remaining parameter conditions follow from the shift assumptions, with $\kappa=\gamma/1000$.

   For [correction](../18_phases/1_data.md#18_phases/1_data::as::correction) use [single_correction](../20_rectangles/5_corrections.md#20_rectangles/5_corrections::lem::single_correction) separately on each chosen axis. Indeed

   $$
          \Lambda=\frac{\Gamma}{E W_+K^{60t}}
             \ll\frac{b}{W_+K^{60t}}=K^{-10t}\xi_{\rm m},
             \qquad R\log R=o(\Lambda).
   $$

   Thus the budget including the anchor record is at most $\xi_{\rm m}$. The common optimal law supplies the required atom bound in every axis.

3. **Action on the merged points.** Apply [normal_powers](../18_phases/9_hall.md#18_phases/9_hall::thm::normal_powers) to this family and let $\bar P'$ be the induced permutation group on the merged set $\bar\Omega$, with table $\bar S'$. The merging is equivariant, stays within individual $P'$-orbits and adds point weights. Hence the partition by $O$ persists with unchanged total masses. Each local action is a quotient of the previous one. Every onto map for a pair of old images therefore gives an onto map for the new pair, so the exception is still at most $\kappa/100$. The theorem gives

   $$
         \operatorname{dl}\bar P'=\operatorname{dl}P',\qquad
         \nu\{\bar y:g\bar y\ne\bar y\}\ge\gamma/4
         \quad(1\ne g\in(\bar S')^{X^{3000}}),
   $$

   using the summed weights on the new points. For the latter conclusion lift the word to $S'$ at the same length. Its value cannot be identity before merging.

   The normal nilpotent group and faithful local actions of [normal_powers](../18_phases/9_hall.md#18_phases/9_hall::thm::normal_powers) give [local_modules](../19_nilpotent/9_axes.md#19_nilpotent/9_axes::as::local_modules). In detail the power $L_*$ has logarithm $O(W_+K^{100t})=O(K^{.5+310t})$. There are at most $K^{O(1)}$ exceptional primes, including all divisors of $L_*$. For a remaining prime $p$, take the module of log order to base $p$ at most $R^4$ and the index $a_p=\lceil W_+K^{100t}\rceil+2$. We have $4a_p<p$.

   The cyclic $p$-part of the restriction of a conjugate of a powered letter is the corresponding conjugate of the $L_*$-th power of the original local $p$-part. Thus the asserted nilpotence of the difference from identity covers that element. If the module action is written on the right, the associated left action uses inverse operators. The exponent bound is unchanged since $u^{-1}-1=-u^{-1}(u-1)$.

4. **Joint corrections after merging.** Apply [joint_correction](../20_rectangles/5_corrections.md#20_rectangles/5_corrections::lem::joint_correction) on the original points to this family of axes, with $N_{\rm list}=\lfloor f/K^{15}\rfloor$. For a fixed anchor set $O$, at each step exclude a merged point only when every point of its fiber was excluded by the original rule. This excludes at most $\kappa/4$ mass. For each appended point retain one permitted preimage, using a fixed ordering to make the choice a function of the preceding choices and this point. The preimage list can thus be recovered successively from the merged list.

   Given a letter on the merged points, take a lift from its own axis and the correcting word on the old points. Its projection agrees with the letter on the whole merged anchor set and fixes every selected point by equivariance. Its length stays within the same fixed power of $R$. This verifies [correctable_tables](../19_nilpotent/6_corrections.md#19_nilpotent/6_corrections::def::correctable_tables).

5. **Volume and conclusion.** We have $|\bar\Omega|\le d\le X^3$ and $\log|\bar P'|\le\log(d!)\le X^5$. For the volume in [volume_bound](../19_nilpotent/6_corrections.md#19_nilpotent/6_corrections::as::volume_bound), the radii $Q_c(m)$ for $1\le m\le R$ are $X^{o(1)}$ uniformly since $(W')^2\log(2W')=o(K)$. Each word of that length has a lift of $Y$ length at most $l_* Q_c(m)\le Q_{c'}(m)$ for a sufficiently large fixed $c'$. All prefixes remain in the local domain. Equal lifted values in $H$ have equal permutations by local multiplication and hence equal merged permutations. Thus

   $$
      \log|(\bar S')^{Q_c(m)}|\le\log|Y^{Q_{c'}(m)}|
                                \ll_c f(2m)^{1/2}.
   $$

   The support bound was proved above, and $f/K^{16}\to\infty$ since $W_+=o(\log f)$. All hypotheses of [axis_depth](../19_nilpotent/9_axes.md#19_nilpotent/9_axes::thm::axis_depth) are now verified. It gives $\operatorname{dl}\bar P'\ll\log(2K)$ and hence the same bound for $P'$. $\blacksquare$

---

<a id="21_closures/6_axis_depth::thm::rectangle_depth"></a>`thm::rectangle_depth` << [as::shift_data](#21_closures/6_axis_depth::as::shift_data), [20_rectangles/3_potential::def::rectangle](../20_rectangles/3_potential.md#20_rectangles/3_potential::def::rectangle)

**Theorem (A rectangle with a soluble normal closure).**
Under the one-tuple assumptions, every rectangle $\mathbf V_0$ has a subrectangle $\mathbf V$ with

$$
 \mathcal F(\mathbf V)\ge \mathcal F(\mathbf V_0)-l f e^{-W_+},
 \qquad
 \operatorname{dl}\langle A(\mathbf V)^H\rangle\ll\log^2(2K).
$$

**Proof.**
Take $\mathbf V$ from [second_restriction](#21_closures/6_axis_depth::lem::second_restriction). The group

$$
           P=\big\langle\sigma(A(\mathbf V))^{S_\Theta^{J_{\rm s} b_{\rm s}}}\big\rangle
$$

is generated by the union of the indicated whole conjugate axes. It lies in the soluble group $P_1$ and has all orbits of size at most $R$. By [orbit_witness](../19_nilpotent/10_orbits.md#19_nilpotent/10_orbits::thm::orbit_witness) its derived length is bounded by $O(\log(2+W'))$ times the maximum for a subfamily of at most $O((1+W')^2)$ whole axes. Each such family satisfies [selected_axes](#21_closures/6_axis_depth::lem::selected_axes), independently of the merging chosen there. Thus $\operatorname{dl}P\ll\log^2(2K)$.

Now $A(\mathbf V)\subseteq U_1\cap Y$ and $\log^2(2K)=o(W')$. Apply [transfer](5_columns.md#21_closures/5_columns::lem::transfer) with $j=\operatorname{dl}P$ to get the asserted derived length in $H$. The potential bound is already part of [second_restriction](#21_closures/6_axis_depth::lem::second_restriction). $\blacksquare$
