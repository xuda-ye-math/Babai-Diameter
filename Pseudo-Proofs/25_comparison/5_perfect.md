---
namespace: 25_comparison/5_perfect
imports:
  - 1_weight.md
  - 2_windows.md
  - 3_records.md
  - 4_restriction.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../4_sections/1_setup.md
  - ../6_diameter/1_record.md
  - ../6_diameter/2_socle.md
  - ../16_closures/2_perfect.md
---

# A nested family of perfect subgroups

We use the same displacement ball of the parent for all subgroups. This choice makes the restriction maps compatible. On short words the action on the resulting perfect subgroup is determined by the selected labels.

---

<a id="25_comparison/5_perfect::def::perfect"></a>`def::perfect` << [25_comparison/4_restriction::def::parts](4_restriction.md#25_comparison/4_restriction::def::parts), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](1_weight.md#25_comparison/1_weight::def::weight), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Definition (The perfect subgroup generated from short words).**
For $\log n>20a$ use [parts](4_restriction.md#25_comparison/4_restriction::def::parts) with the single threshold $\nu=ne^{-u}$ from [selected](1_weight.md#25_comparison/1_weight::def::selected). Put

$$
 \begin{gathered}
 r_\circ=D_1 X^{F+C_0+50},\qquad
 H_0=\langle x^g:x\in J_H\cap V_{r_\circ},\ g\in H\rangle,\qquad
 P_H=H_0^{(\infty)} \quad(H\le P).
 \end{gathered}
$$

Put $I_*(H)=\{i\in I(H):q_H(P_H)\text{ projects nontrivially to }T_i\}$. In the fixed natural central cover of $P$ write $\widehat H$ for the full preimage and $\widehat P_H$ for the stable derived subgroup of the preimage of $P_H$. A parent length on $\widehat H$ is the displacement $\ell_P$ of its image. A word length in generators of $H$ is also taken on its image. In particular it vanishes on the central kernel.

---

<a id="25_comparison/5_perfect::lem::normal"></a>`lem::normal` << [def::perfect](#25_comparison/5_perfect::def::perfect), [25_comparison/4_restriction::def::parts](4_restriction.md#25_comparison/4_restriction::def::parts), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal)

**Lemma (Normality, inclusion and short generators).**
The group $P_H$ is perfect, normal in $H$, contained in $J_H$ and maps onto the product of the factors in $I_*(H)$ with soluble kernel. The same holds for $\widehat P_H$ over this product, with normality in $\widehat H$. Both constructions respect inclusions of groups.

If $H$ has generators in $V_{X^{F+20}}$, then $P_H$ has generators in $V_{r_\circ X^{40}}$. Also, if $H'\le H$ and $x\in P_{H'}$ with $q_{H'}(x)\ne1$, then $q_H(x)\ne1$.

**Proof.**
Use [nesting](4_restriction.md#25_comparison/4_restriction::lem::nesting) and normality of $H_0$ in $H$. A normal subgroup of a product of nonabelian simple groups is a subproduct<sup>[coordinate_kernels](../4_sections/1_setup.md#4_sections/1_setup::lem::coordinate_kernels)</sup>. Passing to the stable derived group preserves that product image. The preimage in the natural cover adds a central kernel, and its stable derived subgroup still surjects onto $P_H$. All operations are monotone, using the same $V_{r_\circ}$ and [nesting](4_restriction.md#25_comparison/4_restriction::lem::nesting) at the first step.

For the generator assertion, conjugate by words of length at most $\lceil2X\rceil$ by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation), obtaining generators in $V_{2r_\circ}$. The quotient $H_0/P_H$ is soluble of log order at most $X$. Thus $P_H=H_0^{(\lceil4\log_2 X\rceil)}$ and [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) gives the length bound. Finally $H'\cap\operatorname{Rad}H$ is a soluble normal subgroup of $H'$ and is contained in $\operatorname{Rad}H'$. $\blacksquare$

---

<a id="25_comparison/5_perfect::lem::kernel"></a>`lem::kernel` << [def::perfect](#25_comparison/5_perfect::def::perfect), [25_comparison/4_restriction::def::parts](4_restriction.md#25_comparison/4_restriction::def::parts), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/2_windows::def::separated](2_windows.md#25_comparison/2_windows::def::separated)

**Lemma (Centralization on the whole short kernel).**
Let $H$ have generators in $V_{X^{F+20}}$. For $z\in H\cap V_{DX^{-7\mathscr R}}$ the following are equivalent.

1. $z$ induces the identity on $q_H(P_H)$.
2. $z$ centralizes $P_H$.
3. Every lift of $z$ centralizes $\widehat P_H$.

In particular the implications from part 1 hold if $\alpha_H(z)=1$.

**Proof.**

1. **From the quotient to the group.** Take $r=10DX^{-7\mathscr R}$. Both $H$ and $P_H$ have generators in $V_r$ by [normal](#25_comparison/5_perfect::lem::normal). Their log orders are at most $X$ and the simple factors occurring in the image of $P_H$ are large by [size](1_weight.md#25_comparison/1_weight::lem::size). The model from [windows](2_windows.md#25_comparison/2_windows::lem::windows) covers $V_{rQX^{300}}$ since $rQX^{300}\le DX^{-C_L}$. Apply [centralize](../16_closures/2_perfect.md#16_closures/2_perfect::thm::centralize) with the soluble normal subgroup $\operatorname{Rad}H$. Thus all members of this radical in $V_r$ centralize $P_H$.

   Under the first condition the commutators $[a,z]$ with the indicated short generators $a$ of $P_H$ lie in this short radical, and in $P_H$ by normality. They are central in $P_H$. The identity $[a b,z]=a[b,z]a^{-1}[a,z]$ makes $a\mapsto[a,z]$ a homomorphism on $P_H$ into its center. It vanishes by perfectness. This gives the second condition.

2. **From the group to the cover.** Now every lift of $z$ commutes with $\widehat P_H$ modulo the central kernel of the cover. The commutator with this lift defines a homomorphism from $\widehat P_H$ to that kernel. It is trivial by perfectness.

3. **Projection.** Surjectivity in [normal](#25_comparison/5_perfect::lem::normal) shows that part 3 gives part 1. $\blacksquare$

---

<a id="25_comparison/5_perfect::lem::accounted"></a>`lem::accounted` << [def::perfect](#25_comparison/5_perfect::def::perfect), [25_comparison/4_restriction::def::parts](4_restriction.md#25_comparison/4_restriction::def::parts), [25_comparison/3_records::def::cost](3_records.md#25_comparison/3_records::def::cost), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](1_weight.md#25_comparison/1_weight::def::weight), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates)

**Lemma (Recording only the factors reached by short words).**
Let $H\le P$ have symmetric generators $Y'\subseteq V_{X^{F+20}}$ containing $1$. Suppose the members of a nonempty $W\subseteq(Y')^{\lfloor Q^{1/5}\rfloor}$ act identically on $q_H(P_H)$, including their permutation of its factors. Then $\log|q_H W|\ll E$.

More generally, whenever the second alternative of [record](3_records.md#25_comparison/3_records::lem::record) holds for $(H,Y',W)$, each selected factor in the resulting support belongs to $I_*(H)$. At every such factor there is an element of $P_H$ with nonidentity projection and $Y'$-length at most $D_1 X^{C_0+60}$.

**Proof.**
The support in the second alternative contains a selected factor. Indeed all its large factors have relative density at least $h_\flat/B$, so its large unselected factors have conditional diameter at most $D_1$ by [size](1_weight.md#25_comparison/1_weight::lem::size) and [comparison](1_weight.md#25_comparison/1_weight::lem::comparison), and the small factors have smaller diameter by [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small). Keep any selected factor $i$ in the support. By [remove](../6_diameter/2_socle.md#6_diameter/2_socle::lem::remove), removing the unselected ones gives $y\in U_H$ of $Y'$-length at most $D_1 X^{C_0+4}$, still nontrivial at $i$.

If a normal subgroup $N\triangleleft H$ lies in $U_H$ and has a nontrivial projection to $i$, then its image contains $T_i$ and the image of $N^{(\infty)}$ contains $T_i$ as well. This follows from normality in the socle and perfectness.

Use this with $N$ the normal closure of $y$. Take conjugates of length at most $\lceil2X\rceil$ in the conjugating letters, and apply [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) at $\lceil4\log_2 X\rceil$ as in [normal](#25_comparison/5_perfect::lem::normal). The resulting generators of $N^{(\infty)}\le J_H$ have $Y'$-length at most $D_1 X^{C_0+16}$. One of them projects nontrivially to $i$. Its parent length is at most $D_1 X^{C_0+16+F+20}\le r_\circ$.

The normal closure of that generator is contained in $H_0$. Repeat the same argument to reach $P_H$, adding at most a factor $X^{12}$ to the length. This proves the more general assertion. With the common action hypothesis the support must omit $I_*(H)$ by [record](3_records.md#25_comparison/3_records::lem::record), a contradiction. $\blacksquare$

---

<a id="25_comparison/5_perfect::cor::terminal"></a>`cor::terminal` << [def::perfect](#25_comparison/5_perfect::def::perfect), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/3_records::def::cost](3_records.md#25_comparison/3_records::def::cost)

**Corollary (A terminal word).**
For a current action with $k>K^{.524}$, $f\ge h e^{-4L_-}$ and $\log n>20a$, there is an $x\in P_\Gamma$ with $q_\Gamma(x)\ne1$ and $|x|_Y\le D_1 X^{C_0+60}$.

**Proof.**
Use [record](3_records.md#25_comparison/3_records::lem::record) with $Y'=W=Y$. Since $\alpha_\Gamma$ factors through $q_\Gamma$, we have $h(q_\Gamma W)\ge f$ and $E=o(f)$ by [cost](3_records.md#25_comparison/3_records::def::cost). Apply [accounted](#25_comparison/5_perfect::lem::accounted) to its second alternative. $\blacksquare$

---

<a id="25_comparison/5_perfect::cor::commute"></a>`cor::commute` << [def::perfect](#25_comparison/5_perfect::def::perfect), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal)

**Corollary (Restriction after a centralizer test).**
Let $x\in\Gamma$, $H\le\Gamma$. If $[x,H]\subseteq C_\Gamma(P_\Gamma)$, conjugation by any lift of $x$ commutes with the action of $\widehat H$ on $\widehat P_\Gamma$, and that lift centralizes $\widehat P_H$. Suppose $\Gamma$ has generators in $V_{X^{F+20}}$, as it does for a current action. It then suffices that $x$ and generators $Z$ of $H$ have parent length at most $D X^{-7\mathscr R}/4$ and $[\alpha_\Gamma(x),\alpha_\Gamma(Z)]=1$.

**Proof.**
The action of $\Gamma$ on $P_\Gamma$ lifts to the action on $\widehat P_\Gamma$ with the same kernel by perfectness, as in [kernel](#25_comparison/5_perfect::lem::kernel). For $a\in P_H\le P_\Gamma$ the commutator $[x,a]$ is in $P_\Gamma\cap C_\Gamma(P_\Gamma)$, so again it vanishes by perfectness of $P_H$. Lift once more to the central cover. The sufficient condition follows by applying [kernel](#25_comparison/5_perfect::lem::kernel) to the individual commutators and then taking the generated group in the quotient by $C_\Gamma(P_\Gamma)$. $\blacksquare$
