---
namespace: 21_closures/7_perfect
imports:
  - ../14_extremum/1_dimension.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../20_rectangles/2_stability.md
  - ../4_sections/1_setup.md
  - ../4_sections/2_blocks.md
  - ../4_sections/3_columns.md
  - ../4_sections/5_lifting.md
  - ../4_sections/6_simple.md
  - ../6_diameter/1_record.md
  - ../6_diameter/3_socle.md
  - ../7_local/2_trace.md
  - ../8_soluble/1_extraction.md
  - ../8_soluble/4_visible.md
---

# Perfect subgroups and short soluble elements

Assume the alternating diameter bound<sup>[alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)</sup>. Throughout, $X$ is sufficiently large, $K=\log X$ and the ambient group $T$ has $\log|T|\le X$. Take $Q=X^{C_0}$ with fixed $C_0\ge10000$ from [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections). We use the section range<sup>[range](../6_diameter/3_socle.md#6_diameter/3_socle::as::range)</sup> both at $X$ and at $\lceil X^7\rceil$ with the same fixed exponent.

---

<a id="21_closures/7_perfect::def::perfect"></a>`def::perfect` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)

**Definition (Perfect subgroup with large simple quotients).**
In this module $P\le T$ is perfect and there is a soluble $R_P\triangleleft P$ with

$$
        P/R_P=\prod_{j\in I}T_j,\qquad
        \log|T_j|> C_*K^2,
$$

where each $T_j$ is nonabelian simple and nonalternating and $C_*$ is the constant of [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree). The empty product is allowed.

---

<a id="21_closures/7_perfect::lem::kill_letters"></a>`lem::kill_letters` << [def::perfect](#21_closures/7_perfect::def::perfect), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (Removing permutations attached to letters).**
Let $1\in Y=Y^{-1}$ generate $P$ and assign to each $y\in Y$ a permutation $\sigma(y)$ of a common set of at most $2X^6$ points, with $\sigma(1)=1$ and $\sigma(y^{-1})=\sigma(y)^{-1}$. There is a symmetric generating set $Y'$ of $P$ containing $1$ in which each element has a specified $Y$-word of length at most $Q^{1/10}$ giving the identity permutation when evaluated letter by letter.

**Proof.**

1. **One orbit.** Form $\widetilde P=\langle(y,\sigma(y)):y\in Y\rangle$. On any orbit $O$ of the permutation group let $N_O$ be the first projection of the kernel of the action of $\widetilde P$ on $O$. It is normal in $P$ and $P/N_O$ is a quotient of the permutation group on $O$. If $P/N_O$ is nontrivial, then $P/(N_O R_P)$ is also nontrivial, since a soluble perfect group is trivial. By [coordinate_kernels](../4_sections/1_setup.md#4_sections/1_setup::lem::coordinate_kernels) this last group maps onto one of the $T_j$. By [permutation_quotient](../4_sections/6_simple.md#4_sections/6_simple::lem::permutation_quotient) that factor has a nontrivial permutation representation on at most $2X^6$ points. Its complex permutation representation contradicts [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree).

   Thus $N_O=P$. The image on $O$ is transitive of degree at most $\lceil X^7\rceil$ and hence has diameter at most $\lceil X^7\rceil^{C_0/100}$ by [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections). Use [schreier](../6_diameter/3_socle.md#6_diameter/3_socle::lem::schreier) on the paired generators and project. This yields generators of $P$ with words of length at most $2\lceil X^7\rceil^{C_0/100}+1$ killing the permutations on $O$.

2. **Combining orbits.** From two such generating tables take all cross commutators, then conjugate them by $Y$-words of length at most $\lceil2X\rceil$. The normal closure of the commutators is $P$, since after factoring it out the two generating sets commute and the quotient is perfect. Thus the indicated conjugates suffice by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation). They give the identity permutation on the union of the two previous sets of orbits since every letter preserves each orbit. Add inverses and the empty word.

   A balanced binary tree combining all orbit tables takes at most $\lceil\log_2(2X^6)\rceil$ levels. Each changes a length bound $l$ to at most $4l+2\lceil2X\rceil$. The final length is $O(X^{12}(X^{7C_0/100}+X))\le Q^{1/10}$. If there are no points use the original letters. $\blacksquare$

---

<a id="21_closures/7_perfect::thm::centralize"></a>`thm::centralize` << [def::perfect](#21_closures/7_perfect::def::perfect), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)

**Theorem (Perfect groups centralize short elements of soluble normal subgroups).**
Take $P\le H\le T$ with $P$ as in the perfect subgroup definition, and let $A\triangleleft H$ be soluble. Suppose both $P$ and $H$ have generating sets in $V_r$, $r\ge1$. On $V_{rQX^{300}}$ assume a local unitary model of dimension $d\le X^3$, error at most $X^{-1000}$ and operator distance from $I$ at least a fixed positive constant on every nonidentity element. Then

$$
                        A\cap V_{rQX^{29}}\subseteq C_T(P).
$$

**Proof.**

1. **Block permutations.** Use base radius $s=rQ$. Apply [central_layers](../4_sections/1_setup.md#4_sections/1_setup::lem::central_layers) to $H,A$ to get $D\triangleleft H$, $D'\le C=Z(D)$, with generating table $\mathcal D$ in $V_{sX^{40}}$. With $H_*=C_H(D)$ we have $H_*\triangleleft H$ and

   $$
               H_*\cap A\cap V_{sX^{30}}\subseteq Z(H_*).
   $$

   Take the permutations $\sigma$ of [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action) and the actions $\theta_E$ of [column_action](../4_sections/3_columns.md#4_sections/3_columns::lem::column_action). These results and [phase_witness](../4_sections/3_columns.md#4_sections/3_columns::lem::phase_witness) apply with any fixed positive operator separation, by the error check in [trace_blocks](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::trace_blocks). For a symmetric generating set $Y\subseteq V_r$ of $P$ with identity, use [kill_letters](#21_closures/7_perfect::lem::kill_letters) on $\sigma(Y)$, interpreted as permutations attached to the letters of $Y$. The resulting generators $Y_1$ satisfy $\sigma(Y_1)=\{1\}$ by local multiplication through every prefix.

2. **Column actions.** On $Y_1$ attach the permutation representation of the combined $\theta_E$ on the disjoint union of their underlying groups $F_E$. This is faithful on $\prod_E\operatorname{Aut}(F_E)$ and has degree at most $\sum_E 2(\dim E)^2\le2X^6$. Use [kill_letters](#21_closures/7_perfect::lem::kill_letters) again to get generators $Y_2$ of $P$. The resulting words and prefixes have $Y$ length at most $Q^{1/5}$, so belong to $V_s$. At boundaries of the $Y_1$ letters their prefixes have $\sigma=1$. They thus lie in the domain $\mathcal W$ of [test_domain](../4_sections/3_columns.md#4_sections/3_columns::def::test_domain), and local multiplication gives $\theta_E(Y_2)=\{1\}$ for every block.

3. **Centralization.** For $c\in\mathcal D$ and $y\in Y_2$, part 1 of [phase_witness](../4_sections/3_columns.md#4_sections/3_columns::lem::phase_witness) gives $[y,c]\in C$ commuting with $\mathcal W$, hence with $P$. By $[uv,c]=u[v,c]u^{-1}[u,c]$ the map $y\mapsto[y,c]$ on $P$ therefore takes values in the abelian group $C\cap C_H(P)$ and is a homomorphism. It is trivial by perfectness. This proves $P\le H_*$.

   For $a\in A\cap V_{sX^{29}}$ and $y\in Y$, normality of $H_*$ and $A$ gives

   $$
        [y,a]\in H_*\cap A\cap V_{sX^{30}}\subseteq Z(H_*).
   $$

   As $P\le H_*$ the same identity gives a homomorphism from $P$ into $Z(H_*)$. It too vanishes, proving the theorem. $\blacksquare$

---

<a id="21_closures/7_perfect::lem::quotient_order"></a>`lem::quotient_order` << [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [6_diameter/3_socle::def::socle](../6_diameter/3_socle.md#6_diameter/3_socle::def::socle)

**Lemma (A bound on the quotient by the soluble radical).**
Take a table $B$ in $T$, elements $g_i\in T$ for $1\le i\le l$ and

$$
           Y=\bigcup_i D(B)^{g_i}\subseteq V_a,\qquad
           H=\langle Y\rangle,\qquad
           q_H:H\to H/\operatorname{Rad}H ,
           \qquad a\ge1 .
$$

Assume a local unitary model on $V_{aQ^6}$ of dimension $d\le X^3$, error at most $X^{-1000}$ and fixed trace gap $0<\gamma\le1/10$. Suppose $\log|q_H(Y)|\le\xi$, and $B$ is stable at cost $\xi$ on a ball containing $(V_{aQ^3})^{g_i^{-1}}$ for each $i$. Then

$$
                    \log|H/\operatorname{Rad}H|\ll_\gamma K^4 .
$$

**Proof.**

1. **A radical class for each shift.** Write $A=\operatorname{Rad}H$. Fix $x_0\in B$. For each $i$ label $x\in B$ by $q_H((x_0^{-1}x)^{g_i})$. A largest class $B_i$ has $\log|B_i|\ge\log|B|-\xi$ and $D(B_i)^{g_i}\subseteq A\cap V_a$. The classes may differ with $i$.

2. **A large socle coordinate.** Suppose some coordinate $T_j$ of the socle of $H/A$ is large. By [base](../6_diameter/3_socle.md#6_diameter/3_socle::lem::base) an element of $Y$ length at most $Q^{1/10}$ has socle image nontrivial there. For every small index in its support the corresponding inner alphabet<sup>[coordinates](../6_diameter/3_socle.md#6_diameter/3_socle::def::coordinates)</sup> generates the factor. Its diameter is at most $Q^{1/100}$ by [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections). Use [remove](../6_diameter/3_socle.md#6_diameter/3_socle::lem::remove) with this value to remove all those small indices. We obtain $z$ of $Y$ length $O(Q^{1+1/100}X^3)\le Q^2$ with nonidentity socle image supported only on large coordinates.

   Let $M=\langle z^H\rangle$. Its image is a nonempty direct product of large factors. Indeed this image is normal in the socle and the large indices are invariant under $H$, so [coordinate_kernels](../4_sections/1_setup.md#4_sections/1_setup::lem::coordinate_kernels) applies. Put $P$ equal to the terminal derived subgroup of $M$. It is perfect and still projects onto that product, with soluble kernel contained in $A$. Thus $P$ satisfies the perfect subgroup definition.

3. **Elimination by stability.** The group $M$ has generators of $Y$ length at most $Q^2+2\lceil2X\rceil$ by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation). Since $M/P$ is soluble, [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) gives $P=M^{(\lceil4\log_2 X\rceil)}$ with generators of $Y$ length $O(X^9(Q^2+X))\le Q^3$. Apply [centralize](#21_closures/7_perfect::thm::centralize) with $r=aQ^3$. The model suffices as $rQX^{300}\le aQ^6$ and the trace gap implies operator separation $\sqrt{2\gamma}$. Thus $P$ centralizes $A\cap V_a$.

   Each of the indicated generators $p$ of $P$ centralizes $D(B_i)^{g_i}$ for every $i$. Its pullback $p^{g_i^{-1}}$ lies in the stability ball, so centralizes $D(B)$. Therefore $P$ centralizes all of $H$, contradicting the nonabelian image of $P$.

4. **All coordinates small.** Now the set $M$ of indices in [coordinates](../6_diameter/3_socle.md#6_diameter/3_socle::def::coordinates) comprises the whole socle, because each factor is hit by the generators of [base](../6_diameter/3_socle.md#6_diameter/3_socle::lem::base). By [visible](../6_diameter/3_socle.md#6_diameter/3_socle::lem::visible) the socle has lifts of $Y$ length at most $Q$, hence in $V_{aQ}$. Its preimage has soluble kernel. Apply [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size) at base radius $aQ$ to bound the log order of the socle plus the log factorial of its number of factors by $O_\gamma(\log^4(2d))$.

   To check the operator separation used there, [trace_blocks](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::trace_blocks) permits $\sqrt{2\gamma}$ throughout the block and column calculations. In [unitary_correction](../4_sections/5_lifting.md#4_sections/5_lifting::lem::unitary_correction) any fixed positive separation ensures faithfulness since the correction is $O(X^{-1000})$. Thus [three_actions](../4_sections/5_lifting.md#4_sections/5_lifting::lem::three_actions) and [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section) still hold. The weight estimates used in [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size) then use the same Hilbert–Schmidt displacement bound after repeating the model, with no further numerical operator separation requirement.

   Finally conjugation on the socle is faithful by [socle](../6_diameter/3_socle.md#6_diameter/3_socle::def::socle). The action is specified by a permutation of factors and the corresponding isomorphisms. Their log count is at most the log factorial plus $O(1)$ times the log order of the socle, as in [records](../6_diameter/3_socle.md#6_diameter/3_socle::lem::records) using [Kohl](../references.md#references::ref::Kohl). The trivial socle gives a trivial quotient. This proves the stated bound. $\blacksquare$
