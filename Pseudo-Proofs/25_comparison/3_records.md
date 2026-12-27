---
namespace: 25_comparison/3_records
imports:
  - 1_weight.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - 2_windows.md
  - ../4_sections/1_setup.md
  - ../4_sections/5_lifting.md
  - ../4_sections/6_simple.md
  - ../4_sections/7_dimensions.md
  - ../6_diameter/3_socle.md
  - ../7_local/2_trace.md
  - ../8_soluble/4_visible.md
  - ../12_coordinates/1_modules.md
  - ../14_extremum/1_dimension.md
---

# The cost of recording actions on the socle

A bound for each short simple section separately loses too much when there are many sections. We estimate their total log order on each of three families of labels. This will allow the same record to be used even when the generating set is small.

---

<a id="25_comparison/3_records::lem::order"></a>`lem::order` << [4_sections/1_setup::as::local_data](../4_sections/1_setup.md#4_sections/1_setup::as::local_data), [4_sections/1_setup::def::section](../4_sections/1_setup.md#4_sections/1_setup::def::section), [4_sections/7_dimensions::def::weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::def::weights), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Total order of the lifted factors).**
Assume the local model hypotheses and a fixed trace gap $\gamma>0$ on $V_{sX^{200}}$. Suppose $\prod_{i\in I}T_i$ has lifts in $V_s$ with soluble kernel. Write $l=\log(2d)$ and $I_0$ for the indices of nonalternating factors. Then

$$
 \sum_{i\in I_0}\log|T_i|\ll_\gamma l^2,\qquad
 \sum_{i\in I}\log|T_i|+\log(|I|!)\ll_\gamma l^2\log(2+l).
$$

**Proof.**

1. **Weights.** Decrease $\gamma$ to $\min\{\gamma,1/2\}$ if necessary. As in [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size), take $\lceil (2\gamma d)^{-1}\rceil$ copies of the model. The new dimension $d'$ is $O_\gamma(d)$, still at most $X^3$ for large $X$, and the squared Hilbert–Schmidt displacement at nonidentity elements on the indicated ball is at least $2\gamma d'\ge1$. Use [three_actions](../4_sections/5_lifting.md#4_sections/5_lifting::lem::three_actions) and the weights of [permutation_weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::lem::permutation_weights), [column_weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::lem::column_weights) and [central_weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::lem::central_weights). Each list has total weight at most $d'$, and each factor receives weight $\gg\gamma d'$. Write $I_E$ for the nonalternating factors assigned to label $E$ of weight $n_E$. We establish

   $$
                  \sum_{i\in I_E}\log |T_i|\ll\log^2(2n_E).
   $$

2. **Permutation labels.** In the notation of [permutation_weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::lem::permutation_weights) there are $v$ orbits of $N_E$, of size $a$, with $av\le n_E$. The kernel in $L_E/N_E$ of the action on them has log order $O(\log^2(2a))$ by the restriction to one orbit proved there. The image is a transitive coordinate product.

   In it choose a transitive subproduct minimal by inclusion. Add its factors one at a time. At step $j$ the orbit of a fixed point grows by an integer factor $b_j>1$. Indeed the preceding product is normal, and if the orbit does not grow the remaining commuting factors can achieve transitivity with this factor omitted. The new simple factor acts transitively on the $b_j$ old orbits in the new one. For each nonalternating factor used, [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) gives log order $O(\log^2 b_j)$. Their sum is $O(\log^2 v)$ since $\prod b_j=v$. The other image factors centralize the minimal transitive product, so their product acts freely and has order at most $v$.

3. **Column and central labels.** For a column label the log order of the whole relevant quotient is $O(\log^2(2n_E))$ by [column_weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::lem::column_weights). For an irreducible summand of the central cover the assigned quasisimple groups act on tensor factors of degrees $m_i\ge2$ with $\prod_{i\in I_E}m_i\le n_E$. On the endomorphisms of such a tensor factor the action factors through $T_i$. It is nontrivial since a perfect group acting by scalars acts trivially. Apply [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) in dimension $m_i^2$ and use $\sum_i\log^2 m_i\le\log^2 n_E$.

4. **Summation.** Multiply the per-label bounds by $n_E$ and sum. This gives

   $$
    \gamma d'\sum_{i\in I_0}\log |T_i|
        \ll\sum_E n_E\log^2(2n_E)\ll d'\log^2(2d').
   $$

   For all the alternating factors $A_{m_i}$ replace them simultaneously by the products of $\lfloor m_i/5\rfloor$ disjoint copies of $A_5$. The lift property holds by taking the preimage. The count in [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size) gives $|I|+\sum_{i\notin I_0}m_i\ll_\gamma l^2$. This controls the log factorial and the remaining orders as claimed. $\blacksquare$

---

<a id="25_comparison/3_records::def::cost"></a>`def::cost` << [25_comparison/1_weight::def::scales](1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal)

**Definition (Record error).**
Put

$$
 h_\flat=h e^{-L},\qquad
 E_{\rm rec}=h_\flat+(k+L)^2\log(2+k+L).
$$

If $h\le e^L$ then $E_{\rm rec}=o(K)$ since $2(\delta+2t)=1-996t$. If $h>e^L$, for every $f\ge he^{-4L_-}$ and every fixed $c>0$ we have

$$
               E_{\rm rec}+Ke^{7w}=o(f K^{-c}).
$$

Indeed $L_-+w+\log K=o(L)$ and $k\le K$.

---

<a id="25_comparison/3_records::lem::record"></a>`lem::record` << [def::cost](#25_comparison/3_records::def::cost), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](1_weight.md#25_comparison/1_weight::def::weight), [6_diameter/3_socle::def::coordinates](../6_diameter/3_socle.md#6_diameter/3_socle::def::coordinates), [6_diameter/3_socle::def::socle](../6_diameter/3_socle.md#6_diameter/3_socle::def::socle), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (A record at either order).**
Use one of the following groups $T$, balls $\mathcal B$ and thresholds $D'$.

* On $P$ take $V_s$ or $B_s$ and $D'=D_*$.
* On a slow $T_i$ take the $J_i$-word balls and $D'=D_1$.

Suppose $Y'\subseteq\mathcal B_{X^{F+20}}$ is symmetric, contains $1$ and generates $H$. Use its socle coordinates at $Q$, writing $U_i,S_i,h_i$ for the factors, conditional inner generating sets and their log sizes. Let $q_H$ denote the quotient by the soluble radical. For any nonempty $W\subseteq (Y')^{\lfloor Q^{1/5}\rfloor}$ either

$$
                        \log|q_H W|\ll E_{\rm rec}
$$

or there is a word $x$ of $Y'$-length at most $Q^{1/4}$ with $q_H(x)$ in the socle satisfying all the following conditions.

* Its support omits each source factor on which the elements of $W$ induce the same isomorphism to the same destination.
* Every large factor in its support has $h_i/\log|U_i|\ge h_\flat/B$.
* Some large factor in its support has $\Delta(U_i,S_i)>D'$.

**Proof.**

1. **Recording small factors.** Let $M'$ be the union of orbits of small factors visible in the sense of [coordinates](../6_diameter/3_socle.md#6_diameter/3_socle::def::coordinates). Their product has lifts over the radical of length at most $Q$ in $Y'$ by [visible](../6_diameter/3_socle.md#6_diameter/3_socle::lem::visible). Use [windows](2_windows.md#25_comparison/2_windows::lem::windows) up to radius $X^{F+320}Q$ and apply [order](#25_comparison/3_records::lem::order) with $s=X^{F+20}Q$. Thus recording the permutation on $M'$ and the full isomorphisms there takes log cost

   $$
                   O((k+L)^2\log(2+k+L)).
   $$

   Indeed for fixed destinations the choices per source are at most $|U_i||\operatorname{Out}U_i|$, with $\log|\operatorname{Out}U_i|\ll\log |U_i|$ by [Kohl](../references.md#references::ref::Kohl).

2. **Recording factors of low density.** For each large factor violating the density condition, record the destination and the isomorphism up to inner automorphisms. There are at most $X$ factors and the same outer bound gives log cost $O(K)$ per source. Within such a class, left differences have length at most $2Q^{1/5}$ and act by elements of $S_i$. Thus $h_i$ more in log cost suffices. Since $h_i\ge K$ by [coordinates](../6_diameter/3_socle.md#6_diameter/3_socle::def::coordinates), the total for these sources is $O(h_\flat)$, since $\sum_i\log|U_i|\le B$.

3. **A word in the socle.** If the first conclusion fails with the constant just obtained, choose $w_1,w_2\in W$ with equal records and distinct radical images. Then $z=w_1^{-1}w_2$ centralizes in the quotient all recorded sources and every source with common action. The socle has trivial centralizer there by [socle](../6_diameter/3_socle.md#6_diameter/3_socle::def::socle). For some $y$ in the generating set of [base](../6_diameter/3_socle.md#6_diameter/3_socle::lem::base) the word $x=[z,y]$ has nontrivial image in the socle. The image is trivial on all the indicated factors, and its length bound follows from $4Q^{1/5}+2Q^{1/10}\le Q^{1/4}$. If its support were entirely small, every coordinate in the support would have belonged to $M'$.

4. **Diameter on the support.** Small factors have diameter at most $Q^{1/100}$ by [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections), less than $D_1$ by [size](1_weight.md#25_comparison/1_weight::lem::size). If no large factor has the asserted diameter, [isolate](../6_diameter/3_socle.md#6_diameter/3_socle::lem::isolate) gives lifts of every element of one large factor over a soluble kernel in $\mathcal B_s$ for $s=X^{F+20}Q^2 D'$. For $T=P$ we have $sX^{300}\le DX^{-C_L}$. For a slow factor $sX^{300}\le DX^{-R_0-4-C_L}$. In each case [windows](2_windows.md#25_comparison/2_windows::lem::windows) supplies the long model in [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section), which contradicts largeness. $\blacksquare$

---

<a id="25_comparison/3_records::cor::fibers"></a>`cor::fibers` << [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [def::cost](#25_comparison/3_records::def::cost), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [6_diameter/3_socle::def::socle](../6_diameter/3_socle.md#6_diameter/3_socle::def::socle), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Corollary (Short fibers and centralizers).**

1. In $Y^{\lfloor Q^{1/5}\rfloor}$ each fiber of $\pi\alpha$ has at most $\exp(O(E_{\rm rec}))$ images under $q_\Gamma$. In $\Sigma^{\lfloor Q^{1/5}\rfloor}$ each fiber of $\pi$ has size at most $\exp(O(E_{\rm rec}))$.
2. If $n\le e^{10w}$ and $H\le C_P(x)$ for $p(x)\ge2^{-32}n$, the first alternative of [record](#25_comparison/3_records::lem::record) always holds for $H$ with its indicated letters on $P$.

**Proof.**

1. **Slow images.** Apply [record](#25_comparison/3_records::lem::record) with $Y'=Y$ to a fiber. A large unselected factor satisfying the density condition has diameter at most $D_1$ by [size](1_weight.md#25_comparison/1_weight::lem::size) and [comparison](1_weight.md#25_comparison/1_weight::lem::comparison). A slow factor is omitted. At any other selected coordinate, $S_i$ contains $J_i$ since $2[L_i:T_i]+1<Q$. Rewriting words in $\Omega_i$ by [slow](2_windows.md#25_comparison/2_windows::lem::slow) bounds the diameter in $S_i$ by $\Delta(L_i,\Omega_i)<D_*$. The second alternative is impossible. The assertion for $\Sigma$ follows since $\alpha$ factors through $q_\Gamma$.

2. **A large support.** By [central_dimension](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::central_dimension) all large factors in the socle modulo the radical have dimension at most $(1-2^{-32})n$. Use part 2 of [comparison](1_weight.md#25_comparison/1_weight::lem::comparison) in the second alternative to rule it out. $\blacksquare$

---

<a id="25_comparison/3_records::cor::injective"></a>`cor::injective` << [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [def::cost](#25_comparison/3_records::def::cost)

**Corollary (Exact recovery for small letters).**
If $h\le e^L$, the slow projection $\pi$ is injective on $\Sigma^{\lfloor Q^{1/10}\rfloor}$. For $f>0$ with $f\ge he^{-4L_-}$, there is a slow coordinate in either range of $h$.

**Proof.**
Suppose two different labels have the same slow projection and let $y$ be the left difference of lifts in $Y^{\lfloor Q^{1/10}\rfloor}$. In some selected coordinate $i$ its action is nonidentity. The normal closure of that action in $L_i$ contains $T_i$, since the inner group is normal, simple and has trivial centralizer. The conjugates of $y$ by $Y^{\lceil 2X\rceil}$ therefore generate an image containing $T_i$, by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation). Adjoin the inverses and identity to these conjugates to form $U'$. By [size](1_weight.md#25_comparison/1_weight::lem::size) the projection of $(U')^X$ to $L_i$ has at least $X+1$ elements, using a geodesic if this ball is proper. Yet

$$
       (U')^X\subseteq Y^{\lfloor Q^{1/5}\rfloor}
$$

and all its slow projections are trivial. This contradicts [fibers](#25_comparison/3_records::cor::fibers) since $E_{\rm rec}=o(K)$. Thus injectivity holds, and $f>0$ forces a slow factor. When $h>e^L$ the same existence conclusion follows from [fibers](#25_comparison/3_records::cor::fibers) on $Y$ since $E_{\rm rec}=o(f)$. $\blacksquare$
