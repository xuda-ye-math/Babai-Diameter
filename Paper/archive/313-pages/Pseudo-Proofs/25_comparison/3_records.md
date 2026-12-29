---
namespace: 25_comparison/3_records
imports:
  - 1_weight.md
  - 2_windows.md
  - ../4_sections/6_simple.md
  - ../6_diameter/1_record.md
  - ../6_diameter/2_socle.md
  - ../8_soluble/4_visible.md
---

# Counting short words modulo the radical

---

<a id="25_comparison/3_records::def::cost"></a>`def::cost` << [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::scales](1_weight.md#25_comparison/1_weight::def::scales)

**Definition (Counting error).**
Set

$$
                    h_\flat=h e^{-L},\qquad E=K^3+K h_\flat .
$$

Whenever $k>K^{.524}$ and $f\ge h e^{-4L_-}$ we have $E=o(f K^{-c})$ for every fixed $c$. Indeed $K^3/f\le K^3\exp(4L_--k)$ and $K h_\flat/f\le K\exp(4L_--L)$.

---

<a id="25_comparison/3_records::lem::record"></a>`lem::record` << [def::cost](#25_comparison/3_records::def::cost), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](1_weight.md#25_comparison/1_weight::def::weight), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates), [6_diameter/2_socle::def::socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle)

**Lemma (Distinguishing radical images).**
Let $H\le P$ have a symmetric generating set $Y'\subseteq V_{X^{F+20}}$ containing $1$. Use its socle coordinates at $Q$, writing $U_i,S_i,h_i$ for the factors, conditional inner generating sets and their log sizes. Let $q_H$ denote the quotient by the soluble radical. For any nonempty $W\subseteq (Y')^{\lfloor Q^{1/5}\rfloor}$ either

$$
                        \log|q_H W|\ll E
$$

or there is a word $x$ of $Y'$-length at most $Q^{1/4}$ with $q_H(x)$ in the socle satisfying all the following conditions.

* Its support omits each source factor on which the elements of $W$ induce the same isomorphism to the same destination.
* Every large factor in its support has $h_i/\log|U_i|\ge h_\flat/B$.
* Some large factor in its support has $\Delta(U_i,S_i)>D_*$.

**Proof.**

1. **Recording small factors.** Let $M'$ be the union of orbits of small factors visible in the sense of [coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates). Their product has lifts over the radical of length at most $Q$ in $Y'$ by [visible](../6_diameter/2_socle.md#6_diameter/2_socle::lem::visible). Use [windows](2_windows.md#25_comparison/2_windows::lem::windows) up to radius $X^{F+320}Q$ and apply [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size) with $s=X^{F+20}Q$. Thus recording the permutation on $M'$ and the full isomorphisms there takes log cost

   $$
                   O((k+L)^2\log(2+k+L)).
   $$

   Indeed for fixed destinations the choices per source are at most $|U_i||\operatorname{Out}U_i|$, with $\log|\operatorname{Out}U_i|\ll\log |U_i|$ by [Kohl](../references.md#references::ref::Kohl).

2. **Recording factors of low density.** For each large factor violating the density condition, record the destination and the isomorphism up to inner automorphisms. There are at most $X$ factors and the same outer bound gives log cost $O(K)$ per source. Within such a class, left differences have length at most $2Q^{1/5}$ and act by elements of $S_i$. Thus $h_i$ more in log cost suffices. Since $h_i\ge K$ by [coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates), the total for these sources is $O(h_\flat)$, since $\sum_i\log|U_i|\le B$.

3. **A word in the socle.** If the first conclusion fails with the constant just obtained, choose $w_1,w_2\in W$ with equal records and distinct radical images. Then $z=w_1^{-1}w_2$ centralizes in the quotient all recorded sources and every source with common action. The socle has trivial centralizer there by [socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle). For some $y$ in the generating set of [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base) the word $x=[z,y]$ has nontrivial image in the socle. The image is trivial on all the indicated factors, and its length bound follows from $4Q^{1/5}+2Q^{1/10}\le Q^{1/4}$. If its support were entirely small, every coordinate in the support would have belonged to $M'$.

4. **Diameter on the support.** The small factors have diameter at most $Q^{1/100}<D_1$ by [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small) and [size](1_weight.md#25_comparison/1_weight::lem::size). If every large factor in the support has diameter at most $D_*$ in its conditional letters, [isolate](../6_diameter/2_socle.md#6_diameter/2_socle::lem::isolate) gives lifts of every element of one such factor, over a soluble kernel, in $V_s$ with $s=X^{F+20}Q^2 D_*$. Since $sX^{300}\le DX^{-C_L}$, [windows](2_windows.md#25_comparison/2_windows::lem::windows) and [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section) contradict largeness. $\blacksquare$

---

<a id="25_comparison/3_records::cor::fibers"></a>`cor::fibers` << [def::cost](#25_comparison/3_records::def::cost), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal)

**Corollary (Fibers of the selected action).**
For any current action with $\log n>20a$ and any nonempty $W\subseteq Y^{\lfloor Q^{1/5}\rfloor}$,

$$
                     h(q_\Gamma W)\le h(\alpha_\Gamma W)+O(E).
$$

**Proof.**
Apply [record](#25_comparison/3_records::lem::record) to each fiber of $\alpha_\Gamma$ on $W$. The second alternative would require a large unselected factor of relative density at least $h_\flat/B$ with diameter above $D_*$. By [comparison](1_weight.md#25_comparison/1_weight::lem::comparison) its diameter is at most $D_1<D_*$. Sum the resulting bounds on the number of radical images over the fibers and take logarithms. $\blacksquare$
