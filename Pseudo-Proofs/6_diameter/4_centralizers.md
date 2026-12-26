---
namespace: 6_diameter/4_centralizers
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../3_support/2_counting.md
  - ../3_support/3_movement.md
  - ../4_sections/1_setup.md
  - ../4_sections/4_soluble.md
  - ../4_sections/6_simple.md
  - ../4_sections/7_dimensions.md
  - ../4_sections/8_products.md
  - 1_record.md
  - 2_extremum.md
  - 3_socle.md
---

# Bounds for centralizers in displacement balls

Use the short model $\pi$ of dimension $d$ and the long model of [models](2_extremum.md#6_diameter/2_extremum::lem::models). The two models need not agree on their common domain.

---

<a id="6_diameter/4_centralizers::lem::transfer"></a>`lem::transfer` << [6_diameter/2_extremum::as::extremal](2_extremum.md#6_diameter/2_extremum::as::extremal), [6_diameter/3_socle::def::coordinates](3_socle.md#6_diameter/3_socle::def::coordinates), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [4_sections/1_setup::as::local_data](../4_sections/1_setup.md#4_sections/1_setup::as::local_data)

**Lemma (Reduction to the radical and the small factors).**
Let $x\in P$ be large in support and $1\le r\le Q^{30}$. Put $Y=C_P(x)\cap V_r$ and apply the socle notation to $\Gamma=\langle Y\rangle$. Then

$$
 \log|Y|\ll h/(\log X)^6 +\log|\mathcal R\cap V_{2r}|
                    +\log(|M|!)+\sum_{j\in M}\log |T_j| .
$$

Every element of the product on $M$ lifts to $V_{rQ}$ with soluble kernel.

**Proof.**
The lifting assertion is [visible](3_socle.md#6_diameter/3_socle::lem::visible) since a word of $Y$-length $m$ lies in $V_{mr}$ for $m\ge1$. In [records](3_socle.md#6_diameter/3_socle::lem::records) use

$$
        I=\left\{i\text{ large}:\frac{h_i}{\log|T_i|}
                                  <\frac{h}{(\log X)^6 B}\right\}.
$$

Since $\sum_i\log|T_i|\le B$, the first alternative gives the claimed inequality.

Otherwise take the element given by the second alternative. Its support $J$ contains a large index $i$ and misses $I$. For all $j\in J$,

$$
          \log|T_j|\le\log|\Gamma|\le\log|C_P(x)|\le(1-\delta/4)B
$$

by [centralizer](../1_foundations/3_classical.md#1_foundations/3_classical::lem::centralizer). If $j$ is large then $j\notin I$, so [choice](2_extremum.md#6_diameter/2_extremum::lem::choice) gives $\Delta(T_j,S_j)\le D Q^{-2000}$. If $j$ is small this follows from [small](1_record.md#6_diameter/1_record::lem::small) and $D\ge Q^{10^{18}}/2$.

Thus [isolate](3_socle.md#6_diameter/3_socle::lem::isolate) gives lifts of the entire $T_i$ under $q$ in

$$
                       V_{r Q^2 DQ^{-2000}}\subseteq V_{D Q^{-1500}} .
$$

The kernel is $\mathcal R$. Apply [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section) to the long model, with $s=D Q^{-1500}$ and $R=D Q^{-1000}$. Here $R/s=Q^{500}\ge X^{300}$ and $Q^{-9}\le X^{-1000}$ eventually. This forces the nonalternating $T_i$ to satisfy $\log|T_i|\le C_*(\log X)^2$, contradicting its being large. $\blacksquare$

---

<a id="6_diameter/4_centralizers::lem::first"></a>`lem::first` << [6_diameter/2_extremum::as::extremal](2_extremum.md#6_diameter/2_extremum::as::extremal), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [4_sections/7_dimensions::as::displacement](../4_sections/7_dimensions.md#4_sections/7_dimensions::as::displacement)

**Lemma (First count and exclusion of small support).**
There is an absolute $c>0$ such that $T(V_{Q^{32}})\le1-c$. Every nonidentity element in $V_{Q^{20}}$ is large in support, and

$$
  \max_{1\ne x\in V_{Q^{20}}}
       \log|C_P(x)\cap V_{Q^{30}}|=o(h/\log\log X).
$$

**Proof.**
Use $V_{Q^{32}}$ as the generating set of $P$. Its word ball of radius $X^{10k}$ is in $V_{Q^{33}}$ for the fixed $k$ of [movement](../3_support/3_movement.md#3_support/3_movement::thm::movement). The short model applies there. The theorem gives the state bound and

$$
             \|\pi(y)-I\|_2^2\gg\sqrt h\qquad(1\ne y\in V_{Q^{32}}),
$$

since the new generating set contains $S$. This dominates $\log^5(2d)$ by the model bounds $d\ll h$ and $h\to\infty$.

First take any $x\in P$ large in support. Apply [transfer](#6_diameter/4_centralizers::lem::transfer) with $r=Q^{30}$. For the short model use $s=Q^{31}$ and $R=Q^{40}$, so $R\ge sX^{300}$ and $V_{sX^{200}}\subseteq V_{Q^{32}}$. The set $\mathcal R\cap V_{2r}$ generates a soluble subgroup. By [soluble_count](../4_sections/4_soluble.md#4_sections/4_soluble::thm::soluble_count) and the first bound of [product_count](../4_sections/8_products.md#4_sections/8_products::thm::product_count), the radical and product terms cost $O(d)$ altogether, also when $M$ is empty. This gives

$$
           \log|C_P(x)\cap V_{Q^{30}}|\ll h/(\log X)^6+d=o(h/\log\log X).
$$

Now take the word balls for the generating set $V_{Q^{20}}$. Their log sizes at radii $1$ and $X^{10}$ are respectively at least $h$ and at most

$$
            \log |V_{Q^{21}}|\le h (\log X)^{21/10^5}\le h\log X
$$

by [choice](2_extremum.md#6_diameter/2_extremum::lem::choice). If this generating set contained a nonidentity element of small support, [low_support](../3_support/2_counting.md#3_support/2_counting::cor::low_support) would give some element large in support with log centralizer size at least $h/8$ inside $V_{Q^{21}}$. This contradicts the preceding count. $\blacksquare$

---

<a id="6_diameter/4_centralizers::lem::second"></a>`lem::second` << [6_diameter/2_extremum::as::extremal](2_extremum.md#6_diameter/2_extremum::as::extremal), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [4_sections/4_soluble::as::small_coefficient](../4_sections/4_soluble.md#4_sections/4_soluble::as::small_coefficient)

**Lemma (Second count).**
If $T(V_{Q^{10}})\le (\log X)^{-12}$, then

$$
  \max_{1\ne x\in V_{Q^8}}\log|C_P(x)\cap V_{Q^8}|
          \ll h/(\log X)^6 + (\log X)^6(1+d (\log X)^{-24}).
$$

**Proof.**
All these $x$ are large in support by [first](#6_diameter/4_centralizers::lem::first). Apply [transfer](#6_diameter/4_centralizers::lem::transfer) with $r=Q^8$. This time $s=Q^9$ gives $V_{sX^{200}}\subseteq V_{Q^{10}}$. The minimizing state on $V_{Q^{10}}$ supplies the small coefficient bound with $\tau=(\log X)^{-12}$. The second bounds in [soluble_count](../4_sections/4_soluble.md#4_sections/4_soluble::thm::soluble_count) and [product_count](../4_sections/8_products.md#4_sections/8_products::thm::product_count) now pay for the radical and the product. $\blacksquare$
