---
namespace: 14_extremum/1_dimension
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../2_models/7_compression.md
  - ../4_sections/6_simple.md
  - ../5_caps/5_obstruction.md
  - ../6_diameter/1_record.md
  - ../6_diameter/2_extremum.md
  - ../6_diameter/3_socle.md
  - ../6_diameter/4_centralizers.md
  - ../6_diameter/5_diameter.md
  - ../12_coordinates/1_modules.md
---

# A preliminary bound using the natural dimension

Throughout the refinement we retain the alternating-group assumption<sup>[alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)</sup>. We use the bound of [diameter](../6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) first to set a fixed polynomial scale for taking sections and then to shorten the induction for classical groups. The dimension estimate is needed only to place a hypothetical counterexample in the range where restriction of natural modules is effective.

---

<a id="14_extremum/1_dimension::lem::polynomial_sections"></a>`lem::polynomial_sections` << [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [6_diameter/3_socle::as::range](../6_diameter/3_socle.md#6_diameter/3_socle::as::range), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (A fixed power for sections).**
There is an absolute $C_0\ge 10000$ for which $Q=X^{C_0}$ satisfies the section range<sup>[range](../6_diameter/3_socle.md#6_diameter/3_socle::as::range)</sup> at every sufficiently large $X$.

**Proof.**
For nonabelian simple $T$ of log order $b\le C_*(\log X)^2$, [diameter](../6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter) gives

$$
             \log\Delta(T)\ll\log^2(2b)\ll(\log\log X)^2 .
$$

The alternating input and the bounded-rank bound of [PyberSzabo](../references.md#references::ref::PyberSzabo) deal with the remaining small factors, up to a finite list. All therefore have polynomial diameter in $X$. As in the direct product estimate in [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small), the bound of [EMST](../references.md#references::ref::EMST) adds a polynomial factor.

For a transitive group of degree at most $X$ use the transitive bound in that same reference. Alternating factors have bounded ratio of log diameter to log minimum permutation degree. For nonalternating factors, writing $\mu(T)$ for this degree and applying [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree), we get

$$
 \frac{\log\Delta(T)}{\log\mu(T)}
       \ll \frac{\log^2(2b)}{\sqrt b}=O(1).
$$

The transitive group thus also has polynomial diameter. Choose $C_0$ at least one hundred times a common exponent. $\blacksquare$

---

<a id="14_extremum/1_dimension::lem::dimension"></a>`lem::dimension` << [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Natural dimension bound).**
Let $T$ be a nonabelian finite classical simple group of natural dimension $a$, with $\log|T|\le X$. For sufficiently large $X$, writing $K=\log X$, $\lambda=\log K$, we have

$$
             \log\Delta(T)\ll K\left(\log(2a)+K/\lambda\right).
$$

**Proof.**
Suppose the ratio of the left side to the displayed right-hand expression tends to infinity, say with values $M$. Define

$$
           u=K\min\{K,\sqrt M\},\qquad Q=e^u .
$$

Then $K=o(u)$, $u\le K^2$ and $u=o(MK)$. All small factors have log diameter $O(K)$ by [polynomial_sections](#14_extremum/1_dimension::lem::polynomial_sections). For each large group $U$ of log order $b\le X$ and natural dimension $a_U$, and each symmetric generating set $J$ containing $1$, put

$$
 F(U,J)=10^{18}u(1+\log a_U)
             +\frac{10^5u}{\lambda}\log\frac b{\log|J|}.
$$

By [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) some large group violates $D_0(J)\le e^{F(U,J)}$, since the budget at $T$ is $O(u(\log(2a)+K/\lambda))$. Take a violating group $P$ of least order. On it use the extremal set<sup>[extremum](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::extremum)</sup> $S$ with this budget, $B=\log|P|$, $h=\log|S|$ and $D=\lfloor e^{F(P,S)}\rfloor$.

We verify explicitly the inputs that replace the record in the proof of the preliminary bound.

The growth estimate [growth](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::growth) gives $S=V_1$ and $\log|V_s|\le h s^{\lambda/(10^5u)}$ for $s\ge1$. We have $D\ge Q^{10^{18}}/2$, $\log D_+=O(uK)$ and movement by [movement](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::movement). The proof of [models](../6_diameter/2_extremum.md#6_diameter/2_extremum::lem::models) uses just these estimates, $K=o(u)$ and the comparison with diameter.

In detail, [local_model](../2_models/7_compression.md#2_models/7_compression::thm::local_model) applies at radii $Q^{40}$ and $D Q^{-1000}$. The short dimension satisfies $d\ll 1+hK^{290/10^5}/u$ and packing $V_Q$ gives $d^2\gg\max(u,h)$. Thus $d\ll hK^{.01}/u$, $h\gg u^2 K^{-.02}$ and $K\lambda=o(h)$. Both models have dimension at most $X^3$ and error at most $Q^{-9}$.

The only use of a smaller-order comparison in [transfer](../6_diameter/4_centralizers.md#6_diameter/4_centralizers::lem::transfer) is inside a centralizer of an element of large support. Write $\delta=2^{-32}$. By [central_dimension](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::central_dimension) every large socle factor $U$ there has $a_U\le (1-\delta)a_P$. It has strictly smaller order by the trivial center of $P$. For $\log|J|/b\ge h/(K^6B)$, minimality and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) yield

$$
 \log\Delta(U,J)
 \le F(P,S)-10^{18}u\log(1/(1-\delta))+6\cdot10^5 u+O(K)
 \le \log D-2000u .
$$

This suffices in every application of isolation. Indeed the small factors have diameter $X^{O(1)}=Q^{o(1)}$ and $Q$ satisfies [range](../6_diameter/3_socle.md#6_diameter/3_socle::as::range). For large factors below the density threshold the sum of the log sizes of their inner alphabets is at most $h/K^6$. For the remaining support, the lifted length bound is $Q^{30}Q^2D Q^{-2000}\le D Q^{-1500}$ and [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section) applies to the long model. This gives exactly the radical and visible terms of [transfer](../6_diameter/4_centralizers.md#6_diameter/4_centralizers::lem::transfer).

For clarity, the rest of that proof uses no further order comparisons. With the two models above the proof of [first](../6_diameter/4_centralizers.md#6_diameter/4_centralizers::lem::first) bounds log centralizers for large support by $O(h/K^6+d)=o(h/\lambda)$. The same small-support exclusion applies because $\log|V_{Q^{21}}|\le hK^{21/10^5}$. The uniform state gap there uses $X^{10k_0}\le Q$ for a fixed integer $k_0$, which follows from $K=o(u)$.

The proof of [improve](../6_diameter/5_diameter.md#6_diameter/5_diameter::lem::improve) now applies with $W=1+12\lambda$. Its volume comparison uses just the growth estimate and $u/\lambda^2\to\infty$. Thus $T(V_{Q^{10}})\le K^{-12}$ for the short model. By [floor](../6_diameter/5_diameter.md#6_diameter/5_diameter::lem::floor), $d^{-2}\le e^{-h}+(K^{-12}+Q^{-9})^2$, so $h\gg d\gg K^{12}$. The second count of [second](../6_diameter/4_centralizers.md#6_diameter/4_centralizers::lem::second) gives log centralizers at radius $K^6$ bounded by

$$
 O\big(h/K^6+K^6(1+d K^{-24})\big)=O(h/K^6).
$$

With $\log|V_{K^6}|\le h\exp(6\lambda^2/(10^5u))=h+o(h)$, [local_obstruction](../5_caps/5_obstruction.md#5_caps/5_obstruction::thm::local_obstruction) at $W=1+4K$ gives $T(V_2)< X^{-4}$. But [floor](../6_diameter/5_diameter.md#6_diameter/5_diameter::lem::floor) implies $T(V_2)\ge 1/(2d)>X^{-4}$. This contradiction completes the dimension bound. $\blacksquare$
