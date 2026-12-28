---
namespace: 25_comparison/9_classes
imports:
  - 4_restriction.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../4_sections/1_setup.md
  - ../4_sections/6_simple.md
  - ../6_diameter/1_record.md
  - ../6_diameter/2_socle.md
  - ../7_local/2_trace.md
  - ../7_local/3_chains.md
  - ../8_soluble/4_visible.md
  - ../16_closures/2_perfect.md
---

# Short supports and centralizer chains

All results in this module apply to arbitrary finite groups of log order at most $X$. They will be used both before and after choosing a large initial set.

---

<a id="25_comparison/9_classes::lem::permutation"></a>`lem::permutation` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (Arbitrary permutation groups).**
For any $G\le S_r$, $r\ge1$,

$$
                       \log(2+\Delta(G))\ll\sqrt r\log^3(2r).
$$

**Proof.**
Cycle lengths at most $\sqrt r$ contribute a divisor of $\lfloor\sqrt r\rfloor!$ to an element order. The remaining cycles number at most $\sqrt r$. Thus the log order of any element in any section is $O(\sqrt r\log(2r))$. An abelian section needs at most $O(r\log(2r))$ generators from any given generating set, by successive doubling. Writing a product of powers gives the same bound $O(\sqrt r\log(2r))$ on the log of twice its diameter plus one.

For an extension with kernel and quotient diameters bounded by $d_1,d_2$ respectively, the diameter $d$ satisfies $2d+1\le(2d_1+1)(2d_2+1)$ by [schreier](../6_diameter/2_socle.md#6_diameter/2_socle::lem::schreier). By [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) a soluble section has derived length $O(\log(2r))$, so its log diameter cost is $O(\sqrt r\log^2(2r))$.

Pass to the quotient by the radical. Each factor of its socle has a faithful permutation action of degree at most $r$ by [permutation_quotient](../4_sections/6_simple.md#4_sections/6_simple::lem::permutation_quotient). Hence each has polynomial diameter in $r$ by [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) and [power](../6_diameter/1_record.md#6_diameter/1_record::lem::power) for nonalternating factors and [alternating](../6_diameter/1_record.md#6_diameter/1_record::prop::alternating) otherwise. The direct product bound of [EMST](../references.md#references::ref::EMST) gives polynomial diameter for the socle, since the number of factors and maximum rank are $O(r\log(2r))$.

Each simple factor has order divisible by four by the classification and order formulas in [Wilson](../references.md#references::ref::Wilson). The exponent of two in $r!$ is less than $r$, so there are at most $r/2$ factors. The quotient above the socle is an extension of a permutation group on these factors by a soluble group, by [socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle) and [NikolovSegal](../references.md#references::ref::NikolovSegal). Iterate on this permutation group. There are $O(\log(2r))$ rounds with the same upper bounds on each cost. $\blacksquare$

---

<a id="25_comparison/9_classes::def::setup"></a>`def::setup` << [25_comparison/4_restriction::def::parts](4_restriction.md#25_comparison/4_restriction::def::parts), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Definition (A short model for the action).**
Let $h(H)\le X$, $K=\log X$ and $Q=X^{C_0}$ for fixed $C_0\ge C_{\rm soc}$ from [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small). Use a symmetric generating set $Y$ of $H$ containing $1$. Assume on $Y^{Q^{10}}$ a model of dimension $d\le X^3$, error at most $X^{-1000}$, fixed trace gap $0<\gamma<1$ and distance at least $10^{-5}$ from the identity at nonidentity elements. Write $q=q_H$ for the radical quotient map.

---

<a id="25_comparison/9_classes::lem::all_large"></a>`lem::all_large` << [def::setup](#25_comparison/9_classes::def::setup), [25_comparison/4_restriction::def::parts](4_restriction.md#25_comparison/4_restriction::def::parts), [16_closures/2_perfect::def::perfect](../16_closures/2_perfect.md#16_closures/2_perfect::def::perfect)

**Lemma (Testing the full large product).**
In the above setup,

1. $P^+(H)$ has generators in $Y^{Q^3}$.
2. For $z\in Y^{Q^4}$ the equality $\alpha_H^+(z)=1$ is equivalent to $z\in C_H(P^+(H))$.
3. In the action on all large factors every chain of intersections with individual centralizers has fewer than $\lceil10^6\gamma^{-2}K\rceil$ strict drops if the tests and witnesses lift in $Y^Q$.

**Proof.**

1. **Generators.** For each large factor take a generator from [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base) nontrivial there. Apply [remove](../6_diameter/2_socle.md#6_diameter/2_socle::lem::remove) to all small factors in its support with conditional diameter at most $Q^{1/100}$. The result has length $O(Q^{1+1/100}X^3)<Q^2$, still acts nontrivially there and lies over the large product. The normal closure $D$ of all these elements maps onto that product by [coordinate_kernels](../4_sections/1_setup.md#4_sections/1_setup::lem::coordinate_kernels). Hence $U^+(H)/D$ is soluble and $D^{(\infty)}=P^+(H)$, also for the empty product.

   By [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) the group $D$ has generators of length at most $Q^2+2\lceil2X\rceil$. Apply [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) to the soluble quotient $D/D^{(\infty)}$ and the first $\lceil4\log_2 X\rceil$ derived groups of $D$. This gives generators of length $O(X^9(Q^2+X))\le Q^3$.

2. **Action kernel.** Write $P'=P^+(H)$. Apply [centralize](../16_closures/2_perfect.md#16_closures/2_perfect::thm::centralize) to $P'\le H$ and $\operatorname{Rad}H$ with $r=Q^4$. The radius $rQX^{300}$ fits. For $z$ in the indicated kernel each commutator $[a,z]$ for a generator $a$ from part 1 lies in $P'\cap\operatorname{Rad}H$ and has length at most $4r$, hence is central in $P'$.

   Now $[ab,z]=a[b,z]a^{-1}[a,z]$ shows that $a\mapsto[a,z]$ on $P'$ is a homomorphism into its center. Perfectness kills it. The converse follows by surjectivity onto $A^+(H)$.
3. **Short tests.** A test and a witness commute in the action precisely when their lifts commute modulo $C_H(P')$, by part 2 on their commutator. Apply [quotient_chain](../7_local/3_chains.md#7_local/3_chains::lem::quotient_chain) with $N=P'$ and radius $Q^4$, using [nesting](4_restriction.md#25_comparison/4_restriction::lem::nesting) for normality. $\blacksquare$

---

<a id="25_comparison/9_classes::lem::classes"></a>`lem::classes` << [def::setup](#25_comparison/9_classes::def::setup), [6_diameter/2_socle::def::socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates)

**Lemma (Maximal support classes).**
For a word $x$ with $q(x)$ in the socle use the support on its large coordinates only. Say that $i\preceq j$ if occurrence of $i$ forces occurrence of $j$ on all such words of length at most $r$. There is an integer $r\in[Q^{.21},Q^{.22}]$ for which $H$ preserves this preorder. With that choice,

1. Every nonempty support at radius $r$ contains a maximal equivalence class. The group permutes the maximal classes.
2. For each maximal class $C$ and each $i\in C$ there is a word of length at most $Q^{1/4}$ whose radical image belongs to the socle, is nontrivial at $i$ and has large support contained in $C$.
3. There are $O_\gamma(K)$ maximal classes.

**Proof.**

1. **Invariance.** At most $X^2$ ordered pairs can disappear as the radius increases. Choose $r$ in the interval such that the relation agrees at $r$ and $r+2$. Conjugation of a word by a letter adds at most two to its length. Thus each letter and its inverse preserve the relation. Nonempty supports are upward closed and the quotient order is finite.
2. **Intersection.** Every large coordinate occurs by [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base). For each $j$ outside $C$ choose a word witnessing $i\npreceq j$, and add a socle generator nontrivial at $i$. Combine these at most $X+1$ words by a balanced tree. At each pair $x,y$ take $[x,y^g]$ with $g$ of length at most $\lceil2X\rceil$ in the socle generators. Such a conjugator preserves all coordinates and can be chosen to leave the commutator nontrivial at $i$ by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation). Supports intersect. Each level changes a length bound $s$ to at most $4s+4\lceil2X\rceil Q^{1/10}$, so the final length is $O(X^2(r+XQ^{1/10}))<Q^{1/4}$.
3. **Counting.** For each class take the word from part 2 and a conjugate by a socle word as there which does not commute with it at $i$. Both lengths are below $Q$. In the action on all large factors, the second word commutes with the first words of all other classes because their large supports are disjoint. Each pair therefore witnesses a strict drop. Apply [all_large](#25_comparison/9_classes::lem::all_large). $\blacksquare$

---

<a id="25_comparison/9_classes::lem::quotient"></a>`lem::quotient` << [def::setup](#25_comparison/9_classes::def::setup), [25_comparison/4_restriction::def::parts](4_restriction.md#25_comparison/4_restriction::def::parts)

**Lemma (Centralizers in the radical quotient).**
For tests and candidates lifting to $Y^Q$, a chain of intersections with centralizers of individual elements in $qH$ has $O_\gamma(K^3)$ strict drops, starting with any subset.

**Proof.**
Use [coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates) at the enlarged power $Q'=Q^8$ to define the visible small factors. Their product lifts within $Y^{Q'}$ by [visible](../6_diameter/2_socle.md#6_diameter/2_socle::lem::visible). Since $Q'X^{300}\le Q^{10}$, [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size) and [Kohl](../references.md#references::ref::Kohl) bound the log order of the action $\varphi$ on these factors by $O_\gamma(K^2\log(2+K))$, including the permutation and all individual isomorphisms.

If $z$ has length at most $4Q$ and acts trivially on both this small product and the full large product, then $q(z)=1$. Otherwise some socle generator $c$ from [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base) at $Q$ gives a commutator $[z,c]$ with nontrivial socle image by [socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle). Its length is at most $8Q+2Q^{1/10}<(Q')^{1/4}$, and only small factors outside the visible set can occur. This contradicts visibility at $Q'$.

At each strict drop retain a removed witness. Its commutator with the test is detected by one of these two actions. For the subsequence detected by $\alpha_H^+$ apply [all_large](#25_comparison/9_classes::lem::all_large), since each witness passed all earlier tests. For the subsequence detected by $\varphi$ each such test strictly decreases the subgroup centralizing all previous tests of that subsequence in $\varphi(H)$. Each decrease has index at least two. Adding the two bounds proves the assertion. $\blacksquare$
