---
namespace: 29_support/1_classes
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/6_simple.md
  - ../6_diameter/1_record.md
  - ../6_diameter/2_socle.md
  - ../8_soluble/4_visible.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/8_tower.md
  - ../25_comparison/9_classes.md
---

# Large support classes

We need the short letters on a single orbit of simple factors. Taking an arbitrary projection risks losing most of the letters. Two successive comparisons of supports will give both a counting rule and a genuine quotient on which displacements can be measured.

---

<a id="29_support/1_classes::def::passing"></a>`def::passing` << [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [6_diameter/2_socle::def::socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Definition (Passing a pair of volume tests).**
Use the extremal parameters, with $K^{.524}<k=o(K)$. Write $h(A)=\log|A|$, $h=h(S)$ and

$$
 E=K^3+Kh e^{-L},\qquad e(c)=\lceil\exp(K^c)\rceil,\qquad
 T=e(.499),\quad R=e(.52).
$$

Fix integers $B_{\rm sup}\ge1101$ and $A_0>B_{\rm sup}+2000$. Use a position $\Gamma\le P$ with soluble normal subgroup $N$, projection $\pi:\Gamma\to G=\Gamma/N$, true displacement $d_N$ and balls $B(s)=\{g:d_N(g)\le s\}$. The quotient $q_\Gamma$ by the soluble radical factors through $G$. The resulting map is injective on $B(X^2)$, with representatives of mother displacement at most $X^{18}$ there by [comparison](../25_comparison/8_tower.md#25_comparison/8_tower::lem::comparison) and [representatives](../25_comparison/8_tower.md#25_comparison/8_tower::lem::representatives).

For $1\le r_N=X^{o(1)}$ take $1\in Y=Y^{-1}\subseteq\Gamma\cap V_{X^{26}}$ generating $\Gamma$ and satisfying $\pi Y\subseteq B(r_N)$. Here $V$ denotes the mother displacement balls. Put $S_N=\pi Y,\ \Sigma=\alpha_\Gamma Y,\ f=h(\Sigma)$. The volume requirements are

$$
        f\ge h e^{-4L_-},\qquad h(\Sigma^T)\le2f,\qquad
        h(B(r_N R^{A_0+2}))\le f\exp(K^{.108})+O(E).
$$

When $\log n\le20a$ we use just $\Gamma=P$, $N=1$, $d_N$ the mother displacement, $\alpha_P$ the identity with its sole simple source considered selected, $Y=S$, $r_N=1$.

The constants for taking sections and choosing models have a specified order. First fix $C_{\rm soc}$ from [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small) and put $\gamma_+=10^{-36}/4$. Choose an integer $A_+$ larger than
$10^{13}\gamma_+^{-2}+10^{12}C_{\rm soc}+10^{14}$, increasing it to meet any other prescribed fixed domain exponent. Put $m_*=10^{12}$ and fix integers

$$
 A'=A_++10m_*(A_++1)+10,\quad
 c_+>10(A'+10^{11}),\qquad C_0>100(A'+3000c_++C_{\rm soc}+10).
$$

Thus $Q=X^{C_0}$ can be used for conditional inner alphabets while the socle generators themselves use only $X^{C_{\rm soc}}$. Fix the remaining mother constants before taking extrema.

---

<a id="29_support/1_classes::lem::cost"></a>`lem::cost` << [def::passing](#29_support/1_classes::def::passing), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Lemma (Volume available for recording).**
For a passing table, $h e^{-4L_-}\le f\le h e^{26L}$. If $\log(2+d/f)=O(L)$, $F\ge f/K^{20}$, $W=K^{.51}$, $B_{\rm ad}=K^{.49}$ and $c,C$ are arbitrary positive constants then

$$
 K^c\big(E+d e^{-W}(1+W)^2+e^{CW}(1+W)^3\big)
                         =o(F e^{-B_{\rm ad}}).
$$

**Proof.**
The upper bound for $f$ is the mother volume estimate of [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison). Thus $\log f=k+O(L)$. For the term with $h e^{-L}$ use $B_{\rm ad}+4L_-+O(\log K)=o(L)$. For the dimension term use $B_{\rm ad}+O(L)=o(W)$. The two remaining terms follow from $W=o(\log f)$. $\blacksquare$

---

<a id="29_support/1_classes::def::classes"></a>`def::classes` << [def::passing](#29_support/1_classes::def::passing), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large)

**Definition (Classes and a source in each class).**
Use the socle of $\Gamma/\operatorname{Rad}\Gamma$ and all its large coordinates with alphabet $Y$ and parameter $Q$. For a source $j$ write $U_j$ for its simple group and $J_j$ for its generating set of inner actions induced by words of length at most $Q$. Call a source hard if it is selected and $\Delta(U_j,J_j)>D_*$. Take the maximal support classes $C_1,\ldots,C_m$ of [classes](../25_comparison/9_classes.md#25_comparison/9_classes::lem::classes). Thus the support comparison uses short words mapping into the socle. A coordinate precedes another if its occurrence in a support forces the other's occurrence. The classes are the maximal equivalence classes of this preorder.

Let $\Gamma^\circ$ be the kernel of the permutation of the maximal classes, $G^\circ=\pi\Gamma^\circ$, and put

$$
 S_0=G^\circ\cap S_N^{e(.51)}.
$$

For each $C_i$ choose a hard source $j_i$ if one exists and an arbitrary source otherwise. Let $O_i=\Gamma^\circ j_i$, let $\theta_i:G^\circ\to L_i$ be the action on the factors of that orbit, with $L_i$ its actual image, and put $\Omega_i=\theta_i S_0$. The full action on the visible small factors of [coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates) is denoted by $\varphi$.

---

<a id="29_support/1_classes::lem::classes"></a>`lem::classes` << [def::classes](#29_support/1_classes::def::classes), [def::passing](#29_support/1_classes::def::passing), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight), [6_diameter/2_socle::def::socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle)

**Lemma (Recovery and hard coordinates).**
These data satisfy the following properties.

1. There are $m=O(K)$ maximal classes. The stabilizer of one has index $O(K)$. Each of $\Gamma^\circ$ and $G^\circ$ is generated by its elements of length at most $e(.51)$ in $Y$ and $S_N$ respectively. Words in these kernels can be rewritten in the indicated generators without increasing their lengths.
2. A word of $Y$-length at most $Q^{.15}$ acting trivially at one source of $C_i$ acts trivially on all of $C_i$. The actions on all $O_i$ together with $\varphi$ detect the radical quotient of such words in $\Gamma^\circ$, and $h(\varphi G)=O(K^3)$.
3. $L_i$ contains all inner automorphisms on its factors and permutes them transitively. If $h(\Omega_i)\ge f/K^{20}$, then $j_i$ is hard. Each nonidentity element of $\Omega_i^{\lfloor Q^{.14}\rfloor}$ acts nontrivially at every source of $O_i$.
4. In the case $\Gamma=P,\ Y=S$ specified for small dimension, the volume requirements hold. There is one class with one source, which is hard.

**Proof.**

1. **Permutation kernel.** Use [classes](../25_comparison/9_classes.md#25_comparison/9_classes::lem::classes) with the mother model of [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows) on $Y^{\lfloor Q^{10}\rfloor}$. The class permutation factors through the radical quotient. The diameter of its image is at most $\exp O(\sqrt{K}\log^3(2K))$ by [permutation](../25_comparison/9_classes.md#25_comparison/9_classes::lem::permutation). Representatives of length bounded by this diameter give, on inserting them between successive letters of a kernel word, one kernel generator per letter of length at most twice this bound plus one. This is below $e(.51)$. Also $S_0=\pi(\Gamma^\circ\cap Y^{e(.51)})$.

2. **Detection.** Commute the word with each member of the generating set in [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base) taken at $X^{C_{\rm soc}}$. Each commutator maps into the socle and has length at most $2Q^{.15}+2X^{C_{\rm soc}/10}<Q^{.21}$. If the original word acts trivially at a source, that source is absent from all these supports. Thus its whole class is absent. On every coordinate in that class the two homomorphisms on the socle, projection and projection after conjugation, agree on the generating set. They are equal, which gives the first assertion. In particular it applies to words of length $X^4$.

   If all the indicated actions are trivial, each commutator misses every maximal class and so has no large support. Its length is below $Q^{1/4}$, hence all remaining support is visible and therefore absent. The word centralizes the socle modulo the radical. Apply [socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle). The full visible action costs $O(K^3)$ by [visible](../6_diameter/2_socle.md#6_diameter/2_socle::lem::visible) and [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size), applied with the mother model at displacement $X^{26}Q$ enlarged by $X^{300}$. The choices of outer automorphism contribute at most a constant times the sum of the log orders by [Kohl](../references.md#references::ref::Kohl).

3. **Hard sources.** Socle lifts belong to $\Gamma^\circ$, so its image contains all inner factors. Transitivity is by definition. For the last assertion, lift an $\Omega_i$ word to a $Y$ word of length at most $e(.51)Q^{.14}<Q^{.15}$ and use part 2.

   Suppose there is no hard source in a class. If all its sources have $h(J_j)\ge h e^{-L}$, every unselected one has diameter at most $D_1$ in $J_j$ by [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison). The density test applies since $\log|U_j|\le\log |P|$. Thus every source of this class has diameter at most $D_*$. By the support intersection in [classes](../25_comparison/9_classes.md#25_comparison/9_classes::lem::classes) there is a word mapping into the socle of length at most $Q^{1/4}$, with nonempty large support contained in the class. The small sources on that support have diameter below $D_*$ by [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small) and [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size).

   By [isolate](../6_diameter/2_socle.md#6_diameter/2_socle::lem::isolate) every element of one large factor then lifts over a soluble kernel into $V_s$ for $s=X^{26}Q^2 D_*$. Since $sX^{300}<DX^{-C_L}$, the model of [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows) and [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section) contradict largeness. Some source thus has $h(J_j)<h e^{-L}$. Acting on this one source costs $O(K)$ for the destination and outer isomorphism, then at most $h(J_j)$ for the inner choice by taking left differences of length at most $2e(.51)$. Part 2 shows that this determines the action on $O_i$. It follows from [cost](#29_support/1_classes::lem::cost) that $h(\Omega_i)<f/K^{20}$.

4. **Mother table.** Here $f=h$. The powers $T$ and $R^{A_0+2}$ have $L\log T/K=o(1)$ and $(A_0+2)L\log R/K=O(K^{.0204})=o(K^{.108})$. Use [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison). The single source is selected, and $\Omega_1$ contains $S$, so part 3 applies. $\blacksquare$
