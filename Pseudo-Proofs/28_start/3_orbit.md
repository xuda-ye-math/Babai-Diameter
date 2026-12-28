---
namespace: 28_start/3_orbit
imports:
  - 1_data.md
  - ../4_sections/1_setup.md
  - ../4_sections/6_simple.md
  - ../6_diameter/2_socle.md
  - ../25_comparison/9_classes.md
---

# A single orbit in a maximal class

We first keep the setwise stabilizer of a class of factors, then use one orbit of that subgroup. The index cost comes from the number of classes.

---

<a id="28_start/3_orbit::lem::slow"></a>`lem::slow` << [28_start/1_data::def::trial](1_data.md#28_start/1_data::def::trial), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates)

**Lemma (A class with a slow coordinate).**
For a passing pair write $I$ for the nonempty set of large factor indices. There are an integer $Q^{.21}\le R\le Q^{.22}$, a class $C_1\subseteq I$ with $O(K)$ translates in $H$, a coordinate $i\in C_1$ and $c_1\in Y^{Q^{1/4}}$ with the following properties.

1. Every element of $Y^R$ whose radical image is in $A_H$ has support containing either all of $C_1$ or none of it. The large support of $q_H(c_1)\in A_H$ is nonempty and contained in $C_1$.
2. We have $\Delta(T_i,S_i)>Q^2$. If an element of $Y^{Q^{.15}}$ acts trivially on $T_i$, it acts trivially on each $T_j$ with $j\in C_1$.

**Proof.**

1. **Maximal classes.** The model of [parent](1_data.md#28_start/1_data::lem::parent) restricts to $Y^{Q^{10}}$, since $X^{120}Q^{10}<X^{A_*}$. Apply [classes](../25_comparison/9_classes.md#25_comparison/9_classes::lem::classes) to these letters. Use its radius $R$ and take any maximal class $C_1$. The equivalence relation is mutual implication of occurrence at this radius, so the first support assertion holds. The same lemma supplies $c_1$ and bounds the number of maximal classes, which are permuted by $H$.

2. **Diameter and simultaneous triviality.** If every large factor in the support of $q_H(c_1)$ had conditional diameter at most $Q^2$, the small factors there would also satisfy this by [range](../6_diameter/2_socle.md#6_diameter/2_socle::as::range). By [isolate](../6_diameter/2_socle.md#6_diameter/2_socle::lem::isolate) a large factor in the support would have lifts over the radical in $Y^{Q^4}$. Use [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section) with $s=X^{120}Q^4$ in the original metric. The model from [parent](1_data.md#28_start/1_data::lem::parent) covers $sX^{300}$, so this contradicts largeness. Fix a coordinate $i$ violating that diameter bound.

   For $y$ as in the statement and $c\in\mathcal C$, $q_H([y,c])$ is in the socle and trivial at $i$. The length bound $2Q^{.15}+2Q^{1/10}<R$ makes it trivial on $C_1$. For each $j\in C_1$, conjugation by $q_H(y)$ followed by projection to $T_j$ thus agrees with the original projection on $q_H(\mathcal C)$. These homomorphisms agree on the full socle, forcing the source to be $j$ and the isomorphism to be the identity. $\blacksquare$

---

<a id="28_start/3_orbit::def::orbit"></a>`def::orbit` << [28_start/1_data::def::trial](1_data.md#28_start/1_data::def::trial), [28_start/1_data::def::setup](1_data.md#28_start/1_data::def::setup)

**Definition (Stabilizer and orbit).**
For a passing pair use the data from [slow](#28_start/3_orbit::lem::slow). Put

$$
 \begin{gathered}
     B=\operatorname{Stab}_H(C_1),\qquad
     \mathscr S=B\cap Y^{\nu_B},\qquad
     O=Bi\subseteq C_1,\qquad D=\prod_{j\in O}T_j .
 \end{gathered}
$$

The stabilizer is setwise. Identify the centerless product $D$ with its inner automorphism group. Write $\theta:B\to L$ for the conjugation action on $D$ and its image, and let

$$
          \Omega=\theta(\mathscr S),\qquad V_s=\Omega^{\lfloor s\rfloor}.
$$

Here $D$ is local notation for the product in this orbit.

---

<a id="28_start/3_orbit::lem::orbit"></a>`lem::orbit` << [def::orbit](#28_start/3_orbit::def::orbit), [28_start/1_data::def::action](1_data.md#28_start/1_data::def::action)

**Lemma (Lengths and order on the orbit).**

1. For every integer $l\ge1$ we have $B\cap Y^l\subseteq\mathscr S^l$. In particular $\mathscr S$ generates $B$. Also $h(\alpha\mathscr S)\ge f-O(\log K)$.
2. We have $D\le L\le\operatorname{Aut}(D)$, $C_L(D)=1$, and each nontrivial normal subgroup of $L$ contains $D$. Both $L$ and $\alpha B$ have trivial soluble radical.
3. We have
   $$
       D\not\subseteq V_{X^{a_X}},\qquad
       2f\ge(1-o(1))K^{.474},\qquad
       h(V_s)\le h(\Sigma^{\nu_B s})\quad(s\ge1).
   $$

**Proof.**

1. **Coset representatives.** By [slow](#28_start/3_orbit::lem::slow) the index of $B$ is $O(K)$. Choose a representative of $Y$-length $O(K)$ for every right coset $Bg$, using the connected coset graph and choosing $1$ for $B$. If a prefix has representative $r$ and the prefix extended by $y$ has representative $r'$, then $ry(r')^{-1}\in B$ has length $O(K)\le\nu_B$. Multiplying these elements for a word ending in $B$ gives the word itself.

   Choose one representative in $Y$ per value of $\alpha$. Sort these representatives by left cosets $gB$. Left division by one member of the largest class gives distinct actions in $\alpha(B\cap Y^2)$ at loss $O(\log K)$ in log size.

2. **Normal subgroups.** The preimage of the socle lies in $B$. Hence $\alpha B$ contains the inner group of the full large product and $L$ contains $D$. The centralizer of the inner group of a centerless group in its automorphism group is trivial. Thus a nontrivial normal subgroup has a nontrivial commutator with the inner product, so contains a nontrivial normal subgroup of that product. Such a subgroup contains a whole coordinate by [coordinate_kernels](../4_sections/1_setup.md#4_sections/1_setup::lem::coordinate_kernels). This excludes a soluble normal subgroup in both cases. In $L$, transitivity gives every coordinate.

3. **Noncontainment.** If $D\subseteq V_{X^{a_X}}$, every element of the inner factor $T_i$ has a lift in $B$ of $Y$-length at most $\nu_B X^{a_X}<Q$. By [coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates) this would give $S_i=T_i$, contrary to [slow](#28_start/3_orbit::lem::slow).

   The action $\theta$ factors through $\alpha$ on $B$, giving the last volume comparison. For $j=\lfloor U/\nu_B\rfloor$ the ball $V_j$ is proper in $L$ and contains a geodesic of length $j$. The first growth test now gives $2f\ge h(V_j)\ge\log(j+1)=(1-o(1))K^{.474}$. $\blacksquare$
