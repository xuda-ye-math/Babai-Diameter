---
namespace: 11_residuals/3_normal
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../3_sections/1_setup.md
  - ../3_sections/2_blocks.md
  - ../3_sections/6_simple.md
  - ../5_diameter/1_bounds.md
  - ../5_diameter/2_socle.md
  - ../7_soluble/2_visible.md
  - ../10_scales/1_parameters.md
  - 1_generation.md
  - 2_quotients.md
---

# Normal subgroups in the quotient

We work in an admissible quotient. A bound on the lengths of generators and a bound on the lengths of all elements have different consequences here.

---

<a id="11_residuals/3_normal::lem::radical_bound"></a>`lem::radical_bound` << [11_residuals/1_generation::def::residual](1_generation.md#11_residuals/1_generation::def::residual), [11_residuals/2_quotients::as::ambient](2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](2_quotients.md#11_residuals/2_quotients::def::quotient), [5_diameter/2_socle::def::socle](../5_diameter/2_socle.md#5_diameter/2_socle::def::socle)

**Lemma (Order after removing the soluble radical).**
For $J\le Q$ write $F=J/\operatorname{Rad}J$. Suppose either that $J\in\mathcal C$ has generators of original length at most $P^{50}$, or that every element of $J$ has original length at most $P^{50}$. In both cases $J\in\mathcal C$ and

$$
        h(F)\le h(\operatorname{Aut}F)\ll W^2\log(2W).
$$

**Proof.**
Let $E=\operatorname{Soc} F$. In the first case [generation](1_generation.md#11_residuals/1_generation::lem::generation) applies with trivial residual, by [functoriality](1_generation.md#11_residuals/1_generation::lem::functoriality) and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Hence all elements of $E$ have lifts of original length at most $P^{50}Y^{O(1)}\le P^{51}$. In the second case take lifts directly in $J$. Use the full inverse image of $E$ in $J$ and a symmetric collection of these lifts containing $1$. Its restricted kernel is soluble, being contained in $\operatorname{Rad}J$.

Take $s=P^{51}$ and local parameter $Z=P^3$ in [local_data](../3_sections/1_setup.md#3_sections/1_setup::as::local_data), using original length in $Q$. The total log order is at most $X\le Z$. The restricted kernel has derived length at most $3W+9$ by [derived_words](../3_sections/1_setup.md#3_sections/1_setup::lem::derived_words), which is less than $\lceil4\log_2 Z\rceil$. The model in [amplification](2_quotients.md#11_residuals/2_quotients::cor::amplification) covers $sZ^{300}\le u_0$, with error at most $Z^{-1000}$, dimension $d'\le Y^{C_d}\le Z^3$, operator separation and a fixed trace gap.

Thus [visible_size](../7_soluble/2_visible.md#7_soluble/2_visible::lem::visible_size) with the trace gap, for the $l$ factors of $E$, gives

$$
 h(E)+\log(l!)\ll
      \log^2(2d')\log(2+\log(2d'))\ll W^2\log(2W).
$$

Apply [automorphisms](1_generation.md#11_residuals/1_generation::lem::automorphisms). The upper bound is $o(W^{5/2})$, so $F$ and hence also $J$ belong to $\mathcal C$. $\blacksquare$

---

<a id="11_residuals/3_normal::lem::moving_points"></a>`lem::moving_points` << [11_residuals/1_generation::def::residual](1_generation.md#11_residuals/1_generation::def::residual), [11_residuals/2_quotients::as::ambient](2_quotients.md#11_residuals/2_quotients::as::ambient), [5_diameter/2_socle::def::socle](../5_diameter/2_socle.md#5_diameter/2_socle::def::socle), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (Permutations moving many points).**
For fixed $c\ge1$ and $\alpha>0$ there is a fixed $C$ with the following property. Suppose $L\le\operatorname{Sym}(d')$, $d'\le Y^c$, is given with a generating set. If every nonidentity element of word length at most $Y^C$ moves at least $\alpha d'$ points, then $L\in\mathcal C$.

**Proof.**
Set $\widehat X=\lceil Y^{2c+3}\rceil$. We have $h(L)\le d'\log(2d')\le\widehat X$. Put $F=L/\operatorname{Rad}L$, $E=\operatorname{Soc}F$. The lemma [base](../5_diameter/2_socle.md#5_diameter/2_socle::lem::base) gives generators for $E$ with lifts of length $\widehat X^{O(1)}$.

Every simple factor $T$ of $E$ is a quotient of a subgroup of $L$. By [permutation_quotient](../3_sections/6_simple.md#3_sections/6_simple::lem::permutation_quotient) it acts nontrivially and hence faithfully on at most $d'$ points. For $T\simeq A_n$, comparison of orders gives $n\le d'$, and [alternating](../5_diameter/1_bounds.md#5_diameter/1_bounds::prop::alternating) bounds its diameter polynomially in $d'$. For the other factors use [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) and [power](../5_diameter/1_bounds.md#5_diameter/1_bounds::lem::power) to obtain

$$
 h(T)\ll\log^2(2d'),\qquad
 \log\Delta(T)\ll\log^{.70}(2d').
$$

By [product](../5_diameter/1_bounds.md#5_diameter/1_bounds::lem::product), every element of $E$ therefore has a lift of length at most $\hat s=\widehat X^{C_1}$ for an absolute $C_1$ sufficiently large, also when $E=1$. Here only the permutation degree was used to pay for the simple factors.

Take $C$ so large that $Y^C\ge\hat s\widehat X^{200}$. The permutation matrices of $L$ give an exact representation with operator separation at least one by testing a moved basis vector, and trace gap at least $\alpha$ on that ball. The total order bound gives the local volume condition at $\widehat X$ and also the derived length condition for the soluble kernel of the chosen lifts by [derived_words](../3_sections/1_setup.md#3_sections/1_setup::lem::derived_words). Thus [visible_size](../7_soluble/2_visible.md#7_soluble/2_visible::lem::visible_size) and [automorphisms](1_generation.md#11_residuals/1_generation::lem::automorphisms) yield $h(F)\ll_{c,\alpha}W^2\log(2W)$. This places $F$ and $L$ in $\mathcal C$. $\blacksquare$

---

<a id="11_residuals/3_normal::lem::abelian"></a>`lem::abelian` << [11_residuals/1_generation::def::residual](1_generation.md#11_residuals/1_generation::def::residual), [11_residuals/2_quotients::as::ambient](2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](2_quotients.md#11_residuals/2_quotients::def::quotient), [3_sections/2_blocks::def::block_data](../3_sections/2_blocks.md#3_sections/2_blocks::def::block_data)

**Lemma (Absence of a short abelian normal subgroup).**
If $J\triangleleft\overline D$ is abelian and generated by elements of original length at most $P^{45}$, then $J=1$.

**Proof.**
By [centralizers](1_generation.md#11_residuals/1_generation::lem::centralizers) we have $C_Q(\overline D)=1$. By [functoriality](1_generation.md#11_residuals/1_generation::lem::functoriality), $\mathcal P(\overline D)=\overline D$. Take a symmetric generating set $B$ of $\overline D$ containing $1$ of original length at most $P^7$ from [generation](1_generation.md#11_residuals/1_generation::lem::generation), applied to $U$.

In $\overline D$ use original length, $s=P^{45}$, local parameter $Z=P^3$ and the model of [amplification](2_quotients.md#11_residuals/2_quotients::cor::amplification) of dimension $d'$. The assumptions of [matrix_data](../3_sections/1_setup.md#3_sections/1_setup::as::matrix_data) hold since $sZ^{300}\le u_0$, $d'\le Z^3$ and $P^{-10000}\le Z^{-1000}$.

Apply [block_action](../3_sections/2_blocks.md#3_sections/2_blocks::lem::block_action) to the normal subgroup $J$ of $\overline D$ with center $J$ itself. Replace each block by as many points as its dimension. A permutation of the blocks takes the $i$-th point in each to the $i$-th point of its image block. Denote these local permutations by $\sigma(y)$ and put $L=\langle \sigma(B)\rangle\le\operatorname{Sym}(d')$.

Fix the exponent $C$ from [moving_points](#11_residuals/3_normal::lem::moving_points) for $c=C_d$ and $\alpha=1/8$. Every word in these permutations of length at most $Y^C$ is $\sigma(y)$ for the corresponding word $y$ in $B$. Indeed every prefix has original length at most $Y^C P^7\le sZ^{90}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), and the permutations multiply exactly on this domain. For $\sigma(y)\ne1$, the block lemma gives a nonidentity $[y,a]$ of original length at most $sZ^{120}$ such that the amplified model $\pi$ satisfies

$$
        d'\le\|\pi([y,a])-I\|_2^2\le 4m(\sigma(y))+o(1).
$$

The first bound uses the trace gap $1/2$. Here $m$ counts moved points in this expanded permutation representation. Thus $L\in\mathcal C$.

Form the group of pairs

$$
             J_0=\langle (b,\sigma(b)):b\in B\rangle
                         \le\overline D\times L .
$$

Both projections are onto. Its residual projects onto $\overline D$ in the first coordinate and onto $1$ in the second by [functoriality](1_generation.md#11_residuals/1_generation::lem::functoriality). Since

$$
          h(J_0)\le X+d'\log(2d')\le Y^{2C_d+3},
$$

[generation](1_generation.md#11_residuals/1_generation::lem::generation) supplies generators for this residual of length $Y^{O(1)}$ in the pairs. These words also lie within the domain of exact local multiplication at every prefix. Thus their first coordinates generate $\overline D$ and fix all blocks.

Their original lengths are at most $P^7Y^{O(1)}\le sZ^{80}$. The generators of $J$ also have length at most $sZ^{80}$. The last assertion of [phase_rules](../3_sections/2_blocks.md#3_sections/2_blocks::lem::phase_rules) shows that the two sets of generators commute. Consequently $J\le Z(\overline D)=1$. $\blacksquare$

---

<a id="11_residuals/3_normal::thm::exclusion"></a>`thm::exclusion` << [11_residuals/2_quotients::as::ambient](2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](2_quotients.md#11_residuals/2_quotients::def::quotient), [11_residuals/1_generation::def::residual](1_generation.md#11_residuals/1_generation::def::residual), [5_diameter/2_socle::def::socle](../5_diameter/2_socle.md#5_diameter/2_socle::def::socle)

**Theorem (Two exclusions for normal subgroups).**
Let $J\triangleleft Q$. Either of the following conditions implies $J=1$.

- $J\in\mathcal C$ and it has generators of original length at most $P^{30}$.
- All elements of $J$ have original length at most $P^{30}$.

**Proof.**
We first work in $\overline D$. This group and $Q$ have generators of original length at most $P^7$, by [generation](1_generation.md#11_residuals/1_generation::lem::generation) applied to $U$, and $H=UN$. All their subgroups have log order at most $X$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack).

A nontrivial soluble normal subgroup of $\overline D$ generated in length $P^{40}$ would have a nontrivial last derived term. This term is abelian and normal in $\overline D$. The derived length is at most $3W+9$ by [derived_words](../3_sections/1_setup.md#3_sections/1_setup::lem::derived_words). By the same lemma its last term has generators of original length at most $P^{40}Y^{O(1)}\le P^{45}$. This contradicts [abelian](#11_residuals/3_normal::lem::abelian).

Suppose next that $J_0\triangleleft\overline D$ belongs to $\mathcal C$ and is generated in length $P^{35}$. By [radical_bound](#11_residuals/3_normal::lem::radical_bound) the automorphism group of $J_0/\operatorname{Rad}J_0$ has log order below the cutoff and hence belongs to $\mathcal C$. The conjugation action of $\overline D$ on that quotient is trivial since $\mathcal P(\overline D)=\overline D$ by [functoriality](1_generation.md#11_residuals/1_generation::lem::functoriality).

Thus $[\overline D,J_0]\le\operatorname{Rad}J_0$. Pairwise commutators of the two generating sets normally generate this subgroup in $\overline D$ by the argument of [combine](../5_diameter/2_socle.md#5_diameter/2_socle::lem::combine). By [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation), generators of original length at most

$$
              2(P^7+P^{35})+2\lceil2X\rceil P^7<P^{40}
$$

suffice. The soluble case gives $[\overline D,J_0]=1$, whence $J_0=1$ by [centralizers](1_generation.md#11_residuals/1_generation::lem::centralizers).

Finally, for either hypothesis of the theorem we have $J\in\mathcal C$, using [radical_bound](#11_residuals/3_normal::lem::radical_bound) in the second case. The commutator $[\overline D,J]$ is normal in $Q$, is contained in $\overline D\cap J$, and therefore belongs to $\mathcal C$. Taking the normal closure in $Q$ as above, with $P^{30}$ in place of $P^{35}$, gives generators in length $P^{35}$. The preceding paragraph makes this subgroup trivial. Now $J\le C_Q(\overline D)=1$. $\blacksquare$
