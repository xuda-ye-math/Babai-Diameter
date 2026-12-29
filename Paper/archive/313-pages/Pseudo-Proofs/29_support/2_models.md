---
namespace: 29_support/2_models
imports:
  - 1_classes.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../2_models/7_compression.md
  - ../6_diameter/2_socle.md
  - ../7_local/2_trace.md
  - ../7_local/3_chains.md
  - ../7_local/4_balls.md
  - ../25_comparison/1_weight.md
  - ../28_start/5_trace.md
---

# A model on one orbit

---

<a id="29_support/2_models::def::active"></a>`def::active` << [29_support/1_classes::def::classes](1_classes.md#29_support/1_classes::def::classes), [29_support/1_classes::def::passing](1_classes.md#29_support/1_classes::def::passing)

**Definition (An active orbit).**
Call index $i$ active if $h(\Omega_i)\ge f/K^{20}$. Write $U=U_{j_i}$, $J=J_{j_i}$, and let $F_i\le L_i$ be the subgroup fixing $j_i$ and acting there by inner automorphisms. Write $\chi:F_i\to U$ for the corresponding homomorphism. The letter $U$ in this module denotes a simple group.

---

<a id="29_support/2_models::lem::source"></a>`lem::source` << [def::active](#29_support/2_models::def::active), [29_support/1_classes::def::classes](1_classes.md#29_support/1_classes::def::classes), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Lemma (Simple source and normal closure).**
For an active orbit the following assertions hold.

1. We have $D_J\ge D X^{-R_0-2}$. The index $q=[L_i:F_i]$ is $O(X)$. Choose shortest representatives $s_a$ of the left cosets $a$ of $F_i$. Then
   $$
             \chi(s_{\omega a}^{-1}\omega s_a)\in J
                                   \qquad(\omega\in\Omega_i).
   $$
2. Every nontrivial normal subgroup of $L_i$ contains the product of inner factors and has trivial centralizer. This product is not contained in $\Omega_i^{\lfloor Q^{.8}\rfloor}$.
3. Given any fixed positive integer $m$, for all sufficiently large $X$, for every subgroup $H\le L_i$ of index at most $m$ and every $1\ne x\in\Omega_i^{\lfloor Q^{.14}\rfloor}$,
   $$
                    C_{L_i}(\langle x^H\rangle)=1 .
   $$

**Proof.**

1. **Letters.** The lower bound follows from [classes](1_classes.md#29_support/1_classes::lem::classes), the definition of hardness and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison). By [Kohl](../references.md#references::ref::Kohl), $q\ll |O_i|\log |U|\le X$. Each displayed transition has a $Y$ lift of length at most $(2q-1)e(.51)<Q$, so belongs to the conditional alphabet on applying $\chi$.

2. **Inner factors.** The centralizer of the inner product group is trivial, since its center is trivial and conjugation recovers the action on its elements. A nontrivial normal subgroup therefore meets it nontrivially by commutation. The intersection is a product of simple factors invariant under a transitive permutation group, and hence the whole inner product group. If that product were covered, every inner action at the source could be lifted with $Y$-length at most $e(.51)Q^{.8}<Q$. Then $J=U$, contrary to hardness.

3. **Bounded index.** The action on cosets kills each inner factor, since $|U|>m!$. Thus $H$ contains them all. The intersection of $\langle x^H\rangle$ with the product of inner factors is normal in that product. At each source, $x$ acts nontrivially by [classes](1_classes.md#29_support/1_classes::lem::classes). Commuting it with an element supported at this source gives a commutator nontrivial there, also when $x$ moves the source. The intersection therefore projects nontrivially to every factor, proving the claim. $\blacksquare$

---

<a id="29_support/2_models::lem::orbit"></a>`lem::orbit` << [def::active](#29_support/2_models::def::active), [29_support/1_classes::def::passing](1_classes.md#29_support/1_classes::def::passing), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Long model of relative dimension).**
On $\Omega_i^{\lfloor X^{A_+}\rfloor}$ for an active $i$ there is a local unitary model of dimension $d_+$ with

$$
 \log(2+d_+/f)=O(L),\qquad d_+=X^{o(1)},\qquad
 \epsilon_+\le X^{-10^{11}} .
$$

It has absolute trace gap $\gamma_+$, and every nonidentity matrix label has operator distance at least $5\cdot10^{-5}$ from every unit scalar.

**Proof.**
Let $s=\lfloor X^{A_+}\rfloor$, $N'=\lceil X^{A_++1}\rceil$ and $s'=s(N')^{10m_*}\le X^{A'}$. Apply [local_model](../2_models/7_compression.md#2_models/7_compression::thm::local_model) to the alphabet $\Omega_i^{s'}$, with parameter $X$ and fixed integer $c_+$ as in [passing](1_classes.md#29_support/1_classes::def::passing). Part 2 of [source](#29_support/2_models::lem::source) applies since $s'X^{3000c_+}\le Q^{.8}$. The required volume is bounded by $\log |L_i|\le X$. More precisely, for any of the fixed powers $b$ used here,

$$
 h(\Omega_i^{\lfloor X^b\rfloor})
   \le h(V_{X^{27+b}})
   \le h\exp((27+b)L),
$$

by the $Y$-lifts and [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison). The resulting dimension $d$ thus has $\log(2+d/f)=O(L)$ by [cost](1_classes.md#29_support/1_classes::lem::cost). The error $X^{-9c_+}$ is at most $(N')^{-1000}$.

The images of the socle letters in [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base) at $X^{C_{\rm soc}}$ generate the full product of inner factors. By the rewriting in [classes](1_classes.md#29_support/1_classes::lem::classes) they have $\Omega_i$-length at most $X^{C_{\rm soc}/10}$.

For a test on $m_*$ nonidentity words and one target of length at most $s'$, their commutators with products of at most $m_*$ such socle letters have length less than $Q^{.14}$. Any nonidentity one therefore projects nontrivially to the chosen source. The simultaneous test of [common](../28_start/5_trace.md#28_start/5_trace::lem::common) gives a conjugator of length at most $X^{4m_*+C_{\rm soc}+10}\le N'$ succeeding on at least $m_*/24$ entries. This uses only the action on the orbit, including its permutations.

Since $d\le (N')^3$ and $h(\Omega_i^{s'})\le N'$, [trace_gap](../7_local/2_trace.md#7_local/2_trace::thm::trace_gap) now gives the assertion with dimension at most $3d$ and error at most $10(N')^{-1000}$. No multiplication of the dimension by the number of cosets is involved. $\blacksquare$

---

<a id="29_support/2_models::lem::tests"></a>`lem::tests` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Testing an entire normal closure).**
Let $D_0$ be a finite group of log order at most $X$ with symmetric generating set $\mathcal S$ containing $1$. Write $\mathcal V_s=\mathcal S^{\lfloor s\rfloor}$. Suppose there is a unitary model on $\mathcal V_{X^{51}}$ of dimension at most $X^3$, error at most $X^{-1000}$ and fixed trace gap $0<\gamma<1$. Set $K=\log X$ and

$$
 \ell=\lceil10^6\gamma^{-2}(1+K)\rceil.
$$

For any family of tests in $\mathcal V_{X^{50}}$ on any subset of $\mathcal V_{X^{50}}$, fewer than $\ell$ strict drops of the common centralizer are possible. For $u,v\in\mathcal V_{X^{10}}$ and $1\in Z=Z^{-1}\subseteq\mathcal V_{X}$, centralizing all $v^{Z^\ell}$ implies that $u$ centralizes $v^{\langle Z\rangle}$. If $C_{D_0}(\langle v^{D_0}\rangle)=1$, at most $\ell$ tests from $v^{\mathcal S^\ell}$ suffice to detect every nonidentity $u$ in the stated ball.

**Proof.**
The first assertion follows from [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain), since $10(1+\ell)X^{50}\le X^{51}$.

Use [orbit_tests](../7_local/3_chains.md#7_local/3_chains::lem::orbit_tests) with alphabet $Z$, test set $\{v\}$, candidates $\mathcal V_{X^{50}}$, $m=\ell$ and $L=\lceil2X\rceil$. Both $v^{Z^\ell}$ and $u^{Z^L}$ are in the candidate set since $X^{10}+2(\ell+L)X<X^{50}$. The order bound gives the assertion for all conjugates. Taking $Z=\mathcal S$ gives the last statement. $\blacksquare$
