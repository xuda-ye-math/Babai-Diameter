---
namespace: 22_caps/2_local
imports:
  - ../4_sections/1_setup.md
  - ../4_sections/2_blocks.md
  - ../4_sections/3_columns.md
  - ../7_local/3_chains.md
  - ../7_local/4_balls.md
  - ../8_soluble/1_extraction.md
  - ../8_soluble/2_short.md
  - 1_windows.md
---

# Soluble subgroups in the short model

Throughout use detection data<sup>[detection_data](1_windows.md#22_caps/1_windows::def::detection_data)</sup> with nested windows<sup>[windows](1_windows.md#22_caps/1_windows::def::windows)</sup>, making the dimension adjustment in [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons). Write $U_a=J_{\rm loc}^{\lfloor a\rfloor}$ and $h(A)=\log|A|$. Thus $V_{R_l}\subseteq U_1$. We use $\partial A=A^{-1}A$. A superscript set denotes conjugation by all its elements.

---

<a id="22_caps/2_local::lem::short_generation"></a>`lem::short_generation` << [22_caps/1_windows::def::detection_data](1_windows.md#22_caps/1_windows::def::detection_data)

**Lemma (Normal generation and derived expressions).**
Let $H=\langle S\rangle$, $1\in S=S^{-1}\subseteq U_s$. Take $A\subseteq H\cap U_a$, $s,a\ge1$, and assume $2P(a+4Ps)\le P^C$. Then $A^{S^{2P}}$ generates the normal closure of $A$ in $H$.

In particular, if $s\le P^{40}$ and $j=o(\log P)$, the $j$th derived group of $H$ has symmetric generators containing $1$ given by derived expressions of $S$-length $O(4^jP)$, for $C\ge100$. These expressions are formed recursively by commutators at each level and conjugations by $S$-words.

**Proof.**
The volume bound gives $h(U_{2P(a+4Ps)})\le P<2P\log2$. Apply part 2 of [short_closure](../7_local/4_balls.md#7_local/4_balls::lem::short_closure). At each derived step the pairwise commutators of current generators normally generate the next derived group in $H$. Indeed modulo their normal closure the current group is abelian, and the next derived group is normal in $H$.

The maximum $S$-length changes from $r$ to at most $4r+4P$. Starting with $1$ this gives $O(4^jP)=P^{1+o(1)}$ as an upper bound. Thus at every invocation we may use $a=4rs\le P^{43}$ in the first assertion. $\blacksquare$

---

<a id="22_caps/2_local::lem::local_image"></a>`lem::local_image` << [22_caps/1_windows::def::detection_data](1_windows.md#22_caps/1_windows::def::detection_data)

**Lemma (Local images of groups with a derived length bound).**
Suppose $H=\langle S\rangle$ with $1\in S=S^{-1}$ has derived length $o(\log P)$. If a map from $S^{P^{20}}$ to a group of log order at most $P^6$ respects products wherever defined, then the images of $S$ generate a soluble group.

**Proof.**
Let $j$ be the derived length of $H$. Apply [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) to the image group with size bound $P^6$. Its $j$th derived group has generators given by expressions of length $O(4^jP^6)<P^{20}$. They lift as expressions to $H^{(j)}=1$, and their values map correctly by multiplication along prefixes. $\blacksquare$

---

<a id="22_caps/2_local::lem::local_blocks"></a>`lem::local_blocks` << [22_caps/1_windows::def::detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [4_sections/2_blocks::def::block_data](../4_sections/2_blocks.md#4_sections/2_blocks::def::block_data), [4_sections/2_blocks::def::phase](../4_sections/2_blocks.md#4_sections/2_blocks::def::phase)

**Lemma (Block and column rules for the short model).**
Let $Z=\lceil P^\beta\rceil$ for fixed $\beta\ge1$, and let $s\ge1$ with $s Z^{300}\le P^C$ and $Z^{1000}\le P^C$.

For $D_1\triangleleft H\le T$ of class at most two, the conclusions of [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action), [phase_rules](../4_sections/2_blocks.md#4_sections/2_blocks::lem::phase_rules) and [column_bound](../4_sections/2_blocks.md#4_sections/2_blocks::lem::column_bound) apply to $D_1,H$ with center $Z(D_1)$, balls $U_a$, parameter $Z$ and base radius $s$. One may throughout replace $U_a$ by $S^{\lfloor a\rfloor}$ for any $1\in S=S^{-1}\subseteq U_1$.

In particular the diagonal approximants of error $Z^{-340}$ used to construct the blocks separate any two indices in distinct blocks by more than $Z^{-200}/2$ on some central element of $D_1$ from the chosen ball of radius $2sZ^{110}$. Simultaneous conjugation by a short element $g$ that permutes the blocks transports the phase at $F$ to the same phase at $\sigma(g)F$.

When $D_1$ has symmetric generators containing $1$ in the chosen ball of radius $sZ^{40}$, the domain, actions and kernel conclusions of [test_domain](../4_sections/3_columns.md#4_sections/3_columns::def::test_domain), [column_action](../4_sections/3_columns.md#4_sections/3_columns::lem::column_action) and [phase_witness](../4_sections/3_columns.md#4_sections/3_columns::lem::phase_witness) also hold with this change of parameters.

**Proof.**
The group order assumption in [local_data](../4_sections/1_setup.md#4_sections/1_setup::as::local_data) can be omitted for these particular conclusions. Here are the checks. The commuting family in $U_{sZ^{120}}$ has the simultaneous approximation of [local_diagonal](../7_local/3_chains.md#7_local/3_chains::lem::local_diagonal) on the doubled radius, since $d\le Z^3$. The successive partitions in [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action) have fewer than $d$ strict refinements.

Their construction up to $Z^6$ comparisons and all block products use only the indicated domain. Indeed two indices in distinct blocks are nonadjacent at the chosen step $j\le Z^6$, which gives the separation with threshold $Z^{-200}-jZ^{-230}$ on the ball of radius $s(Z^{110}+jZ^{100})$.

All these inclusions use only ball multiplication, so work also in the restricted balls. The assertion that an element centralizing the center fixes all blocks also follows there by comparing the retained matrix entries. For the phase rules the determinant on a block of dimension $n$ produces an $n$th root of unity, with the exact identities following from the separation $2/n$ of distinct roots.

Transport by $\sigma(g)$ follows by comparing the commutators after conjugation with the block unitary for $g$, whenever the conjugating element and the pairs are in the radii of the phase rules. Paired blocks have equal dimension. The test that an element within $O(Z^{-70})$ of the identity is trivial follows from

$$
       \|\pi(x)-I\|_2^2\ge 2\gamma d\qquad(x\ne1)
$$

on our domain. This also gives the needed fixed operator separation, as in [trace_blocks](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::trace_blocks).

The count in [column_bound](../4_sections/2_blocks.md#4_sections/2_blocks::lem::column_bound) uses the dimension $n^2$ of the block matrix space. In [column_action](../4_sections/3_columns.md#4_sections/3_columns::lem::column_action) the column products used for that count have at most $2n^2\le2Z^6$ factors in $U_{sZ^{56}}$. The count of strict growth positions uses $O(d\log Z)<Z^5$ positions.

Thus the common domain and the column automorphisms are obtained by the same restriction isomorphisms. The kernel test uses only multiplicativity of phases and the generating property of the given tests. These arguments use neither the order of $H$ nor generators for the entire center. $\blacksquare$

---

<a id="22_caps/2_local::lem::prepare"></a>`lem::prepare` << [22_caps/1_windows::def::detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [22_caps/1_windows::def::windows](1_windows.md#22_caps/1_windows::def::windows)

**Lemma (Preparing a soluble alphabet).**
There is a symmetric set $S_0\subseteq Y_{\rm in}^4$ containing $1$, with

$$
     h(S_0)\ge(1-o(\eta))\Gamma,\qquad
         \operatorname{dl}(\langle S_0\rangle)\ll_\gamma W_g.
$$

**Proof.**

1. **Restriction in the long model.** First use [derived_sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::derived_sample) on $Y_{\rm in}$ in the long model, with base radius $r_0$ for $V'$, and its size parameter $k$. Indeed $d_+\le\exp(3k)$, $h(Y_{\rm in})\ge k^5$ and

   $$
          \log\!\left(k^4(2+d_+/h(Y_{\rm in}))\right)
                    \ll K^{\delta+2.1t}+\log K=o(k).
   $$

   This gives a symmetric difference set $S\subseteq Y_{\rm in}^2$ containing $1$ with $h(S)\ge(1-o(\eta))\Gamma$, since $k^{-2}=o(\eta)$. Its group $H$ has derived length $o(k)=o(\log P)$.

2. **Class two subgroups in the short model.** Use $U$-radii in the short model. We first construct a normal subgroup $D_1$ in $H$ with class at most two and a symmetric generating set $\mathcal D_1$ containing $1$ in $U_{2P^{40}}$, such that

   $$
            H_*=C_H(D_1),\qquad H_*\cap U_{2P^{30}}\subseteq Z(H_*).
   $$

   For clarity, adapt [central_layers](../4_sections/1_setup.md#4_sections/1_setup::lem::central_layers) as follows. Start at $H_1=H$. Form the $H$-normal closure $M_i$ of $H_i\cap U_{2P^{30}}$. Stop if it lies in $Z(H_i)$. Otherwise take its last derived term $D_i^*$ outside $Z(H_i)$, and set $H_{i+1}=H_i\cap C_H(D_i^*)$. These are normal subgroups of $H$, the decrease is strict, and later terms $D_j^*$ commute with all earlier ones.

   Each $(D_i^*)'$ lies in $D_i^*\cap Z(H_i)$. Their product $D_1$ has the stated centralizer at termination. For lengths, [short_generation](#22_caps/2_local::lem::short_generation) gives generators for $M_i$ in $U_{3P^{30}}$, then for $D_i^*$ in $U_{2P^{40}}$ since $\operatorname{dl}(M_i)=o(\log P)$. The union of these generating sets suffices.

3. **Restricting the block permutations.** Apply [local_blocks](#22_caps/2_local::lem::local_blocks) at base radius $2$ with $Z=P$. The action on blocks is locally multiplicative on $S^{P^{20}}$, and the permutation group generated by $\sigma(S)$ is soluble by [local_image](#22_caps/2_local::lem::local_image), since its log order is at most $d\log(2d)<P^6$. By [permutation_blocks](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::permutation_blocks) choose a subgroup with orbits of size at most

   $$
                                 R_g=\lceil e^{3W_g}\rceil.
   $$

   Keep a largest class $Y\subseteq S$ in a common left coset of this subgroup and take $S_0=\partial Y$. The log loss is at most $O(K^2d/R_g)=o(\eta\Gamma)$ by [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons). The block image of $S_0$ lies in the subgroup. The latter embeds in the product of the actions on its orbits, so its derived length $\ell_0$ is $O(\log(2R_g))$ by the same permutation bound.

4. **Successive kernels.** By [short_generation](#22_caps/2_local::lem::short_generation), $\langle S_0\rangle^{(\ell_0)}$ has symmetric generators $S_1$ containing $1$ in $U_{P^3}$ fixing all blocks. Here $\ell_0=o(\log P)$ and every prefix maps correctly to a permutation. All $P^{20}$-letter words in $S_1$ are in $U_{P^{23}}$ and fix the blocks.

   For each block $F$, the resulting column automorphisms have ambient log order $O(\log^2(2d))$ by [local_blocks](#22_caps/2_local::lem::local_blocks). The images of $S_1$ generate a soluble group by [local_image](#22_caps/2_local::lem::local_image), and their derived lengths are bounded by a common $\ell_1=O(\log(2K))$ by the soluble bound of [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words).

   Using [short_generation](#22_caps/2_local::lem::short_generation) in $S_1$ gives symmetric generators $S_2$ containing $1$ for $\langle S_0\rangle^{(\ell_0+\ell_1)}$ in $U_{P^6}$ with trivial column actions. By the kernel conclusion of [local_blocks](#22_caps/2_local::lem::local_blocks), for $c\in\mathcal D_1$ each $[y,c]$ with $y\in S_2$ belongs to $Z(D_1)$ and centralizes $S_2$.

   The product identity $[yz,c]=[z,c]^y[y,c]$ therefore makes $y\mapsto[y,c]$ a homomorphism on $\langle S_2\rangle$. Its derived group centralizes every $c$, so lies in $H_*$. Another use of [short_generation](#22_caps/2_local::lem::short_generation) gives generators of this derived group in $U_{P^9}$. They belong to $Z(H_*)$, proving the claim with derived length at most $\ell_0+\ell_1+2$. $\blacksquare$

---

<a id="22_caps/2_local::lem::normal_tests"></a>`lem::normal_tests` << [22_caps/1_windows::def::detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [22_caps/1_windows::def::windows](1_windows.md#22_caps/1_windows::def::windows)

**Lemma (Testing short conjugates).**
Take $1\in S=S^{-1}\subseteq U_P$, $H=\langle S\rangle$, and $M\triangleleft H$ generated by $M\cap U_{P^5}$. Let $A\subseteq M\cap S^P$, $z\in M\cap U_{P^5}$, and $B=1$ or $Z(M)$. With $q=\lceil10^7\gamma^{-2}\log(2d)\rceil$,

$$
          [z,A^{S^q}]\subseteq B
          \quad\Longrightarrow\quad [z,A^H]\subseteq B.
$$

**Proof.**
Take the successive test sets $A^{S^j}$ for $0\le j\le q$ against $M\cap U_{P^7}$. Their centralizers modulo $B$ have fewer than $q$ strict drops by [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) or [central_chain](../7_local/3_chains.md#7_local/3_chains::lem::central_chain), taking radius $P^7$ for both tests and witnesses. A strict decrease would give one new test and a witness passing every previous test.

The hypotheses hold since $100qP^7<P^C$ and $M$ is generated within $U_{P^7}$. Choose equal successive centralizers at $j,j+1$. An element passing at $j$ also passes at $j+1$, so its conjugates by $S$ still pass at $j$ if in the witness domain. Starting at $z$ this applies through $2P$ steps, as $P^5+4P^2<P^7$. Moving conjugations across and using [short_generation](#22_caps/2_local::lem::short_generation) gives the assertion. $\blacksquare$

---

<a id="22_caps/2_local::def::alphabet"></a>`def::alphabet` << [22_caps/1_windows::def::detection_data](1_windows.md#22_caps/1_windows::def::detection_data), [22_caps/1_windows::def::windows](1_windows.md#22_caps/1_windows::def::windows)

**Definition (Local alphabet).**
A local alphabet $S$ is a symmetric set containing $1$ in $V_{\exp(C_s W)}$ for a fixed $C_s$, with $h(S)\ge\Gamma/2$ and $\operatorname{dl}(\langle S\rangle)\le C_d W_g$ for a fixed $C_d$. In particular $S\subseteq U_1$. We allow fixed increases in $C_s$ when taking words of length $\exp(O(W))$. These words are all in $V_{r_*}$ for sufficiently large $K$.

---

<a id="22_caps/2_local::lem::central_tests"></a>`lem::central_tests` << [def::alphabet](#22_caps/2_local::def::alphabet)

**Lemma (Tests inside a given centralizer).**
For a local alphabet $S$ let $H=\langle S\rangle$ and let $A\triangleleft H$ be inclusion maximal among the abelian normal subgroups satisfying

$$
                 A=\langle (A\cap S^{N_A})^H\rangle,
                \qquad N_A=\lceil e^{C_AW_g}\rceil
$$

for a fixed $C_A\ge1$. Put $J=C_H(A)$. There are $D_1\triangleleft H$ of class at most two in $J$ and a symmetric set $1\in\mathcal T\subseteq D_1\cap S^p$ with $\log p=O_{\gamma,C_d}(W_g)$ independently of $C_A$, such that

$$
 \begin{gathered}
   C_H(\mathcal T)\cap U_{P^5}= C_H(D_1)\cap U_{P^5},\\
   J\cap C_H(D_1)\cap S^8\subseteq A,\qquad
                     Z(D_1)\cap S^{N_A}\subseteq A .
 \end{gathered}
$$

**Proof.**
If $z\in J\cap S^{N_A}$ and $z^H$ generates an abelian group, its product with $A$ is abelian, normal and generated normally by words of length at most $N_A$. Hence $z\in A$.

Adapt the construction of [short_tests](../8_soluble/2_short.md#8_soluble/2_short::lem::short_tests) starting at $J_1=J$. At each stage take $A_0=J_i\cap S^8$ and $M=\langle A_0^H\rangle\triangleleft H$. Here $J_i\triangleleft H$ and $M\le J_i$. By [short_generation](#22_caps/2_local::lem::short_generation), $M$ is generated in $U_{P^5}$. If $M$ is abelian, stop. Otherwise $A_0$ is not contained in $Z(M)$ since this center is normal in $H$. Use $q$ from [normal_tests](#22_caps/2_local::lem::normal_tests) to form

$$
         A_{j+1}=\{[x,y]:x\in A_j,\ y\in A_j^{S^q}\}.
$$

Each $A_j$ is in $M^{(j)}$. The last $j$ with $A_j\not\subseteq Z(M)$ is less than $C_dW_g$, and the $S$-length up to and including the next level is at most $8\cdot4^{j+1}+4q(4^{j+1}-1)/3$. This is $\exp(O_{\gamma,C_d}(W_g))<P$.

Each $x\in A_j$ centralizes $A_j^{S^q}$ modulo $Z(M)$. Applying [normal_tests](#22_caps/2_local::lem::normal_tests) gives $D_i^*=\langle A_j^H\rangle$ with $(D_i^*)'\le Z(M)\cap D_i^*$. Using the same lemma with normal subgroup $H$ and trivial modulus shows that $A_j^{S^q}$ tests centralization of $D_i^*$ on $H\cap U_{P^5}$.

The next group $J_{i+1}=J_i\cap C_H(D_i^*)$ is proper in $J_i$, since $D_i^*$ contains an element outside $Z(M)$. All subsequent terms commute with $D_i^*$.

Take the product $D_1$ of the selected terms and the union $\mathcal T$ of the tests with their inverses and $1$. The uniform length bound holds because each stage starts over at length eight. At termination the first paragraph puts $J\cap C_H(D_1)\cap S^8$ in $A$. It also puts the indicated short central elements of $D_1$ in $A$, since $Z(D_1)$ is abelian normal in $H$. $\blacksquare$
