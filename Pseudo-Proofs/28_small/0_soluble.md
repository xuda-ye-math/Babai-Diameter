---
namespace: 28_small/0_soluble
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/1_setup.md
  - ../4_sections/2_blocks.md
  - ../4_sections/3_columns.md
  - ../4_sections/4_soluble.md
  - ../6_diameter/3_socle.md
  - ../6_diameter/5_diameter.md
  - ../7_local/4_balls.md
  - ../8_soluble/1_extraction.md
  - ../12_coordinates/1_modules.md
  - ../12_coordinates/2_sections.md
  - ../14_extremum/1_dimension.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
---

# Soluble subgroups at two radii

A model on a long interval gives a bound on derived length. This permits counting short elements with the dimension of a second model on a shorter interval. We also need to count the images of short sets modulo the soluble radical when that quotient has very small order.

---

<a id="28_small/0_soluble::def::models"></a>`def::models` << [25_comparison/2_windows::def::small](../25_comparison/2_windows.md#25_comparison/2_windows::def::small), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Definition (Two local models).**
Use the small range. Let $G$ be a group of log order at most $X$ with increasing balls $\mathcal V_u$. Fix $s\ge1$. At each of $P_s=X,X_0$ take a local unitary model on $\mathcal V_{sP_s^{300}}$ of dimension at most $P_s^3$, error at most $P_s^{-1000}$, with distance at least $10^{-5}$ in operator norm from the identity at nonidentity elements. Write $d,d_0$ for their dimensions, respectively. Require

$$
   \log(2d)=O(K^{\alpha_0}),\qquad
   \log|\mathcal V_{sX_0^{300}}|\le X_0^{o(1)}.
$$

The constants in estimates below may depend on the implied constant here.

---

<a id="28_small/0_soluble::lem::derived"></a>`lem::derived` << [def::models](#28_small/0_soluble::def::models)

**Lemma (Derived length from the longer interval).**
Suppose $1\in Y=Y^{-1}\subseteq\mathcal V_s$ and $A=\langle Y\rangle$ is soluble. Its derived length is $O(K^{\alpha_0})$.

**Proof.**

1. **Permuting the blocks.** Apply [central_layers](../4_sections/1_setup.md#4_sections/1_setup::lem::central_layers) with $J=U=A$ and the model at $X$, which satisfies [local_data](../4_sections/1_setup.md#4_sections/1_setup::as::local_data). Use $D,\mathcal D$ from that lemma and put $C=Z(D)$. Consider the local permutation $\sigma$ of [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action). Its target has log order at most $d\log(2d)\le X^4$. The local multiplication rule holds on $Y^{X^{20}}$, so [local_solubility](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::local_solubility) gives solubility of the generated image.

   Let $j$ be the derived length of this image. By [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) at a size bound $\max(X_{\min},d\log(2d))$, with $X_{\min}$ an absolute sufficiently large constant, we have $j=O(\log(2d))$. The same lemma in $A$ gives generators $Y_1$ of $A^{(j)}$ of $Y$-length $O(X4^j)\le X^3$, since $K^{\alpha_0}=o(K)$. We include inverses and $1$. Their expressions are constructed by commutators and conjugations. Exact multiplication on all prefixes shows that $\sigma(Y_1)=\{1\}$.

2. **Actions on columns.** Every word of $Y_1$-length at most $X^{20}$ lies in $\mathcal V_{sX^{23}}$ and fixes the blocks, so lies in the domain of the finite actions<sup>[test_domain](../4_sections/3_columns.md#4_sections/3_columns::def::test_domain)</sup>. By [column_action](../4_sections/3_columns.md#4_sections/3_columns::lem::column_action) their joint map $\theta$ multiplies there and its target has log order $O(d)$. Apply [local_solubility](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::local_solubility) to $A^{(j)}$ and $Y_1$. Again the image has derived length $j'=O(\log(2d))$. Taking the next $j'$ derived groups yields generators $Y_2$ of $A^{(j+j')}$ of $Y_1$-length at most $X^3$, fixing the blocks with trivial $\theta$.

3. **The last two derived groups.** For $c\in\mathcal D$ all $[y,c]$ with $y\in Y_2$ lie in $C$ and commute with $Y_2$ by [phase_witness](../4_sections/3_columns.md#4_sections/3_columns::lem::phase_witness). The identity $[uv,c]=u[v,c]u^{-1}[u,c]$ makes $u\mapsto [u,c]$ a homomorphism into $C$ on $\langle Y_2\rangle$.

   Consequently $A^{(j+j'+1)}\le C_A(D)$. It has generators in $\mathcal V_{sX^9}$ by one more application of [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) in $\langle Y_2\rangle$. They are central in $C_A(D)$ by the central layers property. Thus the derived length of $A$ is at most $j+j'+2$. $\blacksquare$

---

<a id="28_small/0_soluble::lem::dual"></a>`lem::dual` << [def::models](#28_small/0_soluble::def::models)

**Lemma (Counting with the shorter interval).**
If a nonempty $Y\subseteq\mathcal V_s$ generates a soluble group, then $\log |Y|\ll d_0$.

**Proof.**
Enlarge $Y$ by inverses and $1$ and put $A=\langle Y\rangle$. Its derived length $l$ satisfies $4^l=X_0^{o(1)}$ by [derived](#28_small/0_soluble::lem::derived) and $\alpha_0<\mu$. We construct central layers at $X_0$ using local volume, since the bound on the order of $A$ is at scale $X$.

1. **Construction of the layers.** Start with $A_1=A$. For $A_i$ normal in $A$, take the normal closure $W_i$ in $A$ of $A_i\cap\mathcal V_{sX_0^{30}}$. If $W_i\le Z(A_i)$ stop. Otherwise let $D_i$ be its last derived group outside $Z(A_i)$ and put $A_{i+1}=A_i\cap C_A(D_i)$. This is a proper normal subgroup of $A_i$ and normal in $A$. Thus the process terminates.

   Each $D_i$ is normal in $A$, satisfies $D_i'\le Z(A_i)$ and commutes with all subsequent $D_j$. Hence $D=\prod_iD_i$ satisfies

   $$
      D'\le Z(D),\qquad C_A(D)\cap\mathcal V_{sX_0^{30}}\subseteq Z(C_A(D)),
   $$

   because the last $A_i$ is precisely $C_A(D)$.

   By [short_closure](../7_local/4_balls.md#7_local/4_balls::lem::short_closure) with $L=X_0$ and conjugating letters $Y$, each $W_i$ is generated within radius $sX_0^{30}+2sX_0$. To generate a successive derived group, take all commutators of the preceding generators and their conjugates in $A$. These commutators normally generate since the preceding group is normal in $A$ and becomes abelian on killing the commutators. Thus a radius $a$ becomes at most $4a+2sX_0$ by the same lemma.

   All radii are at most $sX_0^{40}$ since there are at most $l$ iterations per $i$. The volume tests are at radii at most $X_0(4sX_0^{40}+2sX_0)$, with log volume less than $X_0\log2$. The union of these generators gives a generating set $\mathcal D$ of $D$ in $\mathcal V_{sX_0^{40}}$, symmetrized with $1$.

2. **Block and phase counts.** With these layers we can use [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action), [phase_rules](../4_sections/2_blocks.md#4_sections/2_blocks::lem::phase_rules), [column_bound](../4_sections/2_blocks.md#4_sections/2_blocks::lem::column_bound), [column_action](../4_sections/3_columns.md#4_sections/3_columns::lem::column_action) and [phase_witness](../4_sections/3_columns.md#4_sections/3_columns::lem::phase_witness) at $X_0$. We specify why the order hypothesis in their common setup can be omitted here. In [diagonal_approximation](../4_sections/2_blocks.md#4_sections/2_blocks::lem::diagonal_approximation) and the block construction the numbers of splittings and merges are bounded by the dimension. The phase arguments use separation, rounding in dimensions at most $d_0$ and the class two inclusion for $D$.

   The finite action construction stabilizes by comparing groups of columns of orders at most $2n_E^2$ on blocks of dimension $n_E$, and uses the domain of [test_domain](../4_sections/3_columns.md#4_sections/3_columns::def::test_domain) with the generators just constructed. These proofs use no order bound on $G$. The model, length and dimension estimates required there hold by [models](#28_small/0_soluble::def::models).

   Record the block permutation on $Y$. The permutation group generated has log order at most $d_0\log(2d_0)\le X_0^4$. Its $l$-th derived group is generated by expressions of length $O(X_0^4 4^l)\le X_0^6$ by [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words). Each expression lifts to $A^{(l)}=1$ with all prefixes in the local domain. Thus the permutation group is soluble. Its log order is $O(d_0)$ by [soluble_permutations](../4_sections/4_soluble.md#4_sections/4_soluble::lem::soluble_permutations).

   After each recording, translate each class on the left by the inverse of a representative. All translated elements lie in $\mathcal V_{2s}$ because the translations cancel in a difference. The first such elements fix all blocks. Record their joint finite action $\theta$, at log cost $O(d_0)$ by the order bound for the target. The next translated elements $u$ have $\theta(u)=1$ and hence $[u,c]\in Z(D)$ for $c\in\mathcal D$. Record all phase columns $(\chi_E(u,c))_{c\in\mathcal D}$. The log cost is at most $\sum_E\log(2n_E^2)\ll d_0$ by the column bound.

3. **Counting the last fiber.** By the phase rules, after this translation each element commutes with $\mathcal D$, since all its commutators with these generators are central in $D$ with trivial phases. The class now commutes pairwise by the inclusion for $C_A(D)$ above.

   Use diagonal approximation at $X_0$ on this class. Distinct elements have images at operator distance at least $10^{-5}-X_0^{-1000}$ by separation on their differences. Their approximating diagonal unitaries are therefore at distance at least $10^{-5}/2$. Recording one of a fixed finite number of arcs of diameter below this distance for each diagonal entry costs $O(d_0)$ in log size and identifies every element. Summing the costs proves the bound. $\blacksquare$

---

<a id="28_small/0_soluble::lem::tiny"></a>`lem::tiny` << [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [6_diameter/3_socle::def::socle](../6_diameter/3_socle.md#6_diameter/3_socle::def::socle)

**Lemma (Short soluble lifts for a small quotient).**
There is an absolute $C$ such that the following holds with $s_K=\lceil\exp(C(\log K)^2)\rceil$. Suppose $G=\langle Y\rangle$, $1\in Y=Y^{-1}$ and $\log|q_G(G)|\le K$, where $q_G$ denotes the quotient by the soluble radical. Then there is a nonempty $A\subseteq Y^{s_K}$ generating a soluble subgroup with

$$
                    \log|q_G(G)|\ll(\log K)^2\log|A|.
$$

The order hypothesis holds in particular for any homomorphic image of any subgroup of a group $G_1$ generated by $1\in Y_1=Y_1^{-1}$ with $\log|q_{G_1}(Y_1^X)|=o(K)$.

**Proof.**

1. **Reduction to the socle.** For the last assertion each word ball in the quotient grows by at least one element until it fills the group. A proper ball of radius $X$ therefore has log size at least $\log(X+1)>K$. Intersecting the soluble radical with a subgroup and taking its image gives a normal soluble subgroup there, proving the order bound also on the indicated images.

   Put $\bar G=q_G(G)$ and let $N=\prod_{i=1}^j U_i$ be its socle. The trivial case allows $A=\{1\}$. Otherwise $\bar G$ acts faithfully by conjugation on $N$, and $j\le K$. Record the permutation and the isomorphisms on the individual factors. The outer automorphism bound of [Kohl](../references.md#references::ref::Kohl) gives

   $$
         \log|\bar G|\le j\log j+\sum_i(\log|U_i|+O(\log K))
                      \ll(\log K)\log|N|.
   $$

   Apply [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections) and [base](../6_diameter/3_socle.md#6_diameter/3_socle::lem::base) to $\bar G$ with letters $q_G(Y)$ and ambient bound $\lceil K\rceil$. Its radical is trivial. Thus $N$ has generators of length $K^{O(1)}$. Each $U_i$ has maximum diameter $\exp(O((\log K)^2))$ by [diameter](../6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter), under the assumed alternating bound. The direct product bound of [EMST](../references.md#references::ref::EMST) adds at most a factor $O(j^3 r)$ for maximum rank $r=O(K)$. Hence every element of $N$ lifts to $Y^{s_K}$ for sufficiently large $C$.

2. **Abelian subgroups.** Each nonabelian simple $U$ of log order at most $K$ has an abelian subgroup $E$ with $\log|E|\gg (\log |U|)/\log K$. We verify the families in [Wilson](../references.md#references::ref::Wilson).

   - **Alternating groups.** For degree $a$, use $\lfloor a/3\rfloor$ disjoint three-cycles and $\log|U|\le a\log a$, with $a=O(K)$.
   - **Large dimension.** In a classical group of sufficiently large dimension $m$ the embedding of $\mathrm{SL}_{\lfloor m/4\rfloor}(q)$ from the proof of [projective_degree](../12_coordinates/1_modules.md#12_coordinates/1_modules::lem::projective_degree) uses only the dimension and the form. Take the matrices with diagonal identity and an arbitrary upper right rectangle splitting this smaller dimension into two nearly equal parts. They commute and have log order $\gg m^2\log q\gg\log |U|$.
   - **Bounded rank.** Use the bounded degree representation and trace argument in [natural](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::natural). In detail a fixed fundamental weight gives a bounded degree module on the cover for growing field, and conjugation on the endomorphisms descends to a nontrivial representation. The image cannot be unitriangular, since $U$ is nonabelian simple. Thus some simple constituent over the algebraic closure is nontrivial and hence faithful, of bounded dimension $a$.

     If $M_U$ is maximum element order there are at most $M_U^2$ eigenvalues available and hence at most $M_U^{2a}$ traces. The matrices of the group span the full matrix algebra. Traces after multiplication by a basis of $a^2$ such matrices distinguish all elements by nondegeneracy of the trace pairing. Thus $|U|\le M_U^{2a^3}$, and one cyclic subgroup suffices. A fixed finite list of remaining groups is covered by adjusting the constant.

Lift one representative of each element of the product of these abelian groups. They generate a subgroup of its soluble preimage, with log size of the set of representatives at least a constant times $\log|N|/\log K$. This proves the estimate. $\blacksquare$
