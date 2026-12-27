---
namespace: 29_selection/8_visible
imports:
  - 1_data.md
  - 2_spectral.md
  - 6_local.md
  - ../4_sections/2_blocks.md
  - ../20_rectangles/2_stability.md
  - ../22_caps/6_refinement.md
  - ../8_soluble/1_extraction.md
  - ../22_caps/5_stability.md
---

# Visible subspaces and tests by centralizers

The argument here either adds new visible subspaces or gives exact centralization tests. The estimates on complementary subspaces also control commuting sets that are found after selecting the tests.

---

<a id="29_selection/8_visible::def::visible"></a>`def::visible` << [29_selection/1_data::def::selection_data](1_data.md#29_selection/1_data::def::selection_data), [29_selection/2_spectral::def::moment](2_spectral.md#29_selection/2_spectral::def::moment), [29_selection/6_local::def::local_scale](6_local.md#29_selection/6_local::def::local_scale)

**Definition (A visible family at stage $j$).**
For an integer $0\le j<j_*$ put $Z=P^{\beta_j}$. Use a local alphabet $S$, a normal abelian subgroup $A$ of $H=\langle S\rangle$, and projections $\Pi_l$ with sum $\Pi$, as in [moment](2_spectral.md#29_selection/2_spectral::def::moment). Assume each has rank at most $R_g^2$ and each $\pi(s)$, $s\in S$, admits a unitary approximation preserving them all, to operator error at most $Z^{-990}$. The empty family is allowed.

An enlargement is a symmetric set $S^+$ containing one, together with additional mutually orthogonal projections inside $I-\Pi$, each of rank at most $R_g^2$ and of total rank at least $\xi^2d/8$. Each element of $S^+$ must have a model approximation by a unitary preserving the old and new projections with error at most

$$
                         Z^{-50}=(P^{\beta_{j+1}})^{-1000}.
$$

---

<a id="29_selection/8_visible::def::aligned"></a>`def::aligned` << [def::visible](#29_selection/8_visible::def::visible), [4_sections/2_blocks::def::block_data](../4_sections/2_blocks.md#4_sections/2_blocks::def::block_data)

**Definition (Blocks in the complement).**
Use the partition into blocks $F_0$ of size $n_{F_0}$ for $A$ at parameter $Z$ from part 2 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools). Use the restricted balls $S^{\lfloor u\rfloor}$ at base radius one. Denote the block action by $\sigma_{\rm b}$, and the scalars approximating $\pi(x)$ by $\lambda_{F_0}(x)$ for $x\in A\cap S^{Z^{110}}$. We say that the complement is aligned when it has an orthogonal decomposition with projections $Q_{F_0}$ of ranks at most $n_{F_0}$, allowing rank zero, such that

$$
    \left\|\pi(x)(I-\Pi)-\sum_{F_0}\lambda_{F_0}(x)Q_{F_0}\right\|
                             \le 2Z^{-75}
$$

for all these $x$, and $\pi(s)$ for $s\in S$ has a unitary approximation with error at most $Z^{-70}$ preserving each $\Pi_l$ and sending $Q_{F_0}$ to $Q_{\sigma_{\rm b}(s)F_0}$.

---

<a id="29_selection/8_visible::lem::align_or_enlarge"></a>`lem::align_or_enlarge` << [def::visible](#29_selection/8_visible::def::visible), [def::aligned](#29_selection/8_visible::def::aligned), [29_selection/6_local::def::local_scale](6_local.md#29_selection/6_local::def::local_scale)

**Lemma (Small complementary blocks).**
There is either an enlargement with $S^+\subseteq S^2$ and $h(S^+)\ge h(S)-o(a_0)$, or an alignment and $Y_0\subseteq S$ with

$$
             \sum_{n_{F_0}\le R_g}\operatorname{rank}Q_{F_0}
                         \le \xi^2 d,\qquad
                         h(Y_0)\ge h(S)-o(a_0)
$$

such that $\sigma_{\rm b}(\partial Y_0)$ fixes each block with $n_{F_0}>R_g$ and generates a permutation group with all orbits of size at most $R_g$.

**Proof.**
The construction of [align](../22_caps/6_refinement.md#22_caps/6_refinement::lem::align) works in these parameters. Indeed each central element of the partition's separating set has a representative of $S$-length at most $2Z^{110}$. Its model has additive commutator with $\Pi$ of operator norm at most $4Z^{110}(Z^{-990}+P^{-D})$. The diagonal approximants have error at most $Z^{-340}$, and any two indices in different blocks have separation greater than $Z^{-200}/2$ in one such approximant by [local_tools](6_local.md#29_selection/6_local::lem::local_tools). Thus the entries of $\Pi$ between different blocks have modulus at most $6Z^{-140}$.

Remove these entries and round at $1/2$, obtaining a block diagonal projection within $12Z^{-137}$ of $\Pi$ since $d\le Z^3$. As in [align](../22_caps/6_refinement.md#22_caps/6_refinement::lem::align), conjugate this projection to $\Pi$ by a unitary within $24Z^{-137}$ of the identity and transport its blockwise orthogonal complement.

Each original block permutation approximant with error $Z^{-80}$ moves the rounded projection by $O(Z^{-80})$ in norm. A block diagonal unitary of the same order of distance from the identity corrects this movement, by the polar factor calculation in that lemma. Taking the corrected action on the transported complement and the preserving approximation on $\Pi$ gives an alignment, including the indicated scalar error.

By part 1 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools), $\sigma_{\rm b}(S)$ generates a soluble group. Indeed the block map is locally multiplicative through length $P^{20}$ and the target has log order at most $d\log(2d)<P^6$. By [permutation_blocks](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::permutation_blocks), retain a class $Y_0$ of letters whose permutations belong to one left coset of a subgroup with orbits of size at most $R_g$. Simultaneously record the images of the at most $d/R_g$ large blocks. A largest joint class costs $O(k^2d/R_g)=o(a_0)$ by [prepare](1_data.md#29_selection/1_data::lem::prepare). Its differences have the required properties.

If the small blocks exceed the indicated total rank, take for each orbit of small blocks the sum of the corresponding $Q_{F_0}$. Their ranks are at most $R_g^2$. These projections are preserved by products of the aligned approximants for $\partial Y_0$. With $S^+=\partial Y_0$ the error is at most $3Z^{-70}\le Z^{-50}$ and the log size is at least $h(Y_0)$. $\blacksquare$

---

<a id="29_selection/8_visible::lem::phases"></a>`lem::phases` << [def::visible](#29_selection/8_visible::def::visible), [def::aligned](#29_selection/8_visible::def::aligned), [29_selection/6_local::def::local_scale](6_local.md#29_selection/6_local::def::local_scale), [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable)

**Lemma (Recording the large phases).**
In the alignment outcome of [align_or_enlarge](#29_selection/8_visible::lem::align_or_enlarge), let $B_1\subseteq A\cap S^P$ be stable at cost $a_0$ with $h(B_1)\ge a_0$. There is $B\subseteq B_1$ stable at cost $a_0/2$ with $h(B)\ge a_0/2$ and

$$
              \|(\pi(p)-I)(I-\Pi)\|_2
                  \le(2\xi+o(1))\sqrt d\qquad(p\in\partial B).
$$

**Proof.**
On every block of size $>R_g$, record an arc of diameter at most $P^{-1}$ containing the scalar of the given element, using a cover of size $O(P)$. Retain a largest joint class. This costs $O(kd/R_g)=o(a_0)$. Thus every further restriction of cost at most $a_0/2$ still costs at most $a_0$ relative to $B_1$. A test centralizing its differences must centralize all of $\partial B_1$, giving the stated stability.

For two retained elements the model matrices agree up to $P^{-1}+4Z^{-75}$ on the sum of the corresponding large complementary blocks. On the remaining complement the difference has Hilbert–Schmidt norm at most $2\xi\sqrt d$ since the rank is at most $\xi^2 d$. Local multiplication by the inverse of the first element gives the estimate. $\blacksquare$

---

<a id="29_selection/8_visible::def::passing"></a>`def::passing` << [def::visible](#29_selection/8_visible::def::visible), [def::aligned](#29_selection/8_visible::def::aligned), [29_selection/6_local::def::local_scale](6_local.md#29_selection/6_local::def::local_scale)

**Definition (Passing a test).**
In the alignment outcome let $Y\subseteq Y_0$ be nonempty. Say that $z\in U_{P^5}$ passes for $Y$ if it centralizes $\partial Y'$ for some $Y'\subseteq Y$ with $h(Y')\ge h(Y)-a_0$. Different tests may use different subsets.

---

<a id="29_selection/8_visible::lem::tests"></a>`lem::tests` << [def::visible](#29_selection/8_visible::def::visible), [def::aligned](#29_selection/8_visible::def::aligned), [def::passing](#29_selection/8_visible::def::passing), [29_selection/6_local::def::local_scale](6_local.md#29_selection/6_local::def::local_scale)

**Lemma (Testing after compression).**
In the alignment outcome one can either enlarge with $S^+\subseteq S^2$ and $h(S^+)\ge h(S)-O_\gamma(a_0W)$, or choose $Y\subseteq Y_0$ with $h(Y)\ge h(S)-O_\gamma(a_0W)$ having the following properties. Write $\Omega=\partial Y$. For every $x\in A\cap S^P$ and $u\in\Omega^2$,

$$
              \|(\pi([x,u])-I)(I-\Pi)\|_2\le(2\xi+o(1))\sqrt d .
$$

If $x$ passes for $Y$, it centralizes $\Omega$. If $z$ and $x^{-1}zx$ both pass, then $z$ centralizes every $[x,u]$ as above. The constants in the loss bounds can be fixed independently of the fixed $c$ in $a_0=c b/W$.

**Proof.**

1. **Restriction on the subspace.** For $y\in Y_0$ restrict its preserving approximant to $\Pi$ as a unitary label. Its block ranks are at most $R_g^2\le e^{7W}$. Use the proof of [relative](../22_caps/5_stability.md#22_caps/5_stability::lem::relative) with $W_g=W$, $a=a_0$, tolerance $\xi$. We detail its scale requirements. For the matrix space dimension $r'\le d e^{7W}$ and $\zeta=e^{-W}$ one has

   $$
        \log(4+\zeta^{-8} r'/a_0)=O(W),\qquad
        \log(2+r')=O(k),
   $$

   using $\log(2+d/a_0)=o(W)$. Thus the number of entropy drops there is $O_\xi(W)$. The initial word length $2^{O_\xi(W)}\lceil\zeta^{-10}\rceil$ is $P^{o(1)}$, and $O(k\zeta^{-8})<\lceil\zeta^{-10}\rceil$ steps of right averaging fit within the reserved length. The projection record costs at most $2a_0\zeta^2\log(1+2/\zeta)=o(a_0)$. The estimates with the two truncation levels use their ratio $\zeta^4\to0$, and the propagated commutator error is $P^{-1+o(1)}$. These are all the scale comparisons in the proof. Thus the loss is $O_\gamma(a_0W)$ as claimed.

   We obtain $Y$ such that for every passing $z$ and every product $U$ of at most two left differences of the retained labels,

   $$
                 \|Z_1 U-U Z_1\|_2\le\xi\sqrt d,
                  \qquad Z_1=\Pi\pi(z)\Pi|_{\Pi}.
   $$

   Indeed $Z_1$ is a contraction, and by true centralization on $Y'$ it commutes with the corresponding label differences up to operator error $O(Z^{-990}+P^{-D})\le P^{-1}$. This gives precisely the normalized Hilbert–Schmidt input on the subspace. For $\Pi=0$ keep $Y_0$ and the conclusion is vacuous there.

2. **Enlargement from a passing test.** If some passing $z$ has $\|(I-\Pi)\pi(z)\Pi\|_2\ge\xi\sqrt d$, apply [split](../22_caps/5_stability.md#22_caps/5_stability::lem::split) with $V=\pi(z)$, $\lambda=\xi^2$ and family $\pi(\partial Y')$ using a witnessing $Y'$. The preserving errors are at most $3Z^{-990}$ and the additive commutator errors at most $2P^{-D}$ in operator norm. Both are at most $Z^{-980}$. We get the required enlargement with $S^+=\partial Y'$ and error at most $Z^{-900}$. The further loss is at most $a_0$.

   Otherwise for every passing $z$ both off-diagonal compressions of $\pi(z)$ have Hilbert–Schmidt norm at most $\xi\sqrt d$. These two norms coincide by unitarity.

3. **Exact commutation.** For $x,u$ as in the statement let $X_1,U$ be their preserving approximants on $\Pi$, using the original approximants for the letters of $S$ and their inverses. Thus $U$ is a product as in step 1. On $I-\Pi$ use the aligned scalars for $x$ and the product of aligned approximants for $u$. Each of these direct sums approximates the corresponding model matrix in operator norm to $o(1)$, since at most $P+4$ letters occur.

   On the sum of the large complementary blocks the two approximants commute, since $u$ fixes these blocks. On the remaining complement their commutator differs from the identity by at most two in operator norm. Thus

   $$
      \|\pi([x,u])-J_1\|_2\le(2\xi+o(1))\sqrt d,\qquad
         J_1=(X_1 U X_1^* U^*)\oplus I_{I-\Pi}.
   $$

   This proves the estimate in the statement. If $x$ passes, step 1 gives $\|J_1-I\|_2\le(\xi+o(1))\sqrt d$. The trace gap forces $[x,u]=1$.

   If $z$ and $x^{-1}zx$ both pass, the compression for the latter element differs from $X_1^* Z_1 X_1$ by $o(1)$ in operator norm. Hence $Z_1$ commutes with $U^*$ and with $X_1 U X_1^*$ up to Hilbert–Schmidt error $(\xi+o(1))\sqrt d$ each. The two off-diagonal parts in the additive commutator of $\pi(z)$ and $J_1$ each cost at most $2\xi\sqrt d$ by step 2. Therefore

   $$
      \|[\pi(z),J_1]_{\rm add}\|_2\le(6\xi+o(1))\sqrt d,
      \qquad
      \|\pi([z,[x,u]])-I\|_2\le(10\xi+o(1))\sqrt d .
   $$

   The last bound uses the approximation by $J_1$ twice and local multiplication. All these operations are in $U_{10P^5}$, and $10\xi<\sqrt{2\gamma}$. Hence the trace gap gives the second centralization assertion. $\blacksquare$
