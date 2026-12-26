---
namespace: 4_sections/4_soluble
imports:
  - ../1_foundations/1_notation.md
  - 1_setup.md
  - 2_blocks.md
  - 3_columns.md
---

# Counting short elements of soluble subgroups

Assume the local data<sup>[local_data](1_setup.md#4_sections/1_setup::as::local_data)</sup>. We first bound commuting sets. We then pass from a soluble subgroup to such sets by counting actions on blocks and phase columns. A second version of the count records actual elements of abelian groups, so that small weighted coefficients yield a stronger estimate.

---

<a id="4_sections/4_soluble::as::small_coefficient"></a>`as::small_coefficient` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Assumption (Small coefficients on short elements).**
For some $0<\tau<1/20$ there is a positive semidefinite matrix $\rho$ of trace one such that

$$
      |\operatorname{tr}(\rho\pi(x))|\le\tau
            \qquad(1\ne x\in V_{sX^{200}}).
$$

---

<a id="4_sections/4_soluble::lem::abelian_count"></a>`lem::abelian_count` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [as::small_coefficient](#4_sections/4_soluble::as::small_coefficient)

**Lemma (Counting a commuting set).**
Let $A\subseteq V_{sX^{120}}$ be nonempty and pairwise commuting. Then $\log|A|\ll d$. Under the additional small coefficient assumption,

$$
                    \log|A|\ll(1+d\tau^2)\log(2d).
$$

**Proof.**

Choose a simultaneous diagonal approximation $E(a)$ by [diagonal_approximation](2_blocks.md#4_sections/2_blocks::lem::diagonal_approximation). For different $a,b$ the separation of $a^{-1}b$ gives $\|E(a)-E(b)\|\ge10^{-5}/2$. Divide the unit circle into a fixed number of arcs of smaller diameter. The list of arcs containing the diagonal entries identifies $a$, proving the first bound.

For the second bound, the matrices $w_a=E(a)\rho^{1/2}$ are unit vectors for the Hilbert–Schmidt norm. Their span has dimension at most $d$ because the space of diagonal matrices has that dimension. For $a\ne b$, local multiplication and the weighted bound give

$$
 |\langle w_a,w_b\rangle|
       \le \tau+2X^{-340}+X^{-1000}
       \le z,\qquad z=\max(2\tau,X^{-300}).
$$

Put $l=\lceil20dz^2\rceil$ and $D_l=\binom{d+l-1}{l}$. The Gram matrix of the $l$-th tensor powers has rank at most $D_l$, the dimension of the symmetric tensors. Comparing the square of its trace with rank times squared Hilbert–Schmidt norm gives

$$
       1/|A|+z^{2l}\ge1/D_l,\qquad
       D_l z^{2l}\le\left(\frac{e(d+l)z^2}{l}\right)^l
                    \le(e/20+e z^2)^l<1/2.
$$

Thus $|A|\le2D_l$. Since $l\ll1+d\tau^2$ and $D_l\le (e(d+l)/l)^l$, this proves the assertion. $\blacksquare$

---

<a id="4_sections/4_soluble::lem::soluble_permutations"></a>`lem::soluble_permutations`

**Lemma (Order of a soluble permutation group).**
A soluble permutation group on $n\ge1$ points has order at most $\exp(4(n-1))$.

**Proof.**

Induct on $n$, starting with the trivial case $n=1$. For an intransitive action, the group embeds in the product of its orbit actions, so the induction bounds multiply to at most the required bound. In the transitive imprimitive case use a system of $b>1$ blocks of size $a>1$. The block action and its kernel have orders at most $\exp(4(b-1))$ and $\exp(4b(a-1))$, respectively.

In the remaining primitive case choose a minimal nontrivial normal subgroup $N$. It is abelian by solubility and minimality, and is elementary abelian by considering the subgroup killed by a prime dividing its order. Its orbits form a system of blocks. Since the permutation group is faithful and primitive, $N$ is transitive. A point stabilizer in a transitive abelian group fixes all points, so $N$ acts regularly.

The original point stabilizer acts faithfully by conjugation on $N$, because an element centralizing $N$ and fixing one point fixes every point. Writing $n=p^k=|N|$, the order is at most $n p^{k^2}$. Its logarithm is at most $\log n+(\log n)^2/\log 2\le4(n-1)$, using $(\log n)^2\le n-1$ for $n\ge1$. $\blacksquare$

---

<a id="4_sections/4_soluble::lem::two_records"></a>`lem::two_records` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [4_sections/2_blocks::def::block_data](2_blocks.md#4_sections/2_blocks::def::block_data), [4_sections/2_blocks::def::phase](2_blocks.md#4_sections/2_blocks::def::phase), [4_sections/3_columns::def::test_domain](3_columns.md#4_sections/3_columns::def::test_domain)

**Lemma (Recording a permutation and residual phases).**
Use the subgroups, generators and blocks of [test_domain](3_columns.md#4_sections/3_columns::def::test_domain), with $|\mathcal D|\le5X$.

1. For elements $y\in J\cap V_s$, the permutation $\sigma(y)$ is determined by $O(\log X)$ records of the form $y a y^{-1}\in C\cap V_{sX^{120}}$, with a fixed choice of $a$ for each record.
2. For elements $u\in J\cap V_{2s}$ fixing every block and satisfying $[u,c]\in C$ for every $c\in \mathcal D$, the columns $(\chi_E(u,c))_{c\in \mathcal D}$ on all blocks are determined by $O(\log X)$ records of the form $[u,c']\in C\cap V_{sX^{120}}$, with a fixed choice of $c'$ for each record.

**Proof.**

1. **Permutation records.** By the construction of [block_action](2_blocks.md#4_sections/2_blocks::lem::block_action), for each pair of indices in different blocks there is a test $a\in C\cap V_{2sX^{110}}$ whose diagonal values at the indices differ by more than $X^{-200}/2$. Choose one test per pair. Take the product of independently selected tests, each included with probability $1/2$. Its length is bounded by $2d^2sX^{110}$. The diagonal approximation in the proof of [block_action](2_blocks.md#4_sections/2_blocks::lem::block_action) is defined throughout $C\cap V_{sX^{120}}$. The diagonal of the product differs from the product of the diagonals by $O(d^2 X^{-340})$ in operator norm, by local multiplication.

   For any chosen pair, changing its own test while conditioning on the remaining choices changes the ratio of entries by more than $X^{-200}/3$. With probability at least $1/2$ the product therefore separates the entries by at least $X^{-201}$. A union bound over at most $d^2$ pairs gives $O(\log X)$ products separating every pair. Record their conjugates by $y$.

   When two elements have the same records, their quotient centralizes all selected products. As in the retained-entry calculation for the block action, a retained entry of its matrix then connects indices differing by at most $3X^{-250}$ on each product. It cannot join distinct blocks. Hence the quotient fixes every block.

2. **Residual records.** For each $E$, [column_bound](2_blocks.md#4_sections/2_blocks::lem::column_bound) bounds the number of columns by $2n_E^2$. Take a random product $c'$ of independently selected elements of $\mathcal D$, each included with probability $1/2$. For a fixed $u$ the commutators with the individual factors lie in $C$, which is central in $D$. Thus $[u,c']\in C$ and the phase against the product is the product of the phases by [phase_rules](2_blocks.md#4_sections/2_blocks::lem::phase_rules).

   Two distinct candidate columns give different values with probability at least $1/2$, by toggling a test on which they differ. There are at most $4d^4$ pairs of columns across all blocks. Consequently $O(\log X)$ products suffice to separate every pair simultaneously. Their length is at most $5XsX^{40}$, and recording the actual commutators determines all the tested phases by separation of the roots. $\blacksquare$

---

<a id="4_sections/4_soluble::thm::soluble_count"></a>`thm::soluble_count` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [as::small_coefficient](#4_sections/4_soluble::as::small_coefficient)

**Theorem (Short elements in a soluble subgroup).**
If $Y\subseteq V_s$ is nonempty and generates a soluble group, then

$$
                     \log|Y|\ll d .
$$

With the additional small coefficient assumption we also have

$$
                     \log|Y|\ll (\log X)^3(1+d\tau^2).
$$

**Proof.**

Enlarge $Y$ by inverses and the identity. Set $J=\langle Y\rangle$ and use [central_layers](1_setup.md#4_sections/1_setup::lem::central_layers) with $U=J$. Take the partition of [block_action](2_blocks.md#4_sections/2_blocks::lem::block_action) and the finite actions of [column_action](3_columns.md#4_sections/3_columns::lem::column_action). We will partition $Y$ three times. Before each new step, multiply every member of a class on the left by the inverse of one fixed member. The members after translation are always quotients of two original elements of $Y$, since the earlier common translations cancel. In particular they lie in $V_{2s}$.

**First partition.** Record the permutation $\sigma(y)$. The group $L=\langle\sigma(Y)\rangle$ has $\log|L|\le d\log(2d)\le X^4$. It is soluble. Indeed by [derived_words](1_setup.md#4_sections/1_setup::lem::derived_words), the $\ell$-th derived group of $L$, for $\ell=\lceil4\log_2 X\rceil$, has generators given by nested commutators and conjugations of length $O(X^{12})$ in $\sigma(Y)$. The same expressions evaluated in $Y$ lie in the trivial group $J^{(\ell)}$. All their prefixes are in the domain of exact local multiplication of $\sigma$, proving $L^{(\ell)}=1$. By [soluble_permutations](#4_sections/4_soluble::lem::soluble_permutations) the logarithm of the number of records is $O(d)$.

**Second partition.** The translated elements $g$ fix every block and lie in $\mathcal W$. Record $\theta(g)$, with logarithmic cost $O(d)$ by the order bound in [column_action](3_columns.md#4_sections/3_columns::lem::column_action). After translating a class once more, each $u$ has trivial action on all column groups by exact local multiplication. By part 1 of [phase_witness](3_columns.md#4_sections/3_columns::lem::phase_witness) it satisfies $[u,c]\in C$ for all $c\in \mathcal D$.

**Third partition.** Record all the columns $(\chi_E(u,c))_{c\in \mathcal D}$. By [column_bound](2_blocks.md#4_sections/2_blocks::lem::column_bound) the logarithm of their number is at most $\sum_E\log(2n_E^2)\ll d$. When two elements have identical columns, their quotient commutes with each $c\in \mathcal D$ by [phase_rules](2_blocks.md#4_sections/2_blocks::lem::phase_rules). Indeed the commutator belongs to $C$ by normality and has trivial phases. Hence the last translated class lies in

$$
                C_J(D)\cap V_{2s}\subseteq Z(C_J(D)).
$$

The inclusion follows from [central_layers](1_setup.md#4_sections/1_setup::lem::central_layers). Its size is at most $\exp(O(d))$ by [abelian_count](#4_sections/4_soluble::lem::abelian_count). Multiplying the bounds gives the first assertion.

**Small coefficients.** Write $N$ for the greater of the sizes of $C\cap V_{sX^{120}}$ and $Z(C_J(D))\cap V_{sX^{120}}$. By [two_records](#4_sections/4_soluble::lem::two_records), the first and third partitions each use at most $N^{O(\log X)}$ classes inside any previous class. For the second partition, [few_column_tests](3_columns.md#4_sections/3_columns::lem::few_column_tests) uses $O((\log X)^2)$ actual commutators in $C\cap V_{sX^{70}}$, giving at most $N^{O((\log X)^2)}$ classes. The last translated class has size at most $N$. Applying the second bound in [abelian_count](#4_sections/4_soluble::lem::abelian_count) to both commuting sets gives

$$
 \log|Y|\ll (\log X)^2\log N\ll (\log X)^2(1+d\tau^2)\log(2d)
                         \ll (\log X)^3(1+d\tau^2).\qquad\blacksquare
$$
