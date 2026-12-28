---
namespace: 4_sections/2_blocks
imports:
  - 1_setup.md
  - ../1_foundations/1_notation.md
---

# Spectral blocks and commutator phases

After the first lemma we work under the local model assumptions<sup>[matrix_data](1_setup.md#4_sections/1_setup::as::matrix_data)</sup>. The aim is to obtain exact finite data from a family of matrices that multiply approximately. The partition below uses a single abelian subgroup and one choice of orthonormal basis.

---

<a id="4_sections/2_blocks::lem::diagonal_approximation"></a>`lem::diagonal_approximation` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Simultaneous approximation by diagonal unitaries).**
Let $A$ be a pairwise commuting set in a group and let a $d$-dimensional local unitary model on a domain containing $A\cup A^2$ have error at most $\delta$. For sufficiently small $0<\delta<1$ with $d\le\delta^{-.04}$ there is one orthonormal basis and diagonal unitaries $E(x)$ with

$$
                 \|\pi(x)-E(x)\|\le\delta^{.35}\qquad(x\in A).
$$

In particular one gets error at most $X^{-340}$ for $d\le X^3$ and model error $X^{-1000}$, or $D^{-25}$ for $d\le D^4$ and model error $D^{-100}$, for sufficiently large parameters. No bound on the group order is needed.

**Proof.**
The original additive commutators have norm at most $2\delta$, since both orders approximate the same product. Starting with the full space, split blocks orthogonally, keeping a family of unitaries on each block. Write $t=\delta^{.35}/2$. If some current unitary $W$ on a block has distance greater than $t$ from every unit scalar, join eigenvalues at distance at most $t/d$. This graph is disconnected. Otherwise every eigenvalue would be within $t$ of the first by a path of at most $d-1$ edges.

Split off one component. If the current additive commutators have norm at most $4\delta$, each entry of any unitary across this split in an eigenbasis of $W$ has modulus at most $4d\delta/t$. Thus the two off-diagonal blocks have norms at most $b=4d^2\delta/t\le8\delta^{.57}$. Each diagonal compression has singular values in $[\sqrt{1-b^2},1]$, so replacing it by its unitary polar factor costs at most $b^2$. The omitted products cost at most $2b^2$ in the commutator, and the two polar replacements cost at most $4b^2$ more.

There are fewer than $d$ splits. Since $6db^2=O(\delta^{1.10})$, the bound $4\delta$ holds throughout by induction. Each split changes a given matrix by at most $b+b^2$, as the off-diagonal blocks have orthogonal domains and ranges. At termination approximate the unitaries on each remaining block by scalars within $t$. In any adapted orthonormal basis the total cost is at most $d(b+b^2)+t\le\delta^{.35}$. $\blacksquare$

---

<a id="4_sections/2_blocks::def::block_data"></a>`def::block_data` << [4_sections/1_setup::as::matrix_data](1_setup.md#4_sections/1_setup::as::matrix_data)

**Definition (Subgroups and block data).**
Take $D\triangleleft J\le G$ with $D'\le C=Z(D)$. Thus $C$ is normal in $J$. A partition $\mathcal P$ of an orthonormal basis specifies orthogonal coordinate spaces called blocks. Write $n_E=\dim E$ for $E\in\mathcal P$. An operator permutes the blocks when it maps each of them unitarily onto another block. For a block permutation $\sigma$ preserving the dimensions define

$$
                    m(\sigma)=\sum_{E:\sigma E\ne E} n_E .
$$

---

<a id="4_sections/2_blocks::lem::block_action"></a>`lem::block_action` << [4_sections/1_setup::as::matrix_data](1_setup.md#4_sections/1_setup::as::matrix_data), [def::block_data](#4_sections/2_blocks::def::block_data)

**Lemma (Local action on blocks).**
There is a partition $\mathcal P$ and for each $y\in J\cap V_{sX^{90}}$ a unitary $U(y)$ permuting these blocks, with $\|\pi(y)-U(y)\|\le X^{-80}$. Write $\sigma(y)$ for its permutation. The permutations multiply exactly when both inputs and their product are in this domain. Elements centralizing $C$ fix every block.

Each $a\in C\cap V_{sX^{110}}$ acts under $\pi$ within $X^{-75}$ of a unitary scalar on each block, with scalars allowed to differ. If $\sigma(y)\ne1$, there is $a\in C\cap V_{2sX^{110}}$ such that

$$
  1\ne[y,a]\in V_{sX^{120}},\qquad
  \|\pi([y,a])-I\|_2^2\le4m(\sigma(y))+o(1).
$$

In the last assertion the selected $a$ also satisfies the block scalar approximation.

**Proof.**

Apply [diagonal_approximation](#4_sections/2_blocks::lem::diagonal_approximation) to $C\cap V_{sX^{120}}$. For integers $0\le k\le\lceil X^6\rceil$ put

$$
          r_k=s(X^{110}+kX^{100}),\qquad
          \tau_k=X^{-200}-kX^{-230}.
$$

Join two basis indices if the corresponding diagonal entries of $E(a)$ differ by at most $\tau_k$ for every $a\in C\cap V_{r_k}$. Connected components refine as $k$ increases. There are at most $d-1$ strict refinements, so choose $k$ at which the partitions for $k,k+1$ coincide. This is $\mathcal P$. For $a\in C\cap V_{r_k}$ the diagonal entries in any one component differ by at most $d\tau_k$, which proves the scalar approximation on this larger set.

Call an entry of $\pi(y)$ retained if its modulus is at least $X^{-90}$. Every row and column has one. For $a\in C\cap V_{r_k}$ we have $a'=y^{-1}ay\in C\cap V_{r_{k+1}}$. Hence

$$
   \|E(a)\pi(y)-\pi(y)E(a')\|\le3X^{-340}.
$$

For a retained entry in row $p$ and column $u$ this gives $|E(a)_{pp}-E(a')_{uu}|\le3X^{-250}$. If two column indices are equal or adjacent at $k+1$, any two rows of retained entries above them are equal or adjacent at $k$. Indeed, $6X^{-250}<\tau_k-\tau_{k+1}$. Paths now show that the retained entries from one block land in a single block. Every target block is reached, giving a permutation. When $y$ centralizes $C$, the same comparison with $a'=a$ shows that the retained entries stay in their own blocks.

Deleting entries outside the prescribed block pattern changes the operator by at most $d X^{-90}$. The resulting operator is invertible, so paired blocks have equal dimension. Replacing each nonzero block by its unitary polar factor gives $U(y)$ with the specified error. Two different block permutations give operators at distance at least one, by testing on a unit vector in a block with different destinations. The local multiplication bound therefore implies exact multiplication of the permutations.

When a block moves, take a retained entry linking different blocks. Its indices are not adjacent at $k$, so some $a\in C\cap V_{r_k}$ separates their diagonal entries by more than $\tau_k$. If $a$ commuted with $y$, the retained-entry estimate with $a'=a$ would contradict this separation.

Write $Z_a$ for the approximating block scalar unitary. The operator $[U(y),Z_a]$ equals the identity off the moved blocks and is at distance at most two from it everywhere. Its distance from $\pi([y,a])$ is $O(X^{-75})$ in operator norm by local multiplication. Since $d\le X^3$, the squared Hilbert–Schmidt error in comparing the two displacements contributes $O(d X^{-75})=o(1)$. The radius bound follows from $2r_k+2sX^{90}<sX^{120}$. $\blacksquare$

---

<a id="4_sections/2_blocks::def::phase"></a>`def::phase` << [4_sections/1_setup::as::matrix_data](1_setup.md#4_sections/1_setup::as::matrix_data), [def::block_data](#4_sections/2_blocks::def::block_data)

**Definition (Phase of a commutator).**
Use the partition and unitaries of [block_action](#4_sections/2_blocks::lem::block_action). For an element $u$ fixing every block write $U_E(u)=U(u)|_E$. Consider $u,v\in J\cap V_{sX^{80}}$ fixing every block and satisfying $[u,v]\in C$. Write $\chi_E(u,v)$ for the $n_E$-th root of unity within operator distance $X^{-70}$ of $[U_E(u),U_E(v)]$, identifying a scalar with the corresponding scalar operator. The next argument establishes existence and uniqueness.

---

<a id="4_sections/2_blocks::lem::phase_rules"></a>`lem::phase_rules` << [4_sections/1_setup::as::matrix_data](1_setup.md#4_sections/1_setup::as::matrix_data), [def::block_data](#4_sections/2_blocks::def::block_data), [def::phase](#4_sections/2_blocks::def::phase)

**Lemma (Exact phase rules).**
The phases exist uniquely. They multiply separately in each variable, are inverted by interchanging the two inputs, and are unchanged by simultaneous conjugation by an element fixing each block. These assertions apply whenever the pairs involved satisfy the conditions of the definition and the conjugating element has length at most $sX^{80}$ in the sense of membership in $V_{sX^{80}}$.

The inputs commute if and only if every phase of the pair is one. A short element of $C$ commutes with any short element fixing the blocks, where both elements are in $V_{sX^{80}}$ and the latter is in $J$.

**Proof.**

The commutator in the model is within $O(X^{-80})$ of the blockwise matrix commutator and is within $X^{-75}$ of a block scalar by [block_action](#4_sections/2_blocks::lem::block_action). Thus the arguments of the eigenvalues of each matrix commutator can be chosen within $O(X^{-75})$ of a common argument. Their sum is a multiple of $2\pi$ since the determinant is one. Their mean gives the desired root, and distinct $n_E$-th roots are separated by at least $2/n_E$ whenever $n_E>1$.

For the first input use

$$
            [AB,F]=A[B,F]A^{-1}[A,F].
$$

In each block replace the two commutators on the right by their phases and use the $O(X^{-80})$ error of the block unitaries in a short multiplication. The two resulting roots differ by $O(X^{-70})$, so agree. The inverse rule and multiplication in the second input follow by interchanging the inputs. Conjugation preserving the blocks keeps scalar matrices fixed, so the same comparison gives conjugation invariance. The intermediate products have radius at most a fixed multiple of $sX^{80}$, inside the block action domain.

If all phases are trivial, $\pi([u,v])$ is within $O(X^{-70})$ of $I$, forcing $[u,v]=1$ since the error is smaller than $\delta_0$. Conversely, if $[u,v]=1$, the matrix commutator is within $O(X^{-80})$ of $I$, so the unique phase on each block is one. When one input belongs to $C$, its block scalar approximation commutes with every block-preserving unitary. The same separation argument gives the last assertion. $\blacksquare$

---

<a id="4_sections/2_blocks::lem::column_bound"></a>`lem::column_bound` << [4_sections/1_setup::as::matrix_data](1_setup.md#4_sections/1_setup::as::matrix_data), [def::block_data](#4_sections/2_blocks::def::block_data), [def::phase](#4_sections/2_blocks::def::phase)

**Lemma (Number of phase columns).**
For a fixed block $E$ and any finite test set $\mathcal T$, suppose every pair $(u,a)$ with $u$ in a family of representatives and $a\in\mathcal T$ satisfies the phase conditions. Then the columns

$$
                    (\chi_E(u,a))_{a\in\mathcal T}
$$

have at most $2n_E^2$ different values.

**Proof.**

If the test set is empty, there is just one column. Otherwise take one representative per column. For distinct columns choose a distinguishing test $a$. Conjugation by $U_E(a)$ sends the two representative unitaries within $X^{-70}$ of their respective scalar multiples, with distinct inverse phases. Each operator norm error $X^{-70}$ gives Hilbert–Schmidt error at most $\sqrt{n_E}X^{-70}$. Hence the inner product divided by $n_E$ has modulus at most $n_E X^{-70}\le X^{-30}$ by invariance under conjugation and root separation.

For $z$ representatives their normalized Gram matrix has diagonal one, rank at most $n_E^2$ and squared Hilbert–Schmidt norm at most $z+z^2 X^{-60}$. Cauchy–Schwarz on its eigenvalues gives $z^2\le n_E^2(z+z^2X^{-60})$, proving the claim. $\blacksquare$
