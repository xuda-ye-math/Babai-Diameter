---
namespace: 4_sections/2_blocks
imports:
  - 1_setup.md
---

# Spectral blocks and commutator phases

Work under the local model assumptions<sup>[local_data](1_setup.md#4_sections/1_setup::as::local_data)</sup>. The aim is to obtain exact finite data from a family of matrices that multiply approximately. The partition below uses a single abelian subgroup and one choice of orthonormal basis.

---

<a id="4_sections/2_blocks::lem::diagonal_approximation"></a>`lem::diagonal_approximation` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data)

**Lemma (Simultaneous approximation by diagonal unitaries).**
If the elements of $A\subseteq V_{sX^{150}}$ commute pairwise, then in one orthonormal basis there are diagonal unitaries $E(a)$ with

$$
                    \|\pi(a)-E(a)\|\le X^{-340}\qquad(a\in A).
$$

**Proof.**

All pairwise additive commutators of the matrices have norm at most $2X^{-1000}$, since both orders of multiplication approximate the same group element. Start with the full space and split blocks orthogonally while maintaining a family of unitaries on each block.

Suppose the current bound on the norms of pairwise additive commutators is $\alpha$. If on a block some unitary $W$ has distance greater than $\tau=X^{-350}$ from every scalar unitary, join eigenvalues at chordal distance at most $\tau/d$. This graph is disconnected. Otherwise every eigenvalue lies within $\tau$ of the first, by a path of at most $d-1$ edges. Split off one component. In a basis diagonalizing $W$, every matrix entry of another unitary across the split has modulus at most $d\alpha/\tau$, by inspecting its commutator with $W$. Each off-diagonal block has norm at most

$$
                             \beta=d^2\alpha/\tau .
$$

The singular values of either diagonal compression lie in $[\sqrt{1-\beta^2},1]$. Replace each compression by its unitary polar factor, at cost at most $\beta^2$. Compression changes the commutator bound by at most $2\beta^2$ from the two omitted products, and the polar replacements cost at most $4\beta^2$ more.

As long as $\alpha\le4X^{-1000}$ we have $\beta\le4X^{-644}$. There are at most $d-1$ splits, so $2X^{-1000}+6d(4X^{-644})^2\le4X^{-1000}$, verifying this condition throughout. At termination all block unitaries are within $\tau$ of scalar unitaries. The total change to each original matrix is bounded by $d(\beta_{\max}+\beta_{\max}^2)+\tau\le X^{-340}$. Choose orthonormal bases within the final blocks. $\blacksquare$

---

<a id="4_sections/2_blocks::def::block_data"></a>`def::block_data` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data)

**Definition (Subgroups and block data).**
Take $D\triangleleft J\le G$ with $D'\le C=Z(D)$. Thus $C$ is normal in $J$. A partition $\mathcal P$ of an orthonormal basis specifies orthogonal coordinate spaces called blocks. Write $n_E=\dim E$ for $E\in\mathcal P$. An operator permutes the blocks when it maps each of them unitarily onto another block. For a block permutation $\sigma$ preserving the dimensions define

$$
                    m(\sigma)=\sum_{E:\sigma E\ne E} n_E .
$$

---

<a id="4_sections/2_blocks::lem::block_action"></a>`lem::block_action` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [def::block_data](#4_sections/2_blocks::def::block_data)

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

<a id="4_sections/2_blocks::def::phase"></a>`def::phase` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [def::block_data](#4_sections/2_blocks::def::block_data)

**Definition (Phase of a commutator).**
Use the partition and unitaries of [block_action](#4_sections/2_blocks::lem::block_action). For an element $u$ fixing every block write $U_E(u)=U(u)|_E$. Consider $u,v\in J\cap V_{sX^{80}}$ fixing every block and satisfying $[u,v]\in C$. Write $\chi_E(u,v)$ for the $n_E$-th root of unity within operator distance $X^{-70}$ of $[U_E(u),U_E(v)]$, identifying a scalar with the corresponding scalar operator. The next argument establishes existence and uniqueness.

---

<a id="4_sections/2_blocks::lem::phase_rules"></a>`lem::phase_rules` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [def::block_data](#4_sections/2_blocks::def::block_data), [def::phase](#4_sections/2_blocks::def::phase)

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

If all phases are trivial, $\pi([u,v])$ is within $O(X^{-70})$ of $I$, forcing $[u,v]=1$ by separation. Conversely, if $[u,v]=1$, the matrix commutator is within $O(X^{-80})$ of $I$, so the unique phase on each block is one. When one input belongs to $C$, its block scalar approximation commutes with every block-preserving unitary. The same separation argument gives the last assertion. $\blacksquare$

---

<a id="4_sections/2_blocks::lem::column_bound"></a>`lem::column_bound` << [4_sections/1_setup::as::local_data](1_setup.md#4_sections/1_setup::as::local_data), [def::block_data](#4_sections/2_blocks::def::block_data), [def::phase](#4_sections/2_blocks::def::phase)

**Lemma (Number of phase columns).**
For a fixed block $E$ and any finite test set $\mathcal T$, suppose every pair $(u,a)$ with $u$ in a family of representatives and $a\in\mathcal T$ satisfies the phase conditions. Then the columns

$$
                    (\chi_E(u,a))_{a\in\mathcal T}
$$

have at most $2n_E^2$ different values.

**Proof.**

If the test set is empty, there is just one column. Otherwise take one representative per column. For distinct columns choose a distinguishing test $a$. Conjugation by $U_E(a)$ sends the two representative unitaries within $X^{-70}$ of their respective scalar multiples, with distinct inverse phases. Each operator norm error $X^{-70}$ gives Hilbert–Schmidt error at most $\sqrt{n_E}X^{-70}$. Hence the inner product divided by $n_E$ has modulus at most $n_E X^{-70}\le X^{-30}$ by invariance under conjugation and root separation.

For $z$ representatives their normalized Gram matrix has diagonal one, rank at most $n_E^2$ and squared Hilbert–Schmidt norm at most $z+z^2 X^{-60}$. Cauchy–Schwarz on its eigenvalues gives $z^2\le n_E^2(z+z^2X^{-60})$, proving the claim. $\blacksquare$
