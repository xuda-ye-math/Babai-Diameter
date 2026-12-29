---
namespace: 3_sections/2_blocks
imports:
  - ../1_foundations/1_notation.md
  - 1_setup.md
---

# Spectral blocks and commutator phases

After the simultaneous approximation lemma we assume the local matrix data<sup>[matrix_data](1_setup.md#3_sections/1_setup::as::matrix_data)</sup>. We construct exact permutations and roots of unity using a single abelian subgroup and one orthonormal basis. Neither a bound on ball volume nor a bound on derived length enters the construction.

---

<a id="3_sections/2_blocks::lem::diagonal_approximation"></a>`lem::diagonal_approximation` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Simultaneous approximation by diagonal unitaries).**
Let $A$ be a pairwise commuting set in a group and let a $d$-dimensional local unitary model on a domain containing $A\cup A^2$ have error at most $\delta$. For sufficiently small $0<\delta<1$ with $d\le\delta^{-.04}$ there is one orthonormal basis and diagonal unitaries $E(x)$ with

$$
                 \|\pi(x)-E(x)\|\le\delta^{.35}\qquad(x\in A).
$$

In particular one gets error at most $X^{-340}$ for $d\le X^3$ and model error $X^{-1000}$, or $D^{-25}$ for $d\le D^4$ and model error $D^{-100}$, for sufficiently large parameters. No bound on the group order is needed.

**Proof.**

For $x,y\in A$ both orders of multiplication approximate $\pi(xy)=\pi(yx)$, so the original additive commutators have norm at most $2\delta$. Starting with the full space, split blocks orthogonally, keeping a family of unitaries on each block. Put $t=\delta^{.35}/2$. If some current unitary $W$ on a block has distance greater than $t$ from every unit scalar, join its eigenvalues at distance at most $t/d$. This graph is disconnected. Otherwise every eigenvalue would be within $t$ of the first by a path of at most $d-1$ edges, contradicting the choice of $W$ by the spectral theorem.

Split off the eigenspaces in one component. Suppose the current additive commutators have norm at most $4\delta$. In an eigenbasis of $W$ with eigenvalues $\lambda_i$, the $(i,j)$ entry of $WV-VW$ is $(\lambda_i-\lambda_j)V_{ij}$. Across the split this gives $|V_{ij}|\le4d\delta/t$ for any current unitary $V$. Thus each off-diagonal block has norm at most

$$
                     b=4d^2\delta/t\le8\delta^{.57}.
$$

Each diagonal compression $A_V$ has singular values in $[\sqrt{1-b^2},1]$ since $I-A_V^*A_V$ is the squared modulus of an off-diagonal block. Replacing it by its unitary polar factor costs at most $1-\sqrt{1-b^2}\le b^2$. For either new block, compressing a product differs from multiplying the compressions by a product of two off-diagonal blocks. This costs at most $2b^2$ over the two orders in the additive commutator. Passing from the compressions to polar factors adds at most $4b^2$ since each factor has norm at most one.

There are fewer than $d$ splits. Since $6db^2=O(\delta^{1.10})$, the bound $4\delta$ holds throughout by induction. Each split changes a given matrix by at most $b+b^2$, as the off-diagonal blocks have orthogonal domains and ranges. At termination approximate the unitaries on each remaining block by scalars within $t$. In any adapted orthonormal basis the total cost is at most $d(b+b^2)+t\le\delta^{.35}$. $\blacksquare$

---

<a id="3_sections/2_blocks::def::block_data"></a>`def::block_data` << [3_sections/1_setup::as::matrix_data](1_setup.md#3_sections/1_setup::as::matrix_data)

**Definition (Subgroups and block data).**
Take $D\triangleleft J\le G$ with $D'\le C=Z(D)$. Thus $C$ is normal in $J$. A partition $\mathcal P$ of an orthonormal basis specifies orthogonal coordinate spaces called blocks. Write $n_E=\dim E$ for $E\in\mathcal P$. An operator permutes the blocks when it maps each of them unitarily onto another block. For a block permutation $\sigma$ preserving the dimensions define

$$
                    m(\sigma)=\sum_{E:\sigma E\ne E} n_E .
$$

---

<a id="3_sections/2_blocks::lem::block_action"></a>`lem::block_action` << [3_sections/1_setup::as::matrix_data](1_setup.md#3_sections/1_setup::as::matrix_data), [def::block_data](#3_sections/2_blocks::def::block_data)

**Lemma (Local action on blocks).**
There is a partition $\mathcal P$ and for each $y\in J\cap V_{sX^{90}}$ a unitary $U(y)$ permuting these blocks, with $\|\pi(y)-U(y)\|\le X^{-80}$. Write $\sigma(y)$ for its permutation. The permutations multiply exactly when both inputs and their product are in this domain. Elements centralizing $C$ fix every block.

For each $a\in C\cap V_{sX^{110}}$ there is a unitary $Z_a$ scalar on each block, with the scalars allowed to differ, such that $\|\pi(a)-Z_a\|\le X^{-75}$. If $\sigma(y)\ne1$, there is $a\in C\cap V_{2sX^{110}}$ such that

$$
  1\ne[y,a]\in V_{sX^{120}},\qquad
  \|\pi([y,a])-I\|_2^2\le4m(\sigma(y))+o(1).
$$

In the last assertion the selected $a$ also satisfies the block scalar approximation.

**Proof.**

The commuting set $C\cap V_{sX^{120}}$ and its square lie in $V_R$ since $2sX^{120}\le R$. Apply [diagonal_approximation](#3_sections/2_blocks::lem::diagonal_approximation) to this set, writing $E(a)$ for its diagonal approximants. For integers $0\le k\le\lceil X^6\rceil$ put

$$
          r_k=s(X^{110}+kX^{100}),\qquad
          \tau_k=X^{-200}-kX^{-230}.
$$

Throughout this range $r_k\le2sX^{110}$ and $\tau_k\ge X^{-200}/2$. Join two basis indices if the corresponding diagonal entries of $E(a)$ differ by at most $\tau_k$ for every $a\in C\cap V_{r_k}$. Edges can only disappear as $k$ increases. The component partition has at most $d-1$ strict refinements, so some $k<\lceil X^6\rceil$ has identical partitions at $k$ and $k+1$. Use this partition as $\mathcal P$.

For each $a\in C\cap V_{r_k}$ any two diagonal entries within one component differ by at most $d\tau_k$, by summation along a simple path. Take one entry per component to define $Z_a$. Then

$$
                 \|\pi(a)-Z_a\|\le X^{-340}+d\tau_k\le X^{-75}.
$$

For $y\in J\cap V_{sX^{90}}$ retain those entries of $\pi(y)$ of modulus at least $X^{-90}$. Each row and column contains at least one retained entry, by unitarity and $d\le X^3$. For $a\in C\cap V_{r_k}$, normality of $C$ and $r_k+2sX^{90}\le r_{k+1}$ give $a'=y^{-1}ay\in C\cap V_{r_{k+1}}$. Both products $ay=ya'$ lie in $V_R$. By local multiplication,

$$
   \|E(a)\pi(y)-\pi(y)E(a')\|\le3X^{-340}.
$$

For a retained entry in row $p$ and column $u$ this gives $|E(a)_{pp}-E(a')_{uu}|\le3X^{-250}$. If two column indices are equal or adjacent at $k+1$, any two rows of retained entries above them are equal or adjacent at $k$. Indeed, $6X^{-250}<\tau_k-\tau_{k+1}$. Paths now show that the retained entries from one block land in a single block. Every target block is reached, giving a permutation. When $y$ centralizes $C$, the same comparison with $a'=a$ shows that the retained entries stay in their own blocks.

Delete all entries outside the prescribed block pattern. The change in operator norm is at most $dX^{-90}$ by the Hilbert–Schmidt bound. The resulting operator is invertible, so paired blocks have equal dimension. Its singular values differ from one by at most $dX^{-90}$. Taking the unitary polar factor on each matched block therefore gives $U(y)$ with $\|\pi(y)-U(y)\|\le2dX^{-90}\le X^{-80}$.

Unitary operators with different block permutations are at distance at least one, by testing on a unit vector with images in different blocks. For $y,z,yz$ in the domain we have $\|U(y)U(z)-U(yz)\|\le3X^{-80}+X^{-1000}<1$. Thus the permutations multiply exactly.

When a block moves, take a retained entry linking different blocks. Its indices are not adjacent at $k$, so some $a\in C\cap V_{r_k}$ separates their diagonal entries by more than $\tau_k$. If $a$ commuted with $y$, the retained-entry estimate with $a'=a$ would contradict this separation.

The commutator $[y,a]$ and every prefix of its four-letter expression have radius at most $2r_k+2sX^{90}<sX^{120}$. The operator $T=[U(y),Z_a]$ equals the identity on the fixed blocks, so $\|T-I\|_2^2\le4m(\sigma(y))$. Local multiplication and the two unitary approximations give $\|\pi([y,a])-T\|=O(X^{-75})$. For any two unitaries $T,T'$ of degree $d$,

$$
 \big|\|T-I\|_2^2-\|T'-I\|_2^2\big|
 \le 4\sqrt d\,\|T-T'\|_2\le4d\|T-T'\|.
$$

Since $dX^{-75}=o(1)$, this proves the claimed displacement estimate. $\blacksquare$

---

<a id="3_sections/2_blocks::def::phase"></a>`def::phase` << [3_sections/1_setup::as::matrix_data](1_setup.md#3_sections/1_setup::as::matrix_data), [def::block_data](#3_sections/2_blocks::def::block_data)

**Definition (Phase of a commutator).**
Use the partition and unitaries of [block_action](#3_sections/2_blocks::lem::block_action). For an element $u$ fixing every block write $U_E(u)=U(u)|_E$. Consider $u,v\in J\cap V_{sX^{80}}$ fixing every block and satisfying $[u,v]\in C$. Write $\chi_E(u,v)$ for the $n_E$-th root of unity within operator distance $X^{-70}$ of $[U_E(u),U_E(v)]$, identifying a scalar with the corresponding scalar operator. This notation is used only for such pairs, which we call admissible.

---

<a id="3_sections/2_blocks::lem::phase_rules"></a>`lem::phase_rules` << [3_sections/1_setup::as::matrix_data](1_setup.md#3_sections/1_setup::as::matrix_data), [def::block_data](#3_sections/2_blocks::def::block_data), [def::phase](#3_sections/2_blocks::def::phase)

**Lemma (Exact phase rules).**
The phases exist uniquely. They multiply separately in each variable, are inverted by interchanging the two inputs, and are unchanged by simultaneous conjugation by any $z\in J\cap V_{sX^{80}}$ fixing each block. Each assertion applies when all the pairs in it satisfy the phase conditions. For example, the first rule reads

$$
          \chi_E(uv,w)=\chi_E(u,w)\chi_E(v,w)
$$

when $(u,w),(v,w),(uv,w)$ are admissible pairs.

The inputs commute if and only if every phase of the pair is one. A short element of $C$ commutes with any short element fixing the blocks, where both elements are in $V_{sX^{80}}$ and the latter is in $J$.

**Proof.**

For an admissible pair $(u,v)$ the element $[u,v]$ lies in $C\cap V_{4sX^{80}}$. Every intermediate product lies in $V_R$. By [block_action](#3_sections/2_blocks::lem::block_action) and local multiplication,

$$
 \begin{aligned}
  \|\pi([u,v])-[U(u),U(v)]\|&\le 4X^{-80}+3X^{-1000},\\
  \|\pi([u,v])-Z_{[u,v]}\|&\le X^{-75}.
 \end{aligned}
$$

On a block $E$ choose the eigenvalue arguments of $[U_E(u),U_E(v)]$ within $O(X^{-75})$ of a common argument of the corresponding scalar. Their sum is a multiple of $2\pi$ since the determinant is one. Exponentiating their mean times the imaginary unit gives an $n_E$-th root of unity within $O(X^{-75})$ of the matrix. Distinct $n_E$-th roots are separated by at least $2/n_E$ when $n_E>1$. As $n_E\le X^3$, the root within $X^{-70}$ is unique. For $n_E=1$ the matrix commutator is one.

For multiplicativity in the first input we use the commutator identity

$$
            [AB,F]=A[B,F]A^{-1}[A,F].
$$

Set $A=U_E(u)$, $B=U_E(v)$ and $F=U_E(w)$. We can replace $AB$ by $U_E(uv)$ at cost $O(X^{-80})$ by local multiplication. Replacing the two commutators on the right by their phases changes the product by at most $2X^{-70}$. Hence the two roots in the first rule differ by $O(X^{-70})$, so agree.

Interchanging the inputs inverts the matrix commutator and hence the phase, giving the rule in the second variable as well. The phase with identity input is one since $\pi(1)=I$ and $\|U(1)-I\|\le X^{-80}$. In particular an inverse input inverts the phase when both pairs are admissible.

For simultaneous conjugation by $z$ use $U(zuz^{-1})=U(z)U(u)U(z)^*+O(X^{-80})$ in operator norm for the relevant elements and their conjugates. This follows by comparison with $\pi$ on the three-letter expression. The conjugating block unitary fixes the scalar on its block, so comparison of the two roots at error $O(X^{-70})$ gives equality. All intermediate products here have radius at most a fixed multiple of $sX^{80}$, inside the block action domain.

If all phases are trivial, $\pi([u,v])$ is within $O(X^{-70})$ of $I$, forcing $[u,v]=1$ since the error is smaller than $\delta_0$. Conversely, if $[u,v]=1$, the matrix commutator is within $O(X^{-80})$ of $I$, so the unique phase on each block is one.

If $u\in C\cap V_{sX^{80}}$ and $v\in J\cap V_{sX^{80}}$ fixes all blocks, then $u$ also fixes the blocks since it centralizes $C$, and $[u,v]\in C$ by normality. The unitary $Z_u$ commutes with $U(v)$, so $\pi([u,v])$ lies within $O(X^{-75})$ of $I$. Separation proves the last assertion. $\blacksquare$

---

<a id="3_sections/2_blocks::lem::column_bound"></a>`lem::column_bound` << [3_sections/1_setup::as::matrix_data](1_setup.md#3_sections/1_setup::as::matrix_data), [def::block_data](#3_sections/2_blocks::def::block_data), [def::phase](#3_sections/2_blocks::def::phase)

**Lemma (Number of phase columns).**
For a fixed block $E$ and any finite test set $\mathcal T$, suppose every pair $(u,a)$ with $u$ in a family of representatives and $a\in\mathcal T$ satisfies the phase conditions. Then the columns

$$
                    (\chi_E(u,a))_{a\in\mathcal T}
$$

have at most $2n_E^2$ different values.

**Proof.**

For an empty test set there is at most one column. Otherwise take one representative per column. For distinct columns of $u,v$ choose a distinguishing test $a$. Set $n=n_E$ and $B_x=U_E(x)/\sqrt n$. By [phase_rules](#3_sections/2_blocks::lem::phase_rules) the two numbers $\alpha_u=\chi_E(a,u)$ and $\alpha_v=\chi_E(a,v)$ are distinct. For $x=u,v$ the phase approximation gives

$$
    \|U_E(a)B_xU_E(a)^*-\alpha_x B_x\|_2\le X^{-70}.
$$

Both terms have Hilbert–Schmidt norm one. Invariance of the inner product under conjugation yields

$$
  \frac{2}{n}|\langle B_u,B_v\rangle|
  \le |1-\overline{\alpha_u}\alpha_v|\ |\langle B_u,B_v\rangle|
  \le 2X^{-70}.
$$

Thus the off-diagonal inner products have modulus at most $nX^{-70}\le X^{-30}$. For $z>0$ representatives the Gram matrix of the $B_x$ has trace $z$, rank at most $n^2$ and squared Hilbert–Schmidt norm at most $z+z^2X^{-60}$. Cauchy–Schwarz on its eigenvalues gives

$$
 z^2\le n^2(z+z^2X^{-60}),\qquad
 z\le\frac{n^2}{1-n^2X^{-60}}\le 2n^2.
$$

This also bounds the number of columns of an empty family. $\blacksquare$
