---
namespace: 9_shifts/1_soluble
imports:
  - ../3_sections/1_setup.md
---

# Derived length of soluble linear sections

Write $G^{(0)}=G$ and $G^{(i+1)}=[G^{(i)},G^{(i)}]$. The derived length $\operatorname{dl}G$ of a soluble group is the least $i$ with $G^{(i)}=1$. In an extension the derived series reaches the kernel within the derived length of the quotient. The remaining length is at most that of the kernel. In a subgroup of a direct product the length is at most the maximum of the factor lengths.

---

<a id="9_shifts/1_soluble::lem::permutation_depth"></a>`lem::permutation_depth`

**Lemma (Permutation images).**
For $n\ge1$ a soluble permutation group $D$ on $n$ points has $\operatorname{dl}D\le15\log_2 n$.

**Proof.**
For the trivial group the length is zero. Otherwise $n\ge2$ and $|D|\le n!\le n^n$. Glasby's estimate in part 1 of [derived_words](../3_sections/1_setup.md#3_sections/1_setup::lem::derived_words) gives

$$
 \operatorname{dl}D<9+3\log_2\log_2|D|
 \le 9+3\log_2(n\log_2 n)\le9+6\log_2 n\le15\log_2 n .
 \qquad\blacksquare
$$

---

<a id="9_shifts/1_soluble::lem::linear_depth"></a>`lem::linear_depth`

**Lemma (Derived length independent of the field).**
For any finite field $\mathbb F_q$ and $d\ge1$, every soluble section $L$ of $\operatorname{GL}_d(q)$ satisfies

$$
                    \operatorname{dl}L\le40\log_2(2d).
$$

**Proof.**

1. **A soluble group mapping onto the section.**
   In a subgroup mapping onto $L$, choose a subgroup $B$ minimal under inclusion among those still mapping onto $L$. Write $C$ for its kernel. For each Sylow subgroup $U$ of $C$, all its $B$-conjugates are $C$-conjugate by the Sylow theorems. Thus $B=C N_B(U)$, and $N_B(U)$ still maps onto $L$.

   Minimality gives $U\triangleleft B$. It follows that $C$ is the direct product of its Sylow subgroups and is soluble, so $B$ is soluble. It suffices to bound $\operatorname{dl}B$.

2. **Primitive linear actions.**
   Extend scalars to an algebraic closure of $\mathbb F_q$, preserving dimension and faithfulness. Consider a finite irreducible soluble linear group $P$ there of dimension $v\ge2$ that permutes no decomposition into two or more nonzero direct summands.

   Every abelian normal subgroup acts by scalars. Its commuting matrices have a common eigenvector, by restricting successively to invariant eigenspaces. The common eigenspaces for distinct characters form a direct sum permuted by $P$. Indeed, in a shortest dependence between nonzero vectors of different characters, applying a group element minus one of its eigenvalues would give a shorter dependence. Irreducibility makes the sum the whole space, and primitivity leaves just one character.

   Let $Z$ be the subgroup of scalar matrices in $P$. Choose $E$ maximal among normal subgroups containing $Z$ with $E'\le Z$. Its center is abelian normal in $P$, so $Z(E)=Z$.

   In fact $C_P(E)=Z$. Otherwise $C_P(E)/Z$ contains a minimal nontrivial normal subgroup $D/Z$ of $P/Z$. This subgroup is abelian by solubility. Since $D$ centralizes $E$, we have $D\cap E=Z$ and $(DE)'\le Z$, contradicting maximality.

   For conjugation by $E$ on the space of matrices, each $x\in E$ is a common eigenvector with eigenvalue $yxy^{-1}x^{-1}\in Z$ at $y\in E$. Two eigenvalue lists agree only when the representatives differ by an element of $Z(E)$. Thus coset representatives are linearly independent by the same shortest dependence argument, giving $|E/Z|\le v^2$.

   Let $K$ be the kernel of the action of $P$ on $E/Z$. We have a homomorphism

   $$
     K\longrightarrow\operatorname{Hom}(E/Z,Z),\qquad
     g\longmapsto\big(xZ\longmapsto gxg^{-1}x^{-1}\big).
   $$

   The differences lie in $Z$, which is fixed pointwise, so they are independent of the representative and multiply in both variables. The kernel is $C_P(E)=Z$. Thus $\operatorname{dl}K\le2$. Applying [permutation_depth](#9_shifts/1_soluble::lem::permutation_depth) to $P/K$ on the elements of $E/Z$ gives

   $$
       \operatorname{dl}P\le2+15\log_2|E/Z|
                         \le2+30\log_2 v\le32\log_2 v .
   $$

3. **Irreducible actions.**
   In an arbitrary irreducible soluble group of dimension $v$, choose a permuted decomposition with as many nonzero summands $r$ as possible. They form a single orbit. The stabilizer of one summand acts irreducibly and primitively on it. A proper nonzero invariant subspace would transport to a proper nonzero invariant direct sum over all summands, and a permuted decomposition would transport to a refinement. Both transports are well defined because two choices differ by the stabilizer.

   The kernel of the permutation action embeds in the product of the stabilizers' images on the summands. Allowing one layer for a group of dimension one, part 2 and [permutation_depth](#9_shifts/1_soluble::lem::permutation_depth) bound the total length by

   $$
         15\log_2 r+1+32\log_2(v/r)\le1+32\log_2 v .
   $$

4. **The kernel on the composition factors.**
   Choose a composition series of the natural module for $B$ over the algebraic closure. The quotient by the common kernel of the actions on its factors embeds in a product of the irreducible groups just estimated. In a basis adapted to the series, the common kernel lies in $I+\mathfrak n$, with $\mathfrak n$ the algebra of strictly upper triangular matrices. The commutator of two elements of $I+\mathfrak n^s$ is in $I+\mathfrak n^{2s}$, since multiplication modulo $\mathfrak n^{2s}$ there is addition of the strictly upper triangular parts. As $\mathfrak n^d=0$, the kernel has derived length at most $\lceil\log_2 d\rceil$. Thus

   $$
        \operatorname{dl}L\le1+32\log_2 d+\lceil\log_2 d\rceil
                         \le 40\log_2(2d).\qquad\blacksquare
   $$
