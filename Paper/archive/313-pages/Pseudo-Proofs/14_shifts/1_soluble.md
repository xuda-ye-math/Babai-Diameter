---
namespace: 14_shifts/1_soluble
imports:
  - ../4_sections/4_soluble.md
---

# Orders of soluble linear groups and exponents on orbits

A polynomial bound for the order of each primitive permutation group gives a polynomial bound for the exponent on a whole transitive orbit. For a finite group $G$, $\exp G$ denotes the least common multiple of its element orders. All logarithms are natural unless a base is indicated.

---

<a id="14_shifts/1_soluble::lem::linear_order"></a>`lem::linear_order`

**Lemma (Irreducible soluble groups).**
If $P\le\operatorname{GL}_n(q)$ is soluble and irreducible over $\mathbb F_q$, then $\log|P|\le Cn\log q$ with an absolute constant $C$.

**Proof.**

1. **Reduction to primitive groups.**
   Choose a direct sum decomposition into nonzero spaces permuted by $P$, maximizing the number $r$ of summands. Irreducibility gives transitivity. The stabilizer of one summand acts irreducibly on it, since a proper nonzero invariant subspace could be transported to all summands and their sum would contradict irreducibility. Its induced action is primitive as a linear group, since a further permuted direct sum decomposition could likewise be transported.

   The permutation image on the summands has logarithmic order at most $4r$ by [soluble_permutations](../4_sections/4_soluble.md#4_sections/4_soluble::lem::soluble_permutations). The kernel embeds in the product of the $r$ induced linear groups. Thus it suffices to prove the assertion for primitive linear groups, adding $4r$ to the sum of those bounds only once.

2. **The field of scalars.**
   Assume linear primitivity and put $V=\mathbb F_q^n$. Let $A$ be a maximal abelian normal subgroup under inclusion and put $C_0=C_P(A)$. No nontrivial normal $p$-subgroup can occur for $p=\operatorname{char}\mathbb F_q$. Such a subgroup has a nonzero fixed vector by counting orbits on $V\setminus\{0\}$, and the fixed space is $P$-invariant.

   In particular $p\nmid |A|$. The restriction to $A$ is semisimple, since a projection onto an invariant subspace can be averaged over $A$. Its isotypic components are permuted by $P$, so there is just one. The image of $\mathbb F_q[A]$ on a simple module is a field, since this algebra is commutative. Thus its image on $V$ is the same field $F$ of order $q^e$ with $e\mid n$. Conjugation induces field automorphisms fixing $\mathbb F_q$, with kernel $C_0$. Hence

   $$
                    |P:C_0|\le e,\qquad |A|\le q^e-1,
                    \qquad C_0\le\operatorname{GL}_{n/e}(F).
   $$

3. **A subgroup of class at most two.**
   Construct $A\le E\le C_0$, normal in $P$, such that

   $$
                    E'\le A=Z(E),\qquad C_{C_0}(E)=A .
   $$

   Start at $E=A$. If $C_{C_0}(E)>A$, choose a minimal nontrivial normal subgroup $B/A$ of $P/A$ in $C_{C_0}(E)/A$. It is abelian by solubility. Then $B$ centralizes $E$, and $B\cap E=A$. Replace $E$ by $EB$. The derived group remains in $A$ and the center remains equal to $A$, by maximality of $A$ among abelian normal subgroups. Each replacement strictly increases $E$, so the construction terminates.

4. **Counting automorphisms.**
   Under conjugation by $E$ on $\operatorname{End}_F(V)$ each $x\in E$ is a simultaneous eigenvector with eigenvalue $[y,x]\in A\le F^\times$ at $y$. Two such eigenvalue lists coincide only if the representatives differ by $Z(E)=A$. Representatives of different cosets are linearly independent. Indeed applying an operator minus one of its eigenvalues would shorten any minimal dependence involving two different eigenvalue lists. Thus $m=|E:A|\le(n/e)^2$.

   Conjugation embeds $C_0/A$ into the automorphisms of $E$ fixing $A$ pointwise. There are at most $m^{\log_2 m}$ possibilities for the action on $E/A$, since at most $\log_2 m$ elements generate this group. The kernel embeds into $\operatorname{Hom}(E/A,A)$ via $\alpha\mapsto(xA\mapsto\alpha(x)x^{-1})$. The images of the same generators are $m$th roots of unity in $F$, so there are at most $m^{\log_2 m}$ such homomorphisms. Consequently

   $$
                   \log |P|\le\log e+e\log q+O(\log^2(2n))
                             =O(n\log q).
   $$

   $\blacksquare$

---

<a id="14_shifts/1_soluble::lem::primitive_order"></a>`lem::primitive_order`

**Lemma (Primitive soluble permutations).**
A soluble primitive permutation group $G$ of degree $n$ satisfies $|G|\le n^C$ with an absolute constant $C$.

**Proof.**

1. **The regular normal subgroup.**
   For $n=1$ the assertion is immediate. Otherwise a minimal nontrivial normal subgroup $V$ is elementary abelian, by solubility and minimality. It is transitive since its orbits are a nontrivial invariant partition unless it is transitive. An abelian transitive permutation group acts regularly, since all point stabilizers coincide and the action is faithful.

2. **The point stabilizer.**
   Identify the points with $V$ by choosing a basepoint. The basepoint stabilizer acts faithfully on $V$ by conjugation and acts irreducibly over its prime field, since a proper nonzero invariant subspace would give a system of cosets contradicting primitivity. Now $|V|=n$, so [linear_order](#14_shifts/1_soluble::lem::linear_order) bounds the stabilizer's order by a fixed power of $n$. $\blacksquare$

---

<a id="14_shifts/1_soluble::lem::orbit_exponent"></a>`lem::orbit_exponent`

**Lemma (Transitive exponent and derived length).**
Every transitive soluble permutation group $G$ of degree $n$ satisfies

$$
                      \exp G\le n^C,\qquad
                      \operatorname{dl}G\le C\log n
$$

for an absolute constant $C$, with derived length zero for the trivial group.

**Proof.**

1. **A chain of partitions.**
   Choose a maximal chain of $G$-invariant partitions from one block to the singleton partition. At the $i$th step each parent block has the same number $r_i$ of children by transitivity, with $\prod_i r_i=n$. The stabilizer of a parent acts transitively and primitively on its children, since any intermediate partition preserved by that stabilizer could be transported to all parents. Denote the induced group by $D_i$. The actions at different parents are isomorphic.

2. **Kernels of the induced actions.**
   Let $N_i$ be the kernel on the blocks after step $i$, starting with $N_0=G$. Then $N_{i-1}/N_i$ embeds in a direct product of copies of $D_i$. Its exponent divides $\exp D_i$ and its derived length is at most $\log_2|D_i|$ by solubility. In an extension the exponent divides the product of the two exponents, and the derived length is at most the sum of the two lengths. The result follows from $|D_i|\le r_i^{O(1)}$ by [primitive_order](#14_shifts/1_soluble::lem::primitive_order). $\blacksquare$
