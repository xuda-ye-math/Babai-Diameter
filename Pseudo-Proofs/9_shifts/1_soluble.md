---
namespace: 9_shifts/1_soluble
imports:
  - ../3_sections/4_soluble.md
---

# Soluble linear groups and exponents on orbits

For a finite group $G$, write $\exp G$ for the least common multiple of its element orders. Write $G^{(0)}=G$ and $G^{(i+1)}=[G^{(i)},G^{(i)}]$. The derived length $\operatorname{dl}G$ of a soluble group is the least $i$ with $G^{(i)}=1$. We first estimate orders in primitive actions. Keeping the scalar subgroup separate will give a bound for linear groups that depends only on dimension.

---

<a id="9_shifts/1_soluble::lem::linear_order"></a>`lem::linear_order`

**Lemma (Irreducible soluble groups).**
If $P\le\operatorname{GL}_n(q)$ is soluble and irreducible over $\mathbb F_q$, then $\log|P|\le Cn\log q$ with an absolute constant $C$. Suppose in addition that $P$ is linearly primitive, meaning that no direct sum decomposition into two or more nonzero spaces is permuted by $P$. Then some abelian normal subgroup $A$ satisfies

$$
              \log_2 |P/A|\le\log_2 n+8(\log_2 n)^2 .
$$

**Proof.**

1. **Reduction to primitive groups.**
   Choose a direct sum decomposition into nonzero spaces permuted by $P$, maximizing the number $r$ of summands. Irreducibility gives transitivity. The stabilizer of one summand acts irreducibly on it, since a proper nonzero invariant subspace could be transported to all summands and their sum would contradict irreducibility. Its induced action is primitive as a linear group, since a further permuted direct sum decomposition could likewise be transported.

   The permutation image on the summands has logarithmic order at most $4r$ by [soluble_permutations](../3_sections/4_soluble.md#3_sections/4_soluble::lem::soluble_permutations). The kernel embeds in the product of the $r$ induced linear groups. Thus it suffices to prove the assertion for primitive linear groups, adding $4r$ to the sum of those bounds only once.

2. **The field of scalars.**
   Assume linear primitivity and put $V=\mathbb F_q^n$. Let $A$ be a maximal abelian normal subgroup under inclusion and put $C_0=C_P(A)$. No nontrivial normal $p$-subgroup can occur for $p=\operatorname{char}\mathbb F_q$. Any normal $p$-subgroup has a nonzero fixed vector by counting orbits on $V\setminus\{0\}$. Its fixed space is $P$-invariant, hence all of $V$, so the subgroup is trivial by faithfulness.

   The Sylow $p$-subgroup of $A$ is characteristic in $A$, so $p\nmid |A|$. The restriction to $A$ is semisimple, since a projection onto an invariant subspace can be averaged over $A$. Its isotypic components are permuted by $P$, so there is just one. A simple module for the commutative algebra $\mathbb F_q[A]$ is cyclic with a maximal ideal as annihilator. The image algebra on this module is therefore a field.

   As $V$ is a sum of copies of this simple module, the image algebra on $V$ is the same field $F$, of order $q^e$ with $e\mid n$. Conjugation induces field automorphisms fixing $\mathbb F_q$, with kernel $C_0$. Since these automorphisms are powers of the $q$th power map,

   $$
                    |P:C_0|\le e,\qquad |A|\le q^e-1,
                    \qquad C_0\le\operatorname{GL}_{n/e}(F).
   $$

3. **A subgroup of class at most two.**
   Construct $A\le E\le C_0$, normal in $P$, such that

   $$
                    E'\le A=Z(E),\qquad C_{C_0}(E)=A .
   $$

   Start at $E=A$. If $C_{C_0}(E)>A$, choose a minimal nontrivial normal subgroup $B/A$ of $P/A$ inside the normal subgroup $C_{C_0}(E)/A$. It is abelian by solubility. Then $B$ centralizes $E$, and $B\cap E=Z(E)=A$.

   Replace $E$ by $EB$. Its derived group is contained in $E'B'\le A$ and its center is abelian normal in $P$ and contains $A$. Maximality forces this center to equal $A$. Each replacement strictly increases $E$, so the construction terminates.

4. **Counting automorphisms.**
   Under conjugation by $E$ on $\operatorname{End}_F(V)$ each $x\in E$ is a simultaneous eigenvector with eigenvalue $[y,x]\in A\le F^\times$ at $y$. Two such eigenvalue lists coincide only if the representatives differ by $Z(E)=A$. Representatives of different cosets are linearly independent. Indeed applying an operator minus one of its eigenvalues would shorten any minimal dependence involving two different eigenvalue lists. Thus $m=|E:A|\le(n/e)^2$.

   Conjugation embeds $C_0/A$ into the automorphisms of $E$ fixing $A$ pointwise. There are at most $m^{\log_2 m}$ possibilities for the action on $E/A$, since a generating set of size at most $\log_2 m$ can be chosen by successive doublings. The kernel embeds into $\operatorname{Hom}(E/A,A)$ via $\alpha\mapsto(xA\mapsto\alpha(x)x^{-1})$. Indeed the discrepancy is central, is unchanged on replacing $x$ by $xa$ for $a\in A$, and multiplies under products in $E$ as well as under composition of such automorphisms.

   The images of the chosen generators are $m$th roots of unity in $F$, so there are at most $m^{\log_2 m}$ such homomorphisms. Consequently

   $$
          \log_2|P/A|\le\log_2 e+2(\log_2 m)^2
                           \le\log_2 n+8(\log_2 n)^2 .
   $$

   Adding $\log|A|\le e\log q$ gives $\log|P|=O(n\log q)$ in the primitive case and completes the reduction. $\blacksquare$

---

<a id="9_shifts/1_soluble::lem::primitive_order"></a>`lem::primitive_order`

**Lemma (Primitive soluble permutations).**
A soluble primitive permutation group $G$ of degree $n$ satisfies $|G|\le n^C$ with an absolute constant $C$.

**Proof.**

1. **The regular normal subgroup.**
   For $n=1$ the assertion is immediate. Otherwise a minimal nontrivial normal subgroup $V$ is elementary abelian, by solubility and minimality. It is transitive since its orbits are a nontrivial invariant partition unless it is transitive. An abelian transitive permutation group acts regularly, since all point stabilizers coincide and the action is faithful.

2. **The point stabilizer.**
   Identify the points with $V$ by choosing a basepoint. The basepoint stabilizer acts faithfully on $V$ by conjugation, since a centralizing element fixing the basepoint fixes its entire $V$-orbit. It acts irreducibly over the prime field, since a proper nonzero invariant subspace would give a system of cosets contradicting primitivity. Now $|V|=n$, so [linear_order](#9_shifts/1_soluble::lem::linear_order) bounds the stabilizer's order by a fixed power of $n$. $\blacksquare$

---

<a id="9_shifts/1_soluble::lem::orbit_exponent"></a>`lem::orbit_exponent`

**Lemma (Transitive exponent and derived length).**
Every transitive soluble permutation group $G$ of degree $n$ satisfies

$$
                      \exp G\le n^C,\qquad
                      \operatorname{dl}G\le 18\log_2 n
$$

for an absolute constant $C$, with derived length zero for the trivial group.

**Proof.**

1. **A chain of partitions.**
   Choose a maximal chain of $G$-invariant partitions from one block to the singleton partition. At the $i$th step each parent block has the same number $r_i$ of children by transitivity, with $\prod_i r_i=n$. The stabilizer of a parent acts transitively and primitively on its children, since any intermediate partition preserved by that stabilizer could be transported to all parents. Denote the induced group by $D_i$. The actions at different parents are isomorphic.

2. **Kernels of the induced actions.**
   Let $N_i$ be the kernel on the blocks after step $i$, starting with $N_0=G$. Then $N_{i-1}/N_i$ embeds in a direct product of copies of $D_i$. Its exponent divides $\exp D_i$ and its derived length is at most $\operatorname{dl}D_i$. In an extension, raising to the exponent of the quotient takes elements into the kernel. Likewise, taking as many derived subgroups as the derived length of the quotient takes the group into the kernel. The exponent bound follows by multiplying the bounds $|D_i|\le r_i^{O(1)}$ from [primitive_order](#9_shifts/1_soluble::lem::primitive_order).

3. **An explicit length bound.**
   Put $t_i=\log_2 r_i\ge1$. The regular normal subgroup in [primitive_order](#9_shifts/1_soluble::lem::primitive_order) has a generating set of size at most $t_i$. The point stabilizer acts faithfully by automorphisms, so recording the images of those generators gives $\log_2|D_i|\le t_i+t_i^2$. By Glasby's bound as quoted in [EMST](../references.md#references::ref::EMST),

   $$
   \operatorname{dl}D_i<3\log_2\log_2|D_i|+9
       \le12+6\log_2 t_i\le18t_i .
   $$

   Summing along the chain gives the assertion, including the empty chain for $n=1$. $\blacksquare$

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

2. **Irreducible images.**
   For a primitive irreducible soluble group $D$ of dimension $v\ge2$, set $t=\log_2 v\ge1$. The subgroup $A$ in [linear_order](#9_shifts/1_soluble::lem::linear_order) satisfies $\log_2|D/A|\le9t^2$. If the quotient is nontrivial, Glasby's bound from [EMST](../references.md#references::ref::EMST) gives

   $$
           \operatorname{dl}D\le1+\operatorname{dl}(D/A)
             <10+3\log_2(9t^2)\le20+6\log_2 t\le26t .
   $$

   The same upper bound holds for a trivial quotient. In dimension one we allow one layer.

   For any irreducible soluble group of dimension $v$, choose a maximal number $r$ of permuted direct summands as in [linear_order](#9_shifts/1_soluble::lem::linear_order). The action on them is transitive, and the kernel embeds in a product of primitive linear groups of dimension $v/r$. By [orbit_exponent](#9_shifts/1_soluble::lem::orbit_exponent), the total derived length is at most

   $$
          18\log_2 r+1+26\log_2(v/r)\le1+26\log_2 v .
   $$

3. **The kernel on the composition factors.**
   Choose a composition series of the natural module for $B$. The quotient by the common kernel of the actions on its factors embeds in a product of the irreducible groups just estimated. In a basis adapted to the series, the common kernel lies in $I+\mathfrak n$, with $\mathfrak n$ the algebra of strictly upper triangular matrices. The commutator of two elements of $I+\mathfrak n^s$ is in $I+\mathfrak n^{2s}$, since multiplication modulo $\mathfrak n^{2s}$ there is addition of the strictly upper triangular parts. As $\mathfrak n^d=0$, the kernel has derived length at most $\lceil\log_2 d\rceil$. Thus

   $$
        \operatorname{dl}L\le1+26\log_2 d+\lceil\log_2 d\rceil
                         \le 40\log_2(2d).\qquad\blacksquare
   $$
