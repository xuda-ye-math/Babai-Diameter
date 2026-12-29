---
namespace: 4_sections/4_soluble
imports: []
---

# Order of a soluble permutation group

---

<a id="4_sections/4_soluble::lem::soluble_permutations"></a>`lem::soluble_permutations`

**Lemma (Order of a soluble permutation group).**
A soluble permutation group on $n\ge1$ points has order at most $\exp(4(n-1))$.

**Proof.**

Induct on $n$, starting with the trivial case $n=1$. For an intransitive action, the group embeds in the product of its orbit actions, so the induction bounds multiply to at most the required bound. In the transitive imprimitive case use a system of $b>1$ blocks of size $a>1$. The block action and its kernel have orders at most $\exp(4(b-1))$ and $\exp(4b(a-1))$, respectively.

In the remaining primitive case choose a minimal nontrivial normal subgroup $N$. It is abelian by solubility and minimality, and is elementary abelian by considering the subgroup killed by a prime dividing its order. Its orbits form a system of blocks. Since the permutation group is faithful and primitive, $N$ is transitive. A point stabilizer in a transitive abelian group fixes all points, so $N$ acts regularly.

The original point stabilizer acts faithfully by conjugation on $N$, because an element centralizing $N$ and fixing one point fixes every point. Writing $n=p^k=|N|$, the order is at most $n p^{k^2}$. Its logarithm is at most $\log n+(\log n)^2/\log 2\le4(n-1)$, using $(\log n)^2\le n-1$ for $n\ge1$. $\blacksquare$
