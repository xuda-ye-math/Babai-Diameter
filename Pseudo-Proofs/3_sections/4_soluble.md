---
namespace: 3_sections/4_soluble
imports: []
---

# Order of a soluble permutation group

We count the permutations in a soluble action by passing to the image, a faithful permutation group. The estimate is linear in the degree after taking logarithms.

---

<a id="3_sections/4_soluble::lem::soluble_permutations"></a>`lem::soluble_permutations`

**Lemma (Order of a soluble permutation group).**
A soluble permutation group on $n\ge1$ points has order at most $\exp(4(n-1))$.

**Proof.**

Induct on $n$, starting with the trivial case $n=1$. Write $H$ for the group. If there are $k>1$ orbits then $H$ embeds in the product of its images on the orbits. These images are soluble, so the induction hypothesis bounds their product order by $\exp(4(n-k))$.

In the transitive imprimitive case use an invariant partition into $b>1$ blocks of size $a>1$. The image on the blocks has order at most $\exp(4(b-1))$ by induction. The kernel embeds into the product of its images on the individual blocks. Each of these images is soluble of degree $a$, so the order of the kernel is at most $\exp(4b(a-1))$. Adding the exponents gives $4(ab-1)$.

In the remaining primitive case choose a minimal nontrivial normal subgroup $N$ of $H$. Its derived subgroup is proper by solubility and normal in $H$, so $N$ is abelian. For a prime $p$ dividing $|N|$ the subgroup killed by $p$ is characteristic and nontrivial, hence equals $N$. Thus $N$ is elementary abelian. Its orbits form an invariant partition. Since the action is faithful and primitive, $N$ must be transitive. An element of $N$ fixing one point fixes the whole $N$-orbit by commutativity, so $N$ acts regularly.

Put $n=|N|=p^k$. A point stabilizer in $H$ acts faithfully by conjugation on $N$, since an element fixing one point and centralizing $N$ fixes all points. This embeds the stabilizer into $\mathrm{GL}_k(\mathbb F_p)$, of order at most $p^{k^2}$. Hence

$$
        \log |H|\le\log n+k^2\log p
             \le\log n+\frac{(\log n)^2}{\log 2}\le4(n-1).
$$

Indeed $\log n\le n-1$ and Cauchy–Schwarz gives $(\int_1^n dt/t)^2\le(n-1)\int_1^n dt/t^2\le n-1$. $\blacksquare$
