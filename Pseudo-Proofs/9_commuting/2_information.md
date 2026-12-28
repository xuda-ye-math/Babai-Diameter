---
namespace: 9_commuting/2_information
imports:
  - ../1_foundations/4_spectral.md
---

# Information in noisy observations

The hidden variables below have finite alphabets. The observations consist of finite data and real vectors with Gaussian noise. We use the same elementary information estimates for removing columns and for recovering factors of a product.

---

<a id="9_commuting/2_information::def::information"></a>`def::information` << [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Definition (Conditional mutual information).**
Using the entropy of a finite law, put

$$
 \mathsf I(U;O\mid Z)=\mathsf H(U\mid Z)-\mathsf H(U\mid O,Z)
$$

for finite variables. When $Z$ is constant this is $\mathsf I(U;O)$.

More generally for observations with densities we use the conditional expectation, averaged over $Z$, of the log ratio of the joint conditional density to the product of the conditional marginals. Here densities use counting or Lebesgue measure as appropriate. This agrees with the preceding definition for finite $U$ by Bayes' rule. We use this ratio only for pairs admitting such densities, in particular nondegenerate Gaussian observations and their finite mixtures.

---

<a id="9_commuting/2_information::lem::calculus"></a>`lem::calculus` << [def::information](#9_commuting/2_information::def::information)

**Lemma (Information identities).**
Conditional mutual information is symmetric, nonnegative, vanishes under conditional independence, and obeys

$$
 \mathsf I(A;B,C\mid Z)=
 \mathsf I(A;B\mid Z)+\mathsf I(A;C\mid B,Z).
$$

For finite $U$ with at most $N$ values it lies between zero and $\mathsf H(U\mid Z)\le\log N$ when one variable is $U$. If a function of $O,Z$ estimates $U$ with error probability $p$, then

$$
                    \mathsf H(U\mid O,Z)\le\log 2+p\log N.
$$

**Proof.**
For densities $p_1,p_2$ the relative entropy $\int p_1\log(p_1/p_2)$ is nonnegative by $-\log t\ge1-t$, with the value $+\infty$ allowed in the absence of absolute continuity. Applying this to the joint density and product of marginals gives nonnegativity. Symmetry and vanishing under independence follow directly. Factoring conditional densities proves the chain rule by addition of logarithms. The finite entropy upper bound follows by comparison to the uniform law.

For finite variables, factoring joint probabilities likewise gives the entropy chain rule

$$
           \mathsf H(U,V\mid Z)=\mathsf H(V\mid Z)+\mathsf H(U\mid V,Z).
$$

Adjoin the indicator of an incorrect estimate to $U$ and apply this rule conditional on $O,Z$. The indicator costs at most $\log2$ and only on error can further entropy remain, at most $\log N$ there. $\blacksquare$

---

<a id="9_commuting/2_information::lem::Gaussian"></a>`lem::Gaussian` << [def::information](#9_commuting/2_information::def::information)

**Lemma (Gaussian observations).**
Let a finite pair $(U,Y)$ determine a vector $a(U,Y)$ in a real Euclidean space. Observe $O=a(U,Y)+\lambda G$, with $G$ an independent standard real Gaussian and $\lambda>0$. Any reference vector $b(Y)$ gives

$$
       \mathsf I(U;O\mid Y)\le
                \frac{\mathbb E\|a(U,Y)-b(Y)\|^2}{2\lambda^2}.
$$

If, given $Y$, the means of distinct candidates are separated by distance at least $s>0$, the nearest mean estimate among at most $N$ candidates has error probability at most $N\exp(-s^2/(8\lambda^2))$.

**Proof.**
For fixed $u,y$ the relative entropy from the conditional observation law to the Gaussian with mean $b(y)$ and covariance $\lambda^2 I$ is $\|a(u,y)-b(y)\|^2/(2\lambda^2)$, by expanding the two squared distances in the log densities. Insert the density given $Y$ alone between the two densities in this ratio. Averaging gives the claimed mutual information plus a nonnegative relative entropy by [calculus](#9_commuting/2_information::lem::calculus).

For a competitor at distance $t$, its being at least as close as the true mean requires a standard real Gaussian in the direction of the difference to be at least $t/(2\lambda)$. A standard real Gaussian $g$ satisfies $\mathbb E e^{ug}=e^{u^2/2}$ by completing the square. Markov's inequality gives $\Pr(g\ge u)\le e^{-u^2/2}$ for $u>0$. Sum the bound over competitors. $\blacksquare$
