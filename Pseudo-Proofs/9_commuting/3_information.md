---
namespace: 9_commuting/3_information
imports: []
---

# Information in noisy observations

The hidden variables below have finite alphabets. The observations consist of finite data and real vectors with Gaussian noise. We use the same elementary information estimates for removing columns and for recovering factors of a product.

---

<a id="9_commuting/3_information::def::information"></a>`def::information`

**Definition (Entropy and mutual information).**
For a finite variable $U$ let $\mathsf H(U)=-\sum_u p_u\log p_u$, using $0\log0=0$. Conditional entropy $\mathsf H(U\mid Z)$ is the average entropy of the conditional law. We write

$$
 \mathsf I(U;O\mid Z)=\mathsf H(U\mid Z)-\mathsf H(U\mid O,Z),
 \qquad \mathsf I(U;O)=\mathsf H(U)-\mathsf H(U\mid O).
$$

More generally for observations with densities we use the conditional expectation, averaged over $Z$, of the log ratio of the joint conditional density to the product of the conditional marginals. Here densities use counting or Lebesgue measure as appropriate. This agrees with the preceding definition for finite $U$ by Bayes' rule. We use this ratio only for pairs admitting such densities, in particular nondegenerate Gaussian observations and their finite mixtures.

---

<a id="9_commuting/3_information::lem::calculus"></a>`lem::calculus` << [def::information](#9_commuting/3_information::def::information)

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

<a id="9_commuting/3_information::lem::Gaussian"></a>`lem::Gaussian` << [def::information](#9_commuting/3_information::def::information)

**Lemma (Gaussian observations).**
Let a finite pair $(U,Y)$ determine a vector $a(U,Y)$ in a real Euclidean space. Observe $O=a(U,Y)+\lambda G$, with $G$ an independent standard real Gaussian and $\lambda>0$. Any reference vector $b(Y)$ gives

$$
       \mathsf I(U;O\mid Y)\le
                \frac{\mathbb E\|a(U,Y)-b(Y)\|^2}{2\lambda^2}.
$$

If, given $Y$, the means of distinct candidates are separated by distance at least $s>0$, the nearest mean estimate among at most $N$ candidates has error probability at most $N\exp(-s^2/(8\lambda^2))$.

**Proof.**
For fixed $u,y$ the relative entropy from the conditional observation law to the Gaussian with mean $b(y)$ and covariance $\lambda^2 I$ is $\|a(u,y)-b(y)\|^2/(2\lambda^2)$, by expanding the two squared distances in the log densities. Insert the density given $Y$ alone between the two densities in this ratio. Averaging gives the claimed mutual information plus a nonnegative relative entropy by [calculus](#9_commuting/3_information::lem::calculus).

For a competitor at distance $t$, its being at least as close as the true mean requires a standard real Gaussian in the direction of the difference to be at least $t/(2\lambda)$. A standard real Gaussian $g$ satisfies $\mathbb E e^{ug}=e^{u^2/2}$ by completing the square. Markov's inequality gives $\Pr(g\ge u)\le e^{-u^2/2}$ for $u>0$. Sum the bound over competitors. $\blacksquare$

---

<a id="9_commuting/3_information::def::columns"></a>`def::columns` << [def::information](#9_commuting/3_information::def::information)

**Definition (Information in selected columns).**
Let $X_j=X_j(U)$ be deterministic real vectors indexed by a finite set $\mathcal I$, with $U$ finite. For independent standard Gaussians $G_j$, also independent of $U$, put

$$
 \mathcal F(I,\lambda)=\mathsf I(U;(X_j+\lambda G_j)_{j\in I}),
        \qquad I\subseteq\mathcal I,\quad\lambda>0 .
$$

For $\lambda^-<\lambda^+$ write $\Delta(I)=\mathcal F(I,\lambda^-)-\mathcal F(I,\lambda^+)$. Couple the observations $O_j^-,O_j^+$ by adding to $O_j^-$ independent Gaussian noise of variance $(\lambda^+)^2-(\lambda^-)^2$ in each real coordinate, independently for each $j$. Write $O_I^\pm=(O_j^\pm)_{j\in I}$.

---

<a id="9_commuting/3_information::lem::weights"></a>`lem::weights` << [def::columns](#9_commuting/3_information::def::columns)

**Lemma (Weights for one noise level and for a difference).**
The function $\mathcal F$ is decreasing in the noise level and increasing in the set of indices, with weak inequalities. For either $h(I)=\mathcal F(I,\lambda)$ or $h(I)=\Delta(I)$, each $I$ admits nonnegative weights $a_j(I)$, $j\in I$, satisfying

$$
        h(I)=\sum_{j\in I}a_j(I),\qquad
        h(J)\ge\sum_{j\in J}a_j(I)\quad(J\subseteq I).
$$

If $Y$ is finite and the coupled noises are independent of $(U,Y)$, then for $J\subseteq I$

$$
 \mathsf I(U;O_I^-\mid Y)-\mathsf I(U;O_J^+\mid Y)
          \le\mathcal F(I,\lambda^-)-\mathcal F(J,\lambda^+).
$$

**Proof.**
The chain rule in [calculus](#9_commuting/3_information::lem::calculus) shows that adding an observation increases information. The more noisy observation is conditionally independent of $U$ given the less noisy one, so applying the chain rule in both orders proves monotonicity in the noise level.

For observations $O_j$ independent given $U,Z$, the function $g(J)=\mathsf I(U;O_J\mid Z)$ has diminishing increments. Indeed for $A\subseteq B$ and $j\notin B$ the difference of the increments at $A$ and $B$ is

$$
 \mathsf I(O_j;O_{B\setminus A}\mid O_A,Z)
 -\mathsf I(O_j;O_{B\setminus A}\mid U,O_A,Z)\ge0 ,
$$

by conditional independence in the second term. Thus $g$ is submodular. For any fixed order of $I$, use the increments along the full order as weights. The increments along the restricted order on $J$ are at least the corresponding weights. This proves the assertions for $\mathcal F$ with $Z$ constant.

For $\Delta$ use $g_I(J)=\mathsf I(U;O_J^-\mid O_I^+)$ on subsets of $I$. The observations $O_j^-$ are independent given $U,O_I^+$, by the independent noise pairs. The coupling gives $g_I(I)=\Delta(I)$. Also $g_I(J)\le g_J(J)=\Delta(J)$ since the difference $g_J(J)-g_I(J)$ equals

$$
 \mathsf I(O_J^-;O_{I\setminus J}^+\mid O_J^+)
 -\mathsf I(O_J^-;O_{I\setminus J}^+\mid U,O_J^+)
$$

and the second term vanishes. The weights for $g_I$ now work for $\Delta$.

Finally $\mathsf I(U;O\mid Y)=\mathsf I(U;O)-\mathsf I(Y;O)$ for either observation, since its noise is independent of $(U,Y)$. Subtract and use $\mathsf I(Y;O_I^-)\ge\mathsf I(Y;O_J^+)$, again by the coupling. $\blacksquare$

---

<a id="9_commuting/3_information::lem::survival"></a>`lem::survival` << [def::columns](#9_commuting/3_information::def::columns)

**Lemma (Persistence over a short interval).**
Let $I_b\supseteq\cdots\supseteq I_e$ be random subsets. Conditional on the history at any step, each surviving index has probability at most $p\in(0,1/2]$ of removal at the next step. If $e-b\le1/p$, then for any $u>0$,

$$
         \Pr\left(\max_{b\le i\le e}\Delta(I_i)>u\right)
                               \le 4\,\mathbb E\Delta(I_e)/u .
$$

**Proof.**
Condition on the history at the first step $i$ at which $\Delta(I_i)>u$. Each index in $I_i$ survives to the end with conditional probability at least $(1-p)^{1/p}\ge1/4$, the latter by concavity of $\log(1-p)$ on $[0,1/2]$. Use the decomposition in [weights](#9_commuting/3_information::lem::weights) at $I_i$. The conditional expectation of $\Delta(I_e)$ is at least one quarter of their sum. Summing over the possible first steps proves the inequality. $\blacksquare$
