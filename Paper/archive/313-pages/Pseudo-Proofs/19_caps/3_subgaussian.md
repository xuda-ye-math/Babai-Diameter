---
namespace: 19_caps/3_subgaussian
imports:
  - ../1_foundations/1_notation.md
  - ../9_commuting/2_information.md
---

# Concentration for products of phases

Let $K\to\infty$, $W>0$, $\log K=o(W)$, $W=o(K)$ and $d\le e^{3K}$. We use entropy and mutual information<sup>[information](../9_commuting/2_information.md#9_commuting/2_information::def::information)</sup> for finite sets of labels. A label may have the same value as another label. Restrictions and uniform choices always count the labels themselves.

---

<a id="19_caps/3_subgaussian::def::matching"></a>`def::matching`

**Definition (Subgaussian bound on matchings).**
Let $\mu$ be a law on a finite set $B$ with functions $\chi_i:B\to\mathbb T$, $1\le i\le d$, where $\mathbb T$ is the unit circle. A term

$$
         r_e=\prod_{j=1}^{l}\chi_{i_j}^{\varepsilon_j}
               \qquad(1\le l\le4,\ \varepsilon_j\in\{1,-1\})
$$

has support the set of its indicated indices, with repetitions allowed in the list. A matching is a family of terms with pairwise disjoint supports. Say the bound holds with constant $L_0\ge1$ if for every matching and all complex coefficients,

$$
     \log\mathbb E_\mu\exp\left(
        \operatorname{Re}\sum_e b_e(r_e-\mathbb E_\mu r_e)\right)
                     \le L_0\sum_e |b_e|^2 .
$$

We use $\operatorname{Var}Z=\mathbb E|Z-\mathbb EZ|^2$ for a complex variable.

---

<a id="19_caps/3_subgaussian::lem::restrict"></a>`lem::restrict` << [def::matching](#19_caps/3_subgaussian::def::matching), [9_commuting/2_information::def::information](../9_commuting/2_information.md#9_commuting/2_information::def::information)

**Lemma (A restriction with matching bounds).**
For every fixed $c>0$ a nonempty $B$ has a nonempty subset $B_0$ of log loss at most $de^{-cW}$ on which the uniform law satisfies the matching bound with $L_0=e^{O_c(W)}$.

**Proof.**

Choose $q=e^{-(c+2)W}$, $A=10^5q^{-4}$. Take a uniform label $x$ and independently a coordinate set $I$ with inclusion probability $q$ independently for each index. Record the phases on $I$ to absolute error $e^{-20K}$, denoting this record by $Z$. Thus $\mathsf H(Z\mid I)\ll Kqd$.

For any matching and $\sum_e|b_e|^2=1$ write $Y=\operatorname{Re}\sum_e b_e r_e$. Estimate it by retaining only those terms with support contained in $I$, multiplying each by $q^{-|\operatorname{supp} e|}$ and using the recorded phases.

For exact phases and a fixed label the summands are independent and the estimate is unbiased. The sum of the squares of their range lengths is at most $4q^{-8}$. The additional rounding error is at most $10e^{-20K}q^{-4}\sqrt d=o(1)$. Hence the actual estimate $\widehat Y$ satisfies

$$
              \Pr_I(|\widehat Y-Y|>u)\le 2e^{-q^8u^2/16}
                                  \qquad(u\ge1).
$$

Indeed the logarithmic moment generating function of a centered real variable in a range of length $l$ has second derivative at most $l^2/4$, the variance bound under each exponential tilt. Its value is therefore at most $s^2 l^2/8$ at $s$. Add these estimates and optimize the exponential Markov bound with threshold $u/2$.

1. **The splitting rule.** Form a deterministic binary tree of subsets of $B$ without using $I$. At a node take the uniform law there. For each $Y$ take the midpoint $m$ of its interval of medians. If there is a $Y$ and $t\ge A$ with

   $$
                    p(t)=\Pr(Y\ge m+t)>\exp(-t^2/A^2),
   $$

   use the following split. If there is none, make this node a leaf. Lower tails are included by negating the coefficients.

   Put $p=p(t)$ and $u=100q^{-4}\sqrt{\log(1/p)}$. If $p(t-2u)>\sqrt p$, decrease $t$ by $2u$ and repeat with the new $p$. Each decrease at least halves $\log(1/p)$, so the sum of all possible decreases is bounded by

   $$
               200(1-2^{-1/2})^{-1}q^{-4}\sqrt{\log(1/p_{\rm initial})}
                           <t_{\rm initial}/2 .
   $$

   The thresholds stay positive and $p\le1/2$, so this ends with $p(t-2u)\le\sqrt p$.

   Split by $D_1=\mathbf1_{\{Y\ge m+t\}}$. The estimate $D_2=\mathbf1_{\{\widehat Y\ge m+t-u\}}$ satisfies

   $$
             \Pr(D_2=1\mid D_1=1)\ge1-p^{20},\qquad
                       \Pr(D_2=1)\le\sqrt p+p^{20}.
   $$

   These inequalities follow from the bound for each fixed label. By [calculus](../9_commuting/2_information.md#9_commuting/2_information::lem::calculus),

   $$
         \mathsf I(D_1;I,Z)\ge\mathsf I(D_1;D_2)
                       \gg p\log(1/p)\gg\mathsf H(D_1).
   $$

   For the middle inequality use the contribution with $D_1=1$ in the conditional relative entropy formula. If $p\le1/16$, its Bernoulli relative entropy before multiplication by $p$ is at least

   $$
    (1-p^{20})\log\frac1{\sqrt p+p^{20}}
                      -p^{20}(1+20\log(1/p))\ge\tfrac14\log(1/p).
   $$

   For $1/16\le p\le1/2$ the parameters differ by a fixed amount, and the second derivative in the first parameter of binary relative entropy is at least four.

2. **Counting the loss.** Each split is proper, so the tree is finite. With $D_*$ the leaf, apply the chain rules of [calculus](../9_commuting/2_information.md#9_commuting/2_information::lem::calculus) to all successive choices, padding with deterministic choices as needed. Conditional on reaching a node the label remains independent of $I$, so all bounds apply conditionally. Thus

   $$
            \mathsf H(D_*)\ll\mathsf I(D_*;I,Z)
                        =\mathsf I(D_*;Z\mid I)\ll Kqd.
   $$

   A largest leaf costs at most this entropy, hence at most $de^{-cW}$.

3. **Exponential moments on the leaf.** For every indicated $Y$ let $Y'$ be an independent copy under the uniform law on the leaf. The two tails relative to a median give

   $$
      \Pr(|Y-Y'|>u)\le4e^{-u^2/(4A^2)},\qquad
              \mathbb E|Y-Y'|^{2j}\le4 j!(4A^2)^j\quad(j\ge1).
   $$

   The first bound is trivial for $u<2A$, and integration gives the second. By Jensen's inequality and the symmetry of $Y-Y'$,

   $$
    \mathbb E e^{s(Y-\mathbb E Y)}
    \le\mathbb E e^{s(Y-Y')}
    \le 1+4\sum_{j\ge1}\frac{(4s^2 A^2)^j}{j!}
    \le\exp(16s^2 A^2),
   $$

   using $(2j)!\ge(j!)^2$. Scaling gives the assertion. $\blacksquare$

---

<a id="19_caps/3_subgaussian::lem::moments"></a>`lem::moments` << [def::matching](#19_caps/3_subgaussian::def::matching), [9_commuting/2_information::def::information](../9_commuting/2_information.md#9_commuting/2_information::def::information)

**Lemma (Variance and changes of means).**
Suppose the matching bound holds. For any matching we have

$$
 \begin{aligned}
     \operatorname{Var}_\mu\left(\sum_e b_e r_e\right)
                          &\le4L_0\sum_e |b_e|^2,\\
     \sum_e|\mathbb E_\nu r_e-\mathbb E_\mu r_e|^2
                          &\le4L_0 D(\nu\Vert\mu)
 \end{aligned}
$$

for every law $\nu$ absolutely continuous with respect to $\mu$, with $D$ relative entropy.

**Proof.**
Apply the bound at $s b_e$ for real $s$ and compare second derivatives at zero. Repeat with $i b_e$ and add. For a real function $F$ on the label set,

$$
            \mathbb E_\nu F\le\log\mathbb E_\mu e^F+D(\nu\Vert\mu)
$$

by comparing $\nu$ to the law with density proportional to $e^F$ with respect to $\mu$, using [calculus](../9_commuting/2_information.md#9_commuting/2_information::lem::calculus). Take $F$ to be the centered real part in the definition and maximize the linear expression minus $L_0\sum|b_e|^2$ over the coefficients. $\blacksquare$

---

<a id="19_caps/3_subgaussian::lem::phase_covariance"></a>`lem::phase_covariance` << [def::matching](#19_caps/3_subgaussian::def::matching), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Covariance of conjugated contractions).**
Let $D_x=\operatorname{diag}(\chi_i(x))$ with $x$ satisfying the matching bound. Regard a matrix as a vector with Hilbert–Schmidt norm. Its covariance is the mean outer product of its centered vector with itself. For a contraction $U$,

$$
     \|\operatorname{Cov}(D_x^* U D_x)\|\le16L_0 .
$$

For a product of $m$ independent such phases with constants bounded by $L_0$, the right side becomes $16m L_0$. Fixed diagonal unitary multipliers and a common change of basis are allowed.

**Proof.**
Put $w_{ij}=|U_{ij}|^2$. Each row sum and column sum is at most one. Assign to each directed edge $(i,j)$ with $w_{ij}>0$ a subset of $[0,4]$ of length $w_{ij}$, disjoint from those of all other edges sharing either index. To do this process the edges in any order. At each endpoint the total weight already assigned is at most $2-w_{ij}$, counting both incoming and outgoing edges. At least $2w_{ij}$ of the interval remains available. One can take finite unions of half-open intervals, including for loops.

A uniform point of $[0,4]$ thus selects a matching $\mathcal M$ with inclusion probabilities $w_{ij}/4$. For $\|Z\|_2=1$ we have

$$
 \langle Z,D_x^* U D_x\rangle
   =\mathbb E_{\mathcal M}\sum_{(i,j)\in\mathcal M}
          (4\overline Z_{ij}/\overline U_{ij})\bar\chi_i(x)\chi_j(x).
$$

Use Jensen's inequality for the centered variable, then [moments](#19_caps/3_subgaussian::lem::moments) on each matching. This bounds its variance by

$$
    4L_0\sum_{w_{ij}>0}(w_{ij}/4)
                            \frac{16|Z_{ij}|^2}{w_{ij}}\le16L_0.
$$

For independent products take successive conditional expectations of this scalar inner product as the factors are revealed in order. Conditional on earlier choices, each new difference is the centered inner product for one fresh diagonal conjugation of a contraction. Indeed the previous factors are fixed and averaging the remaining conjugates preserves contractivity. The differences are orthogonal in mean square, so their variances sum to at most $16mL_0$. Fixed diagonal factors can be absorbed in the contraction, and changing basis preserves the norms. $\blacksquare$
