---
namespace: 9_commuting/10_exclusion
imports:
  - ../1_foundations/1_notation.md
  - ../7_local/3_chains.md
  - 1_diagonal.md
  - 2_stability.md
  - 8_samples.md
  - 9_reset.md
---

# Excluding short commuting sets

The scale $X$ controls the order of the simple subgroup and the radii for centralizer tests. A smaller parameter $k$ controls the dimension of the model and the radii for counting. The balls on the ambient group can be images of balls under a quotient map.

---

<a id="9_commuting/10_exclusion::def::chain_bound"></a>`def::chain_bound` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Definition (Length bound for short tests).**
For increasing balls $C_t$ in a group $T$, say that the centralizer chains at radius $X^4$ have length $O(k)$ if there is an integer $n_0\ge1$ of size $O(k)$ for which there are no $x_1,\ldots,x_{n_0},y_1,\ldots,y_{n_0}\in C_{X^4}$ with

$$
        [x_j,y_i]=1\quad(j<i),\qquad [x_i,y_i]\ne1
                    \quad(1\le i\le n_0).
$$

---

<a id="9_commuting/10_exclusion::lem::longer_model"></a>`lem::longer_model` << [def::chain_bound](#9_commuting/10_exclusion::def::chain_bound), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Lemma (A sufficient model for short tests).**
Let $k\to\infty$ with $k\le\log X$. Suppose a local unitary model $\pi'$ of dimension $d'$ on $C_{X^5}$ has error at most $X^{-100}$, $\log(2d')=O(k)$ and, for a fixed $0<\gamma<1$,

$$
             \operatorname{Re}\operatorname{tr}\pi'(w)
                   \le(1-\gamma)d'\qquad(1\ne w\in C_{X^5}).
$$

Then the centralizer chains at radius $X^4$ have length $O(k)$.

**Proof.**
Apply [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) with both radii $X^4$. Its integer threshold $m_0=\lceil 10^4\gamma^{-2}\log(2d')\rceil$ is $O(k)$, so $10(1+m_0)X^4\le X^5$ for large $X$. Also $100X^{-100}\le\gamma$. Take $n_0=m_0$. $\blacksquare$

---

<a id="9_commuting/10_exclusion::thm::short_commuting"></a>`thm::short_commuting` << [def::chain_bound](#9_commuting/10_exclusion::def::chain_bound), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Theorem (Short commuting sets in an extension of a simple group).**
Let $T$ be a nonabelian finite simple normal subgroup of $L$, with $\log |T|\le X$ for an integer $X$. Let $(W_t)$ be increasing balls in $L$ such that $W_1$ contains a symmetric generating set $S$ of $L$ containing $1$. Put $C_t=T\cap W_t$. Assume $k\to\infty$, $k\le\log X$, and, for fixed $C>0$,

$$
      f\ge\exp(k^{0.41}),\qquad
      \log |C_{\exp(k^{0.359})}|\le C f,\qquad
      \log [L:T]=o(f/k^{0.07}).
$$

Suppose that the centralizer chains at radius $X^4$ have length $O(k)$. On $C_X$ suppose there is a local unitary model $\pi$ of error at most $X^{-100}$ with

$$
  d\le\min(e^{3k},f\exp(k^{0.013})),\qquad
  \operatorname{Re}\operatorname{tr}\pi(w)\le(1-\alpha)d
                \qquad(1\ne w\in C_X)
$$

for fixed $\alpha>0$. Then for all sufficiently large $k$, every nonempty pairwise commuting set $A$ satisfies

$$
           A\subseteq W_{\exp(k^{0.34})}
             \quad\Longrightarrow\quad
                         \log |A|< f/k^{0.07}.
$$

For $A\subseteq T$ the assumption on $[L:T]$ can be omitted. The model verifying the chain bound by [longer_model](#9_commuting/10_exclusion::lem::longer_model) may be different from $\pi$.

**Proof.**
Decrease $\alpha$ to at most one if necessary. Suppose the conclusion fails along a sequence. Choose a largest portion of $A$ in one coset of $T$, and left multiply it by the inverse of one of its members. For $A\subseteq T$ we may simply take $A$ itself. Since the elements of $A$ commute, the resulting set $A_0$ is still pairwise commuting. We obtain

$$
              A_0\subseteq C_{2\exp(k^{0.34})},\qquad
              M=\log |A_0|\ge f/(2k^{0.07}).
$$

Set $D=e^k$ as in [scales](2_stability.md#9_commuting/2_stability::def::scales). All products and differences of two elements of $A_0$ are in $C_X$. The error obeys $X^{-100}\le D^{-100}$ and $d\le D^3$. By [packing](1_diagonal.md#9_commuting/1_diagonal::cor::packing), $M\ll_\alpha d$. In particular $d\ge\exp(k^{0.39})$ for large $k$.

Take $v=k^6$, $m=f/k^{0.210}$ and $R_{\rm av}=\exp(k^{0.352})$. Consider the consecutive radii

$$
       a_j=2\exp(k^{0.34})(2v)^j
                     \qquad(0\le j\le\lceil k^{0.315}\rceil).
$$

For every such $j$,

$$
  \log(a_jR_{\rm av}^2)
     \le\log 2+k^{0.34}+O(k^{0.315}\log k)+2k^{0.352}
               < k^{0.359}.
$$

Since $\log|C_{a_j}|$ is nondecreasing and at most $Cf$, some adjacent pair has increment at most $Cf/k^{0.315}=o(m)$. Write $a$ for the smaller radius of this pair. Then $V_t=C_{at}$ contains $A_0$ at $t=1$ and satisfies all the assumptions of [window](2_stability.md#9_commuting/2_stability::as::window) by restricting $\pi$, since $aR_{\rm av}^2\le\exp(k^{0.359})<X$.

Use [selection](8_samples.md#9_commuting/8_samples::lem::selection) to get the required input sample and columns. All the assumptions of [extension](9_reset.md#9_commuting/9_reset::as::extension) now hold, using $a$ as the rescaling radius there and the given bound on centralizer chains. The resulting data are impossible by [contradiction](9_reset.md#9_commuting/9_reset::prop::contradiction). $\blacksquare$

---

<a id="9_commuting/10_exclusion::cor::coordinate"></a>`cor::coordinate` << [def::chain_bound](#9_commuting/10_exclusion::def::chain_bound), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Corollary (Changing the logarithmic scale in one coordinate).**
Keep the group, balls, model on $C_X$ of error at most $X^{-100}$, trace gap and chain assumptions of [short_commuting](#9_commuting/10_exclusion::thm::short_commuting), with $k\to\infty$ and $k\le\log X$. For a coordinate with log size $b>0$ assume

$$
 \begin{gathered}
  k_b=\min(k,\log b)\sim k,\qquad
  \log[L:T]=o(b/k^{0.07}),\qquad
  \log |C_{\exp(k^{0.359})}|\le Cb,\\
  d\le e^{2k},\qquad \log(d/b)\le 2 k^{0.012}.
 \end{gathered}
$$

Then every nonempty commuting set in $W_{\exp(k^{0.339})}$ has log size at most $(1+o(1))b/k^{0.07}$.

**Proof.**
Use [short_commuting](#9_commuting/10_exclusion::thm::short_commuting) with $f=b$ and parameter $k_b$. Indeed $b\ge e^{k_b}$, $2k\le3k_b$ and $2k^{0.012}\le k_b^{0.013}$ for large $k$. The chain bound remains $O(k_b)$ and the required volume radius only decreases. The asserted sample radius is allowed since $k^{0.339}\le k_b^{0.34}$ eventually, and $k_b^{0.07}\sim k^{0.07}$. $\blacksquare$
