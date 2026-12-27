---
namespace: 6_diameter/1_record
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
---

# The reduction to large classical groups

---

<a id="6_diameter/1_record::as::alternating"></a>`as::alternating` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Assumption (Alternating groups).**
There is an absolute $c$ with $\Delta(A_n)\le n^c$ for $n\ge5$. This is the conclusion stated in [ThomasEberhard](../references.md#references::ref::ThomasEberhard) and [BHK](../references.md#references::ref::BHK). We keep this external input explicit throughout the reduction.

---

<a id="6_diameter/1_record::def::large"></a>`def::large` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Definition (Large factors).**
At the ambient bound $X$ call a nonabelian simple group $T$ large if it is nonalternating classical of sufficiently large natural dimension and

$$
                      \log|T|>C_* (\log X)^2 .
$$

Use $C_*$ from [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) and an absolute dimension cutoff large enough for the classical group estimates. All other nonabelian simple groups are called small.

---

<a id="6_diameter/1_record::as::record"></a>`as::record` << [as::alternating](#6_diameter/1_record::as::alternating), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Assumption (Unbounded records).**
Assume the alternating bound. For integers $X\ge5$ put

$$
 M_X=\max_{\log|T|\le X}\frac{\log\Delta(T)}{(\log\lceil\log|T|\rceil)^2},
$$

where $T$ ranges over nonabelian finite simple groups. Suppose $M_X$ is unbounded and take integers $X\ge6$ tending to infinity at which it strictly increases. The maximum involves finitely many values, and every maximizer has $\lceil\log|T|\rceil=X$. Set

$$
                  u=(\log X)\min\{(\log X)^2,M_X^{3/4}\},\qquad Q=e^u .
$$

Thus $\log X=o(u)$, $u\le (\log X)^3$ and $u\log X=o(M_X (\log X)^2)$. Keep $X,u,Q$ unchanged across all groups at a given record.

---

<a id="6_diameter/1_record::lem::small"></a>`lem::small` << [as::record](#6_diameter/1_record::as::record), [def::large](#6_diameter/1_record::def::large)

**Lemma (Uniform bounds at a record).**
The diameter is at most $Q^{o(1)}$ for every generating set in either family.

1. Direct products of small factors of total logarithmic order at most $X$.
2. Transitive permutation groups of degree at most $X$.

**Proof.**

1. **Direct products.** For each fixed $C$ and each nonabelian simple $T$ with $b=\log|T|\le C(\log X)^2$ we claim

   $$
                    \frac{\log\Delta(T)}{\sqrt b}=o(u/\log X).
   $$

   The trivial bound $\log\Delta(T)\le b$ gives $O(\log X)$ for this ratio. For large $X$ we have $b\le X$. Using the trivial bound once and the record bound twice gives

   $$
     \left(\frac{\log\Delta(T)}{\sqrt b}\right)^3
     \le M_X^2\frac{(\log\lceil b\rceil)^4}{\sqrt b}\ll M_X^2.
   $$

   Thus the ratio is $O(\min\{\log X,M_X^{2/3}\})=o(u/\log X)$ since both $X$ and $M_X$ tend to infinity.

   Every small factor with $b\le X$ now has log diameter $o(u)$. For $b>C_*(\log X)^2$ use the classification in [Wilson](../references.md#references::ref::Wilson), the alternating input and the fixed-rank bound in [PyberSzabo](../references.md#references::ref::PyberSzabo). The degree of an alternating group of order at most $e^X$ is $O(X)$. For a product of $j$ factors of maximum rank $r$, the direct product theorem in [EMST](../references.md#references::ref::EMST) bounds its diameter by $O(j^3r)$ times the largest factor diameter. Since $j,r=O(X)$, this costs $Q^{o(1)}$, proving the first assertion.

2. **Transitive groups.** For a transitive group of degree $2\le n\le X$, [EMST](../references.md#references::ref::EMST) gives diameter $\ll n^{32+7\theta}$ with a uniform implied constant. Here $\theta$ is the maximum of $1$ and the ratios

   $$
                      \frac{\log\Delta(T)}{\log\mu(T)}
   $$

   over nonabelian composition factors, where $\mu(T)$ is the smallest faithful permutation degree. Each $\mu(T)\le n$ by the same reference. For $T=A_m$, $\mu(T)=m$ by the order bound $m!/2>(m-1)!$, so the ratio is bounded.

   For a nonalternating factor put $b=\log|T|$. Its permutation representation and [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) give $b\ll\log^2\mu(T)\ll (\log X)^2$. Part 1 now gives a ratio $o(u/\log X)$. Hence $(1+\theta)\log n=o(u)$. The group of degree one is trivial. $\blacksquare$
