---
namespace: 6_diameter/1_record
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
---

# The reduction to large classical groups

---

<a id="6_diameter/1_record::prop::alternating"></a>`prop::alternating` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Proposition (Thomas and Eberhard).**
There exists an absolute constant $c$ such that for every $n\ge5$,

$$
                       \Delta(A_n)\le n^c.
$$

**Proof.**
The formalized theorem of [ThomasEberhard](../references.md#references::ref::ThomasEberhard) gives a constant $C_0$ independent of $n$ and of the generating set. It writes each element as a word of length at most $C_0 n^{18}$ using the given generators and their inverses. Taking the maximum and choosing $c=18+\log(1+C_0)/\log 5$ proves the assertion. $\blacksquare$

---

<a id="6_diameter/1_record::def::large"></a>`def::large` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Definition (Large factors).**
At the ambient bound $X$ call a nonabelian simple group $T$ large if it is nonalternating classical of sufficiently large natural dimension and

$$
                      \log|T|>C_* (\log X)^2 .
$$

Use $C_*$ from [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) and an absolute dimension cutoff large enough for the classical group estimates. All other nonabelian simple groups are called small.

---

<a id="6_diameter/1_record::lem::power"></a>`lem::power` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (A bound for small quotients).**
For any nonabelian finite simple group $T$,

$$
                   \log\Delta(T)\ll(\log|T|)^{.35}.
$$

**Proof.**
Apply the absolute diameter theorem of [Eberhard](../references.md#references::ref::Eberhard) to a symmetric generating set. Its bound on the log diameter of the Cayley graph is

$$
 \left(\frac{\log |T|}{c}\right)^{1/\eta},\qquad
 c>0,\quad \eta=1+\frac{3000000}{1578000}.
$$

The constant is absolute and $1/\eta=1578000/4578000<.35$. Take the maximum over generating sets. $\blacksquare$

---

<a id="6_diameter/1_record::lem::small"></a>`lem::small` << [def::large](#6_diameter/1_record::def::large), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Polynomial lengths for sections).**
There is an absolute integer $C_{\rm soc}\ge10^4$ such that for every sufficiently large $X$ the following groups have diameter at most $X^{C_{\rm soc}/100}$ for arbitrary generating sets.

1. Products of small simple factors of total log order at most $X$.
2. Transitive permutation groups of degree at most $X$.

**Proof.**

1. **Products.** For a factor of log order $b\le C_*(\log X)^2$, [power](#6_diameter/1_record::lem::power) gives log diameter $O((\log X)^{.70})$. Beyond this threshold a small factor is alternating, of bounded Lie rank or in a finite list by [Wilson](../references.md#references::ref::Wilson). Use [alternating](#6_diameter/1_record::prop::alternating) for the first case and the fixed rank theorem of [PyberSzabo](../references.md#references::ref::PyberSzabo) for the second. In both cases the diameter is polynomial in $X$ since the alternating degree is $O(X)$ and the rank cutoff is fixed. The direct product estimate in [EMST](../references.md#references::ref::EMST) multiplies the maximum diameter by at most $O(j^3r)$ for $j$ factors of rank at most $r$, counting alternating degree as rank. Both parameters are $O(X)$. The empty product is trivial.
2. **Transitive actions.** For degree $m\ge2$ the transitive group estimate in [EMST](../references.md#references::ref::EMST) gives diameter $O(m^{32+7\theta})$. Here $\theta$ is the maximum of $1$ and the ratios $\log\Delta(T)/\log\mu(T)$ over nonabelian composition factors, where $\mu$ is the least faithful permutation degree. For $T=A_j$ the order inequality $j!/2>(j-1)!$ gives $\mu(T)=j$, so the ratio is bounded. Otherwise the permutation representation and [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) give $\log|T|\ll\log^2\mu(T)$, and [power](#6_diameter/1_record::lem::power) again bounds the ratio. Include degree one and choose the common exponent large enough. $\blacksquare$
