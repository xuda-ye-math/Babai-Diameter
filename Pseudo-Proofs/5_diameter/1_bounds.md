---
namespace: 5_diameter/1_bounds
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
---

# Diameter estimates used as inputs

The estimates below hold uniformly in the generating set. In particular the generating set of a direct product may couple all its factors.

---

<a id="5_diameter/1_bounds::prop::alternating"></a>`prop::alternating` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Proposition (Thomas and Eberhard).**
For an absolute $c$ and all $n\ge5$,

$$
 \Delta(A_n)\le n^c .
$$

**Proof.**
The result of [ThomasEberhard](../references.md#references::ref::ThomasEberhard) at the cited revision gives words of length at most $C_0 n^{18}$ in any generators and their inverses. We may take $c=18+\log(1+C_0)/\log5$. $\blacksquare$

---

<a id="5_diameter/1_bounds::lem::power"></a>`lem::power` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (A power saving in the logarithm).**
For every nonabelian finite simple group $T$,

$$
 \log\Delta(T)\ll(\log |T|)^{.35}.
$$

**Proof.**
Apply the absolute diameter theorem of [Eberhard](../references.md#references::ref::Eberhard) to a symmetric generating set. At the fixed revision the log diameter is at most $(\log |T|/c)^{1/\alpha}$ for an absolute $c>0$, where

$$
 \alpha=1+\frac{3000000}{1578000},\qquad
 \frac1\alpha=\frac{1578000}{4578000}<.35 .
$$

Take the maximum over generating sets. $\blacksquare$

---

<a id="5_diameter/1_bounds::lem::bounded"></a>`lem::bounded` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (Fixed Lie rank).**
Given a fixed upper bound on Lie rank, all finite simple groups $T$ of Lie type in that range satisfy $\Delta(T)\le C(\log |T|)^C$ for a constant depending only on the bound.

**Proof.**
This is the diameter conclusion of [PyberSzabo](../references.md#references::ref::PyberSzabo) for bounded rank. All the field sizes are allowed. $\blacksquare$

---

<a id="5_diameter/1_bounds::lem::product"></a>`lem::product` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (Direct products).**
If $E=\prod_{i=1}^l T_i$ is a nonempty product of nonabelian finite simple groups, put $r=\max_i r(T_i)$, counting the alternating degree as rank, taking untwisted Lie rank for groups of Lie type and rank one for the finite remainder. Then

$$
 \Delta(E)\ll l^3 r\max_i\Delta(T_i),\qquad
 r\ll\max_i\log |T_i| .
$$

**Proof.**
The first estimate is the direct product bound in [EMST](../references.md#references::ref::EMST). It includes repeated isomorphism types. The second follows from the order formulas in [Wilson](../references.md#references::ref::Wilson), and from $|A_n|=n!/2$ in the alternating case. Any differences between the rank conventions on the finite overlaps change only the constant. $\blacksquare$

---

<a id="5_diameter/1_bounds::lem::transitive"></a>`lem::transitive` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (Transitive permutation groups).**
There is an absolute $C$ such that $\Delta(F)\le n^C$ for every transitive $F\le\operatorname{Sym}(n)$.

**Proof.**
The conclusion is immediate in degree one. In degree at least two use the transitive bound from [EMST](../references.md#references::ref::EMST), which gives $\Delta(F)\ll n^{32+7\theta}$, with

$$
 \theta=\max\left(\{1\}\cup
 \left\{\frac{\log\Delta(T)}{\log\mu(T)}:
          T\text{ a nonabelian composition factor of } F\right\}\right).
$$

Here $\mu(T)$ is the smallest degree of a faithful permutation action. For $T=A_j$ this is $j$, since $j!/2>(j-1)!$, so [alternating](#5_diameter/1_bounds::prop::alternating) bounds the ratio. Otherwise the permutation representation and [degree](../1_foundations/3_classical.md#1_foundations/3_classical::lem::degree) give $\log|T|\ll\log^2(2\mu(T))$. Thus [power](#5_diameter/1_bounds::lem::power) gives $\log\Delta(T)\ll\log^{.70}(2\mu(T))$, again bounding the ratio. Enlarging $C$ absorbs the absolute constant for all $n\ge2$. $\blacksquare$
