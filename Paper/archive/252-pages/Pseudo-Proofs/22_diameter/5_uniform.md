---
namespace: 22_diameter/5_uniform
imports:
  - ../1_foundations/1_notation.md
  - ../5_diameter/1_bounds.md
  - 4_termination.md
---

# Uniform diameter

---

<a id="22_diameter/5_uniform::thm::main"></a>`thm::main` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Theorem (All nonabelian finite simple groups).**
There is an absolute constant $C>0$ such that for every nonabelian finite simple group $G$ and every generating set $S$ of $G$, writing $X=\lceil\log|G|\rceil$, one has

$$
                     \Delta(G,S)\le\Delta(G)\le X^{C\log\log X}.
$$

Equivalently, with the same absolute constant and for all such $G,S$,

$$
                     \log\Delta(G,S)\le C\log X\log\log X.
$$

Replacing the factor $\log\log X$ by $1$ would give Babai's conjecture.

**Proof.**
By the classification as stated in [Wilson](../references.md#references::ref::Wilson), the nonabelian finite simple groups consist of the alternating groups of degree at least five, the groups of Lie type and a finite remainder. The order is at least $60$, hence $X\ge5$ and $\log\log X\ge\log\log5>0$.

For $G=A_n$ we have $|G|=n!/2\ge2^{n-2}$, so $n\ll X$. By [alternating](../5_diameter/1_bounds.md#5_diameter/1_bounds::prop::alternating) this gives a bound by a fixed power of $X$.

For classical groups of sufficiently large natural dimension, [classical](4_termination.md#22_diameter/4_termination::thm::classical) gives the asserted estimate with a single absolute constant. By the description of the classical and exceptional families in [Wilson](../references.md#references::ref::Wilson), the remaining groups of Lie type have bounded Lie rank. The bound depends only on the absolute dimension threshold, so [bounded](../5_diameter/1_bounds.md#5_diameter/1_bounds::lem::bounded) gives another fixed power of $X$.

Increase $C$ to absorb these powers, their absolute constants and the finitely many remaining diameters. Finally the first inequality is the definition of [diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter). Taking logarithms gives the second form. Conversely, exponentiate and take the maximum over generating sets. $\blacksquare$
