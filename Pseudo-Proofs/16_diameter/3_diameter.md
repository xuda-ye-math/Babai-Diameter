---
namespace: 16_diameter/3_diameter
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../6_diameter/1_record.md
  - ../6_diameter/5_diameter.md
  - ../14_extremum/1_dimension.md
  - ../14_extremum/2_budget.md
  - ../14_extremum/3_models.md
  - ../15_descent/6_rescaling.md
  - ../15_descent/7_powers.md
  - 2_endpoint.md
---

# A uniform bound for finite simple groups

The polynomial estimate for alternating groups is the same external input as in the preliminary bound<sup>[diameter](../6_diameter/5_diameter.md#6_diameter/5_diameter::thm::diameter)</sup>. The gain in the exponent comes from the cost assigned to a change in order in [weight](../14_extremum/2_budget.md#14_extremum/2_budget::def::weight). The change of alphabet has a separate cost whose total is of smaller order.

---

<a id="16_diameter/3_diameter::thm::main"></a>`thm::main` << [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Theorem (Uniform diameter bound).**
Assume the polynomial diameter bound for alternating groups. For every nonabelian finite simple group $G$ and every generating set $S$, with $X=\lceil\log|G|\rceil$,

$$
         \boxed{\displaystyle
                 \Delta(G,S)\le X^{O(\log X/\log\log X)}.}
$$

The implied constant is independent of $G$ and $S$.

**Proof.**
Keep $X$ as a common upper bound for log orders. By [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections) all small factors have polynomial diameter in $X$. Take its fixed exponent for taking sections and fix the model and length exponents in [scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales). Choose $c$ sufficiently small for [small_range](../15_descent/6_rescaling.md#15_descent/6_rescaling::prop::small_range), then $a$ sufficiently large for the comparisons at these fixed exponents. The constants controlling the batch losses in that proposition are independent of $a,c$.

For all sufficiently large $X$ and every large group $T$ of log order at most $X$, every symmetric generating set $J$ containing $1$ satisfies

$$
                  D_0(J)\le\exp F(\log|T|,\log|J|).
$$

Otherwise choose a sequence as in [counterexample](../14_extremum/2_budget.md#14_extremum/2_budget::as::counterexample). Along an infinite subsequence either $k\le\lambda^{110}$, excluded by [small_range](../15_descent/6_rescaling.md#15_descent/6_rescaling::prop::small_range), or $k>\lambda^{110}$. In the second case [entry](../15_descent/7_powers.md#15_descent/7_powers::prop::entry) produces a terminal pair, contradicting [impossible](2_endpoint.md#16_diameter/2_endpoint::prop::impossible).

For $K=\log X$ and $\lambda=\log K$ the uniform upper bound in [weight](../14_extremum/2_budget.md#14_extremum/2_budget::def::weight) gives

$$
          \log D_0(J)\le 2aK^2/\lambda+O(K^{1.9899})
                           =O(K^2/\lambda).
$$

By [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison), $\Delta(T,J)\le 200 X D_0(J)$, adding only $O(K)$ to the log bound. Together with the small factors this applies to $G$ at $X=\lceil\log|G|\rceil$. Adjoining inverses and the identity leaves the diameter unchanged. Enlarge the constant for bounded $X$, since $X\ge5$ for nonabelian finite simple groups. $\blacksquare$
