---
namespace: 34_diameter/4_diameter
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - 3_reverse.md
  - ../6_diameter/1_record.md
  - ../14_extremum/1_dimension.md
  - ../25_comparison/1_weight.md
---

# The diameter bound

We now use $X$ for the actual log order rounded up. In the proof we distinguish this parameter from the larger one used in the local estimates.

---

<a id="34_diameter/4_diameter::thm::main"></a>`thm::main` << [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Theorem (Uniform diameter bound).**
Assume the polynomial diameter bound for alternating groups. For every nonabelian finite simple group $G$ and every generating set $S$, with $X=\lceil\log |G|\rceil$,

$$
           \boxed{\displaystyle
              \Delta(G,S)\le X^{(\log X)^{1/2+o(1)}}.}
$$

More precisely, for every $\varepsilon>0$ there is $C_\varepsilon$ independent of $G,S$ such that

$$
              \log\Delta(G,S)\le C_\varepsilon(\log X)^{3/2+\varepsilon}.
$$

**Proof.**
Replace $S$ by its symmetric closure including the identity. Fix $0<t\le10^{-6}$ and use [scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales) with $Z_b=X$ and internal parameter

$$
      X_{\rm int}=\lceil X^{1+\log(1+\log X)}\rceil,\qquad
             K=\log X_{\rm int}.
$$

The small groups at this internal parameter have diameter at most a fixed power of $X_{\rm int}$ by [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections). For every sufficiently large $X$, all large groups of log order at most $X$ satisfy the bound of [weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight) on the inverse displacement constant of every symmetric generating set containing the identity. Indeed any failure for arbitrarily large $X$ gives the sequence in [extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), excluded by [impossible](3_reverse.md#34_diameter/3_reverse::prop::impossible).

Thus [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) gives, uniformly for both classes,

$$
 \begin{aligned}
    \log\Delta(G,S)
        &\ll_t K^{2-\delta}\\
        &\ll_t\big((\log X)(1+\log(1+\log X))\big)^{3/2+500t}.
 \end{aligned}
$$

Take $t\le\min(10^{-6},\varepsilon/1000)$ before letting $X$ tend to infinity. The power of $1+\log(1+\log X)$ is $o((\log X)^{\varepsilon/2})$. Enlarging $C_\varepsilon$ for bounded orders gives the second assertion. Applying it for every fixed $\varepsilon>0$ to the supremum over the groups and generators at each $X$ gives the uniform $o(1)$ in the first assertion. $\blacksquare$
