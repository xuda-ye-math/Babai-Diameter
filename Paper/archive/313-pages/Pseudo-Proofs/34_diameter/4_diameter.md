---
namespace: 34_diameter/4_diameter
imports:
  - 3_reverse.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../6_diameter/1_record.md
  - ../25_comparison/1_weight.md
---

# The diameter bound

We return to the actual log order of the group. Both terms in the potential fit the exponent $3/2$.

---

<a id="34_diameter/4_diameter::thm::main"></a>`thm::main` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Theorem (Uniform diameter bound).**
Let $G$ be a nonabelian finite simple group and $S$ any generating set of $G$. Put $X=\lceil\log|G|\rceil$. Then

$$
                    \Delta(G,S)\le X^{O((\log X)^{1/2})}.
$$

Equivalently, there is an absolute constant $C$ such that

$$
                    \log\Delta(G,S)\le C(\log X)^{3/2}.
$$

Replacing the exponent $3/2$ in the second inequality by $1$ gives $\Delta(G,S)\le X^C$, the bound conjectured by Babai.

**Proof.**
Adjoin the identity and inverses to $S$ without changing the diameter. Apply [scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales) with $Z=X$, so that the internal parameter and its logarithm are

$$
 \begin{gathered}
 B_0=\log X,\qquad \ell=1+\log(1+B_0),\\
 X_{\rm int}=\lceil\exp(B_0\ell)\rceil,\qquad K=\log X_{\rm int}.
 \end{gathered}
$$

If $G$ is small at $X_{\rm int}$, [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small) applied to a single factor gives $\log\Delta(G,S)\ll K$. This includes the known polynomial bound for [alternating](../6_diameter/1_record.md#6_diameter/1_record::prop::alternating) groups.

For all sufficiently large $X$, every large group in the indicated range and every such generating set have $\log D_S\le\Phi(G,h(S))$. Indeed, if this failed for arbitrarily large $Z$, choosing a maximizing pair for each such $Z$ would give the [extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal) sequence ruled out by [impossible](3_reverse.md#34_diameter/3_reverse::prop::impossible).

By [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) and [weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight),

$$
 \begin{aligned}
 \log\Delta(G,S)&\le\log(200 X_{\rm int})+\Phi(G,h(S))\\
                &\ll K+Kv\ell+K^2/L\\
                &\ll B_0^{3/2}.
 \end{aligned}
$$

All constants are absolute. Enlarge $C$ over the finitely many smaller orders. Exponentiating and using $(\log X)^{3/2}=(\log X)(\log X)^{1/2}$ gives the first form, and taking logarithms gives the converse. $\blacksquare$
