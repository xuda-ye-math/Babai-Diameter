---
namespace: 31_models/3_reduced
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../7_local/2_trace.md
  - ../7_local/4_balls.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - 1_data.md
  - 2_trace.md
---

# Models on smaller powers of the original alphabet

The volume test in the automorphism group will provide an inner generating set. Its model at the smaller parameter supplies separation. For a simultaneous test we can first allow a word long enough for the natural representation, then shorten the word using the original model.

---

<a id="31_models/3_reduced::thm::reduced_model"></a>`thm::reduced_model` << [31_models/1_data::as::entry](1_data.md#31_models/1_data::as::entry), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data)

**Theorem (A separated model at a reduced parameter).**
Take an integer $P_s\ge2$ such that

$$
  \log P_s=o(K),\qquad k+L=o(\log P_s),\qquad
                  K(1+k/L)=o((\log P_s)^2).
$$

For every fixed integer $a\ge2000$ there is a fixed integer $C>a$ with the following property, also valid for any larger fixed $C$. Assume $0\le u=o(k)$ and

$$
     \log|\Omega^{P_s^C}|\le f\exp u,\qquad
                         C^*_{P_s}\setminus\{1\}\ne\varnothing .
$$

Then $J=C^*_{P_s^{a+2}}$ generates $T$ and $\log|J^{P_s^a}|\le P_s$. There is a local unitary model on $J^{P_s^a}$ of error at most $P_s^{-a}$ and absolute trace gap $10^{-36}/4$ with

$$
       f\le d\le P_s^3,\qquad \log(2+d/f)\le u+O(1).
$$

On every nonidentity element the model is at distance at least $5\cdot10^{-5}$ in operator norm from every unit scalar.

**Proof.**

1. **The inner alphabet.**
   We have $f\exp u=P_s^{o(1)}$ since $\log f\le k+O(L)$. Take $1\ne z\in C^*_{P_s}$. By [original](1_data.md#31_models/1_data::lem::original), its normal closure in $L_{\rm ext}$ is $T$. Indeed this closure lies in the simple normal subgroup $T$ and is normal there. Apply part 2 of [short_closure](../7_local/4_balls.md#7_local/4_balls::lem::short_closure) in the word balls of $\Omega$, with generating set $\Omega$, initial set $\{z\}$ and $2P_s$ conjugation steps. The required volume bound follows from

   $$
       \log|\Omega^{2P_s(P_s+4P_s)}|\le f\exp u<2P_s\log2
   $$

   for $C\ge3$. All the resulting conjugates lie in $J$. Hence $J$ generates $T$, and it is symmetric and contains $1$.

   Every $J$-letter has $J_{\rm old}$-length at most $P_s^{a+2}\le X$ eventually, by [original](1_data.md#31_models/1_data::lem::original). In the definition of the [inverse_gap](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::inverse_gap) for $J$, use a unit vector minimizing the maximum for $J_{\rm old}$. Telescoping a product gives

   $$
        D_J\ge D_{J_{\rm old}}/X\ge D X^{-R_0-5}.
   $$

2. **The smaller model.**
   Put $s=P_s^a$, $N=P_s^{a+1}$, $k_*=10^{12}$ and

   $$
       a_0=a+10k_*(a+1),\qquad R'=s N^{10k_*}=P_s^{a_0}.
   $$

   Write $V'_v=J^{\lfloor v\rfloor}$ for word balls. Apply [local](../25_comparison/2_windows.md#25_comparison/2_windows::lem::local) to $(T,J)$ at $P_s$ with exponents $a_0$ and $1000(a+1)$. The order and dimension condition needed for [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) holds by [original](1_data.md#31_models/1_data::lem::original), and step 1 gives the required displacement bound with fixed exponent $R_0+5$. The larger power $c>a_0$ in the model estimate can be fixed before choosing $C$. Choose $C\ge c+a+2$.

   For $1\le v\le P_s^c$ the inclusion $V'_v\subseteq\Omega^{P_s^C}$ gives $\log|V'_v|\le f\exp u\le P_s$. In particular this holds at $s$ and $R'$. Thus on $V'_{R'}$ we have a model $\pi$ of error at most $N^{-1000}$ with the required distance from unit scalars and dimension

   $$
          d_0\ll 1+\frac{f\exp u}{\log P_s}=o(N^3).
   $$

3. **Locating the short tests.**
   On the original alphabet take the model of [original](1_data.md#31_models/1_data::lem::original) at exponent $A=4k_*+20$, with dimension $d_b$. Since $n_T\le X$, $R'=X^{o(1)}$ and $J\subseteq J_{\rm old}^X$, its restriction to $V'_{20(R'+n_T^{4k_*})}$ is available. We have

   $$
      \log(2d_b)\le k+O_A(L)=o(\log P_s),\qquad
      d_b^{2k_*}=o(P_s),\qquad X^{-2000}d_b^{2k_*}=o(1).
   $$

   Let $x_1,\ldots,x_{k_*},z'\in V'_{R'}\setminus\{1\}$. By [simultaneous](../1_foundations/3_classical.md#1_foundations/3_classical::lem::simultaneous) with alphabet $J$, some word of length at most $n_T^{4k_*}$ makes at least $k_*/3$ tests $[x_i,(z')^g]\ne1$ succeed. Take the list of successful positions, of size $m\le k_*$. Apply [shorten](2_trace.md#31_models/2_trace::lem::shorten) with the restricted original model, whose real trace gap is at least $10^{-36}/4$. We may take constants uniform over these finitely many $m$. This gives a word of $J$-length $O(d_b^{2k_*})\le P_s$ retaining all those successes. Only this last word is needed in the smaller model.

4. **Combining the estimates.**
   We have verified [local_tests](2_trace.md#31_models/2_trace::as::local_tests) for $V'_v$, $s,N$ and $\pi$. In particular $V'_s$ contains the nonidentity element $z$ and $P_s\le N$. By [local_trace](2_trace.md#31_models/2_trace::lem::local_trace) we obtain the stated separation and gap on $V'_s$, with error at most $10N^{-1000}\le P_s^{-a}$ and dimension $d_1\le3d_0$.

   Take $\lceil f/d_1\rceil$ copies in direct sum. This preserves the bounds and gives $f\le d\le f+d_1$. Since $f\to\infty$, $u\ge0$ and $f\exp u=P_s^{o(1)}$, we have $d\ll f\exp u\le P_s^{o(1)}$. This proves both dimension bounds. $\blacksquare$

---

<a id="31_models/3_reduced::cor::ranges"></a>`cor::ranges` << [31_models/1_data::as::entry](1_data.md#31_models/1_data::as::entry), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Corollary (Two ranges for the reduced parameter).**
In [reduced_model](#31_models/3_reduced::thm::reduced_model) the scale conditions and $0\le u=o(k)$ hold in both cases below. Retain the hypotheses on volume and the existence of a nonidentity element.

1. For $K^{.5+100t}<k\le K^{.75+400t}$ take

   $$
         P_s=\lceil\exp K^{.75+410t}\rceil,\qquad
         u=K^{.25-65t}.
   $$

   The group in [preliminary](1_data.md#31_models/1_data::lem::preliminary) has derived length $o(\log P_s)$.

2. For $.75+400t\le\eta<1-250t$ and $K^\eta<k\le K^{\eta+t}$ take

   $$
         P_s=\lceil\exp K^{\eta+2t}\rceil,\qquad
         u=K^{\eta+2t+\delta-1+100t}.
   $$

**Proof.**

1. **Middle range.**
   We have $\log P_s\sim K^{.75+410t}=o(K)$, while $k+L=O(K^{.75+400t})$ and $u/k\le K^{-.25-165t}$. Using $\delta=.5-500t$,

   $$
       K(1+k/L)\ll K^{1.25+898t}=o(K^{1.50+820t}).
   $$

   The exponent $\delta+2.1t$ in the preliminary derived length bound is less than $.75+410t$.

2. **Larger volumes.**
   Now $\log P_s\sim K^{\eta+2t}\le K^{1-248t}$ and $k+L=O(K^{\eta+t})$. We have $u/k\le K^{-.5-398t}$. Also

   $$
      \frac{K(1+k/L)}{K^{2\eta+4t}}
        \ll K^{.5-\eta+495t}\le K^{-.25+95t}=o(1).
   $$

   All comparisons are uniform in the indicated range of $\eta$. $\blacksquare$
