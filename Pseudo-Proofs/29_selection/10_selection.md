---
namespace: 29_selection/10_selection
imports:
  - 1_data.md
  - 6_local.md
  - 7_columns.md
  - 9_probe.md
  - 8_visible.md
  - 5_concentration.md
  - ../9_commuting/1_diagonal.md
---

# The selection theorem

The tensor and the commuting family depend on the same choice of visible subspaces. We select the tensor again after each enlargement. The rank increase bounds the number of such choices independently of the size parameter.

---

<a id="29_selection/10_selection::thm::selection"></a>`thm::selection` << [29_selection/1_data::def::selection_data](1_data.md#29_selection/1_data::def::selection_data), [29_selection/1_data::def::selected](1_data.md#29_selection/1_data::def::selected)

**Theorem (Selection in a local model).**
Under the hypotheses of [selection_data](1_data.md#29_selection/1_data::def::selection_data), for all sufficiently large $P$ there are selected data as in [selected](1_data.md#29_selection/1_data::def::selected). In particular one has a common pair of spectral projections $R,E_{\rm hi}$ for the restrictions of arbitrary sets and for the commuting family with its centralizer tests.

**Proof.**

1. **Constants and initial alphabet.** Take $S_0,C_d$ from [local_length](6_local.md#29_selection/6_local::lem::local_length) and use [local_scale](6_local.md#29_selection/6_local::def::local_scale). Fix $C_A$ as required in [central_case](7_columns.md#29_selection/7_columns::prop::central_case) and then fix the constants $C_0,C_1,C_p$ of that proposition and [probe](9_probe.md#29_selection/9_probe::lem::probe). Take a fixed $C_2\ge1$ bounding the losses in [align_or_enlarge](8_visible.md#29_selection/8_visible::lem::align_or_enlarge) and [tests](8_visible.md#29_selection/8_visible::lem::tests) in units of $a_0W$ for sufficiently large $P$. The constants are independent of the choice of fixed $c>0$ in $a_0=cb/W$. Choose $c$ so that

   $$
                     (4 C_2+2 C_0+1)c < 8^{-j_*-2}.
   $$

   Take $C_s=10+C_1+C_p$ with $C_1,C_p\ge1$. All uses of [concentrate](5_concentration.md#29_selection/5_concentration::lem::concentrate) will be with this $C_s$.

   At stage $j$, starting at $j=0$, use a local alphabet $\mathcal A_j$ with

   $$
      \mathcal A_j\subseteq\langle S_0\rangle,\qquad
      h(\mathcal A_j)\ge 8^{-j-1} b.
   $$

   Each letter is a $Y_{\rm in}$-word of length $\exp(O(W))$. Use mutually orthogonal projections $\Pi_l$ of ranks at most $R_g^2$ and sum $\Pi$ such that $\pi(x)$ for $x\in\mathcal A_j$ has a preserving unitary approximation with error at most $Z^{-1000}$, where $Z=P^{\beta_j}$. Initially take $\mathcal A_0=S_0$ and no projections.

2. **Choosing the tensor.** Suppose $j<j_*$. Apply [concentrate](5_concentration.md#29_selection/5_concentration::lem::concentrate) to $\mathcal A_j$ with the current projections. Its hypotheses hold since $R_g^2\le e^{7W}$, $\mathcal A_j\subseteq V_\rho$ and $h(\mathcal A_j)\ge 8^{-j_*}f/J$. Take the spectral data there and let $S$ be the differences of the resulting subset. Thus $h(S)\ge h(\mathcal A_j)/2$. For all $u\in S^{\lceil\exp(C_s W)\rceil}$ we have

   $$
     \mathcal C(\pi(u))\le e^{-E/100}\sqrt d,\qquad
     \|\Pi(\pi(u)-I)F\|_2=o(\sqrt d).
   $$

   Every such $u$ has a preserving approximation of error at most $Z^{-990}$. Indeed a single difference has error at most $3Z^{-1000}$ from the approximants on $\mathcal A_j$ and the local product rule. Taking products gives error at most $4\lceil\exp(C_sW)\rceil Z^{-1000}$, which suffices since $W=o(k)$. All these products lie in $U_1$ since their $Y_{\rm in}$-lengths are $\exp(O(W))$ and $W=o(\log\rho)$.

   Apply [align_or_enlarge](8_visible.md#29_selection/8_visible::lem::align_or_enlarge) to $S$ with its maximal $A$. In case of alignment apply [tests](8_visible.md#29_selection/8_visible::lem::tests). If either supplies an enlargement, keep it for the next stage. Otherwise we have $Y\subseteq S$ with the indicated tests and

   $$
               h(Y)\ge h(S)-2 C_2 a_0W\ge C_0 a_0W.
   $$

   Write $\Omega=\partial Y$.

3. **A commuting set or an enlargement.** If $\Omega$ fails to centralize $A$, apply [probe](9_probe.md#29_selection/9_probe::lem::probe). When it gives a stable set $B_1$, apply [phases](8_visible.md#29_selection/8_visible::lem::phases) for the current alignment, since $B_1\subseteq A\cap S^P$. This supplies $B$ stable at cost $a_0/2$ with $h(B)\ge a_0/2$. In the other case retain $B$ and $x$ from the second outcome of [probe](9_probe.md#29_selection/9_probe::lem::probe).

   Suppose instead that $\Omega$ centralizes $A$. Take $S',B_1$ from [central_case](7_columns.md#29_selection/7_columns::prop::central_case). Thus $B_1$ is stable at cost $a_0$ and centralizes $S'$. Set

   $$
       S''=S'\cup B_1\cup B_1^{-1},\qquad A'=\langle B_1\rangle.
   $$

   Then $A'$ is central in $\langle S''\rangle$ by commutativity of $B_1$, and $h(S'')\ge h(Y)-C_0 a_0 W/2$. This is a local alphabet satisfying the approximation condition in [visible](8_visible.md#29_selection/8_visible::def::visible) by step 2.

   Use [align_or_enlarge](8_visible.md#29_selection/8_visible::lem::align_or_enlarge) for $S'',A'$ with the same projections. In case of alignment apply [phases](8_visible.md#29_selection/8_visible::lem::phases) to $B_1\subseteq A'\cap S''$ to obtain $B$ stable at cost $a_0/2$ with $h(B)\ge a_0/2$. This use of the phase estimate requires only that $A'$ be abelian and normal. Otherwise keep the enlargement.

   Whenever an enlargement was obtained, take $\mathcal A_{j+1}=S^+$ from that enlargement and append the new projections. In every case

   $$
       h(S^+)\ge h(\mathcal A_j)/2-(3 C_2+C_0)a_0W
                       \ge 8^{-j-2}b .
   $$

   By the definition of enlargement the new error bound is $(P^{\beta_{j+1}})^{-1000}$. The new alphabet remains inside $\langle S_0\rangle$, of derived length at most $C_d W$. The passage to the new alphabet multiplies lengths by at most $2\lceil e^{C_sW}\rceil$. Since $j_*$ is fixed this preserves the asserted bound on $Y_{\rm in}$-lengths.

   There cannot be $j_*$ enlargements. Their additional projections would be mutually orthogonal of total rank at least $j_*\xi^2d/8>d$. Hence a commuting set $B$ is obtained at some stage. Keep the spectral data of step 2 at that stage.

4. **Centralizer tests and final estimates.** Put $a=a_0/2$. In the stable case take $\mathcal D=\partial B$ and $\mathscr Y=\{B\}$. If a left coset of $C_T(z)$ for $z\in V_\rho$ met $B$ in proportion at least $e^{-a}$, the differences of that intersection would commute with $z$. By stability on $U_{P^{10}}$ this would imply $[z,\partial B]=1$.

   In the case with $x$ take

   $$
          \mathcal D=\Omega\cup\Omega^x,\qquad
          \mathscr Y=\{Y,Y^x\}.
   $$

   Since $B\subseteq A\cap C_H(\Omega)$ and $x\in A$ with $A$ abelian, $B$ centralizes $\mathcal D$. Each member of $B$ equals $[x,u]=u^x u^{-1}$ for $u\in\Omega^2$, so $\partial B\subseteq\langle\mathcal D\rangle$. The differences of the two tables are in $\mathcal D$.

   If both tables met some left cosets of $C_T(z)$ in proportions at least $e^{-a}$, both $z$ and $x^{-1}zx$ would pass for $Y$ in [passing](8_visible.md#29_selection/8_visible::def::passing). Their radii suffice since $z\in U_1$ and $x\in S^P$. By [tests](8_visible.md#29_selection/8_visible::lem::tests), $z$ would centralize every element of $B$, and hence every member of $\partial B$. This proves the required test in both cases.

   All elements of $B,\partial B,\mathcal D$ and the tables have $S$-length at most $\lceil e^{C_s W}\rceil$. Indeed in the stable cases $B$ has length at most $\max(\lceil e^{C_1W}\rceil,\lceil e^{C_pW}\rceil)$. In the case with $x$, it has length at most $2\lceil e^{C_pW}\rceil+8$ and the two tables and their differences have length at most $2\lceil e^{C_pW}\rceil+2$. Thus step 2 gives the tensor estimates. The common diagonal approximants for $B$ of error at most $P^{-50}$ follow from [simultaneous](../9_commuting/1_diagonal.md#9_commuting/1_diagonal::lem::simultaneous) at parameter $P^2$, since $d\le P^3$ and $B\cup B^2\subseteq U_{P}$.

   For $p\in\partial B$, in the stable cases [phases](8_visible.md#29_selection/8_visible::lem::phases) gives $\|(\pi(p)-I)(I-\Pi)\|_2\le(2\xi+o(1))\sqrt d$. In the case with $x$, [tests](8_visible.md#29_selection/8_visible::lem::tests) gives this bound on $B$ itself. Taking a difference increases it to at most $(4\xi+o(1))\sqrt d$ by unitarity and local multiplication. Finally $\pi(p)-I$ is normal. Thus

   $$
      \begin{aligned}
       \|(\pi(p)-I)F\|_2
          &\le \|\Pi(\pi(p)-I)F\|_2
                      +\|(I-\Pi)(\pi(p)-I)\|_2\\
          &=o(\sqrt d)+\|(\pi(p)-I)(I-\Pi)\|_2\\
          &\le (4\xi+o(1))\sqrt d\le\kappa\sqrt d .
      \end{aligned}
   $$

   This verifies the remaining condition of [selected](1_data.md#29_selection/1_data::def::selected). $\blacksquare$
