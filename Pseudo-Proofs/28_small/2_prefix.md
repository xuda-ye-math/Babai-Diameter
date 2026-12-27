---
namespace: 28_small/2_prefix
imports:
  - 1_window.md
  - ../1_foundations/2_displacement.md
  - ../7_local/4_balls.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/3_records.md
---

# Counting by successive coordinate projections

We count a set by fixing a prefix of its slow coordinates and then counting the possible next coordinates. The generating sets used in the local estimates come from the kernels of these prefixes. The volumes used to estimate their dimensions can then be added.

---

<a id="28_small/2_prefix::def::bounded"></a>`def::bounded` << [28_small/1_window::def::parameters](1_window.md#28_small/1_window::def::parameters), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Definition (An inner action with a volume bound).**
Take a current action $(\Gamma,Y)$ in the small range with inner letters, so $A=A_0=\prod_iT_i$. Assume

$$
  Y\subseteq B_{X^{F-2}},\qquad f>0,\qquad
  f\ge he^{-4L_-},\qquad \log|\Sigma^{Q_0}|\le2f .
$$

Use the slow coordinates of this action with respect to these letters. In particular $\Delta(T_i,\Omega_i)\ge D_*$ there.

---

<a id="28_small/2_prefix::lem::prefix"></a>`lem::prefix` << [def::bounded](#28_small/2_prefix::def::bounded)

**Lemma (Initial size and soluble cosets).**
For such an action,

1. $f\gg K^{2\mu}$.
2. If $\mathcal Y\subseteq\Sigma^{L_0^3}$ is nonempty and contained in a left coset of a soluble subgroup of $A$, then $\log|\mathcal Y|\ll f K^{-\mu}$.

**Proof.**
Order the slow coordinates arbitrarily. For one of them, indexed by $i$, write $P_i\le A$ for the subgroup with trivial projections on all preceding slow coordinates. Put

$$
 \begin{gathered}
    R_i(z)=\operatorname{pr}_i(\Sigma^{\lfloor z\rfloor}\cap P_i),
      \qquad V=L_0^{10},\quad V'=L_0^{20},\\
    I=\{i:R_i(V)\ne\{1\}\},\qquad J_i^*=R_i(V'),
      \qquad b_i=\log|R_i(V' X_0^{a_*})| .
 \end{gathered}
$$

**Local counts at active coordinates.** For $i\in I$, choose a nonidentity member of $R_i(V)$. Its normal closure in $T_i$ is all of $T_i$. The conjugates by $\Omega_i^{L_0}$ already generate this closure by [short_closure](../7_local/4_balls.md#7_local/4_balls::lem::short_closure) with the $\Omega_i$-balls. Indeed $\Omega_i$ generates $T_i$ and

$$
 \log|\Omega_i^{L_0(V+2L_0)}|
    \le H(X^{F+2})\le\exp(O(K^{\alpha_0}))=o(L_0)
$$

by lifting letters and using [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison). The conjugates belong to $R_i(V+2L_0)$ because the prefix kernel is normal. Hence $J_i^*$ generates $T_i$. Since $J_i^*\subseteq\Omega_i^{V'}$, [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) with diameter gives

$$
    D_{J_i^*}\ge \Delta(T_i,\Omega_i)/(200 X V')
              \ge DX^{-R_0-4}.
$$

Products of $X_0^{a_*}$ members of $J_i^*$ are still in $R_i(V' X_0^{a_*})$. Thus [local_count](1_window.md#28_small/1_window::lem::local_count) applies with $b_{J_i^*}\le b_i$.

For each value in $R_i(V' X_0^{a_*})$, choose one representative in $\Sigma^{V' X_0^{a_*}}\cap P_i$. Multiply one representative per $i\in I$ in increasing order. Projection to the first such coordinate recovers the first representative, since all later factors are trivial there. Left division and repetition recover the whole list. By [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size) the length is at most $e^w V' X_0^{a_*}\le Q_0$. We obtain

$$
                   \sum_{i\in I} b_i\le\log|\Sigma^{Q_0}|\le2f.
$$

**Residual fibers.** After all slow projections have been recorded, any class in $\Sigma^{L_0^3}$ has log size $o(f K^{-\mu})$. For $h\le e^L$ it has at most one element by [injective](../25_comparison/3_records.md#25_comparison/3_records::cor::injective). Otherwise use [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers) and [cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost) since $L_0^3\le Q^{1/10}$.

1. **All letters.** For any fixed prefix on $\Sigma$, left division by one letter with that prefix puts all next values in $R_i(2)$. There is just one possibility if $i\notin I$. Otherwise the log number of possibilities is $O(b_i^2/K^{2\mu})$ by the first local count. Multiplying the branching bounds and including the residual fibers yields

   $$
       f\ll K^{-2\mu}\sum_{i\in I} b_i^2+o(f)
         \ll K^{-2\mu} f^2+o(f).
   $$

   Since $f>0$ this proves the asserted lower bound.
2. **Soluble cosets.** The same division for a prefix on $\mathcal Y$ gives next values in $R_i(2L_0^3)$. They generate a soluble group since the differences lie in the same soluble subgroup of $A$ before projecting. At indices in $I$ their log number is $O(b_i/K^\mu)$ by the second local count, and at the other indices there is only one value. The sum bound and the residual fibers give the claim. $\blacksquare$
