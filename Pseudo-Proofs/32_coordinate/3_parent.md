---
namespace: 32_coordinate/3_parent
imports:
  - 1_windows.md
  - ../1_foundations/3_classical.md
  - 2_cosets.md
  - ../3_support/1_subspaces.md
  - ../3_support/2_counting.md
  - ../25_comparison/3_records.md
---

# The parent in small natural dimension

In this case the parent provides the single coordinate directly. To control radical images in it, we first show that all nonidentity short elements have a fixed positive proportion of the natural dimension as support.

---

<a id="32_coordinate/3_parent::lem::support"></a>`lem::support` << [32_coordinate/1_windows::def::ranges](1_windows.md#32_coordinate/1_windows::def::ranges), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [3_support/1_subspaces::as::natural](../3_support/1_subspaces.md#3_support/1_subspaces::as::natural), [3_support/2_counting::def::observations](../3_support/2_counting.md#3_support/2_counting::def::observations), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost)

**Lemma (Small dimension and large support).**
In the parent case put $s=s_{\rm nat}$. For $1\ne y\in B_{s^2}$ we have $p(y)>2^{-32}n$. If $1\in A'= (A')^{-1}\subseteq C_P(y)\cap B_{s^5}$ and $H'=\langle A'\rangle$, then $\log|q_{H'} A'|\ll E_{\rm rec}$.

**Proof.**
For any $x\in P$ with $p(x)\ge2^{-32}n$, the assertion about $A'$ centralizing $x$ holds by part 2 of [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers) using the letters $A'$. Apply this first to $A'=C_P(x)\cap B_{s^5}$. The fibers of the radical quotient lie in soluble cosets. Since $s^5<r$ and $\log|B_E|\sim h$ by [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes), we get

$$
        \log|C_P(x)\cap B_{s^5}|\ll E_{\rm rec}+h K^{-3t}=o(h)
$$

by [prefix](2_cosets.md#32_coordinate/2_cosets::lem::prefix).

Suppose $1\ne y\in B_{s^2}$ has smaller or equal support than this threshold. Use [amplify](../3_support/1_subspaces.md#3_support/1_subspaces::lem::amplify) with generating set $B_{s^2}$ and proportion $2^{-32}$. Its parameter $t_0=40(2n^2+1)n^2$ satisfies $n(1+2t_0)<s$ by $n\le e^{10w}$ and $a>\delta$. We get $x\in B_{s^3}$ with $2^{-32}n<p(x)\le2^{-31}n$. As $g$ varies over $B_{s^3}$ the commutators $[x,g]$ lie in $B_{4s^3}$ and have support at most $2^{-30}n$. By [count](../3_support/2_counting.md#3_support/2_counting::thm::count) with the original letters, their log number is at most

$$
          \tfrac34\log|B_{12s^3+6t_0}|+2\le(\tfrac34+o(1))h,
$$

again by [sizes](1_windows.md#32_coordinate/1_windows::lem::sizes). Log size at least $h/5$ remains in a fiber. Dividing its elements on the left by a fixed member gives distinct elements in $C_P(x)\cap B_{s^5}$, which contradicts the preceding estimate. Apply the radical assertion with $x=y$ to finish. $\blacksquare$
