---
namespace: 25_comparison/7_flags
imports:
  - 1_weight.md
  - 2_windows.md
  - 5_perfect.md
  - ../24_flags/1_data.md
  - ../24_flags/7_reversal.md
---

# Returning to the original spaces

We apply the flag estimate with lengths measured in the current letters. All spaces use a single lift of the returned word in the natural cover of the parent.

---

<a id="25_comparison/7_flags::lem::return"></a>`lem::return` << [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [25_comparison/5_perfect::def::perfect](5_perfect.md#25_comparison/5_perfect::def::perfect), [24_flags/1_data::def::flag_data](../24_flags/1_data.md#24_flags/1_data::def::flag_data), [24_flags/1_data::def::control](../24_flags/1_data.md#24_flags/1_data::def::control)

**Lemma (A simultaneous return).**
Work in a current action $(\Gamma,Y)$. Write $|\widehat x|_Y$ for the $Y$-length of the image of $\widehat x$. For $\widehat x\in\widehat P_\Gamma$ with $q_\Gamma(x)\ne1$ and $|\widehat x|_Y\le DX^{-8R}$ consider any finite family of linear $\widehat\Gamma$-modules $E$ in the defining characteristic of $P$, of dimensions at most $X^2$, with invariant flags of lengths at most $K^{2/3}$. There exists $\widehat z\in\widehat P_\Gamma$ with

$$
 \begin{gathered}
 q_\Gamma(z)\ne1,\qquad |\widehat z|_Y+1\le X^{20000}(|\widehat x|_Y+1),\\
 \operatorname{rank}_E(\widehat z-I)\le
          144^2\sum_{M}\operatorname{rank}_M(\widehat x-I)
                            \quad\text{for every }E ,
 \end{gathered}
$$

where the sum runs over the layers of its flag.

**Proof.**
Use [whole_flag](../24_flags/7_reversal.md#24_flags/7_reversal::thm::whole_flag) for $\widehat P_\Gamma\triangleleft\widehat\Gamma$ with the length induced by $Y$. In the control hypothesis take $G=P_\Gamma$, $\tau:\widehat P_\Gamma\to P_\Gamma$ the natural cover map, $\pi=q_\Gamma\circ\tau$ and $V_a=P_\Gamma\cap B_a$. The kernel of the cover lies among scalar matrices of determinant one and has size at most $n$. Hence $\log|\widehat P_\Gamma|\le2X$ and the projection image has log order at most $X$. Its factors are among the selected factors, with dimensions tending to infinity by [size](1_weight.md#25_comparison/1_weight::lem::size). They have the required types and Witt indices.

For a factor $i$, lift $J_i$ to $Y$-words of length at most $2[L_i:T_i]+1\le X^3$ by [slow](2_windows.md#25_comparison/2_windows::lem::slow) and [Kohl](../references.md#references::ref::Kohl). These words give inner generators on $i$ and automorphisms on every other coordinate by stability. The sets of lifts can include their inverses and the identity.

Put $b=X^{20000}(|\widehat x|_Y+1)$ and $D_{\rm wr}=X^F$. Then $D_{\rm wr} b\le DX^{-7R}$ by [weight](1_weight.md#25_comparison/1_weight::def::weight). On this interval a word with trivial projection centralizes $\widehat P_\Gamma$ by [kernel](5_perfect.md#25_comparison/5_perfect::lem::kernel). Restrict the parent model on $B_{D_{\rm wr} b}$ from [windows](2_windows.md#25_comparison/2_windows::lem::windows) to $V_{D_{\rm wr} b}$. A word of current length $l$ has parent length at most $D_{\rm wr}(l+1)$. Thus all the control hypotheses hold, and the quoted theorem gives the estimates. $\blacksquare$
