---
namespace: 25_comparison/7_flags
imports:
  - 1_weight.md
  - 2_windows.md
  - 5_perfect.md
  - ../6_diameter/2_socle.md
  - ../24_flags/1_data.md
  - ../24_flags/7_reversal.md
---

# Returning through the flags

---

<a id="25_comparison/7_flags::def::length"></a>`def::length` << [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](1_weight.md#25_comparison/1_weight::def::weight), [25_comparison/5_perfect::def::perfect](5_perfect.md#25_comparison/5_perfect::def::perfect)

**Definition (Length for the return).**
For any lift $\widehat x$ of $x$ to the natural cover set

$$
 D_{\rm wr}=X^{F+C_0},\qquad \lambda_{\rm ret}(\widehat x)=\ell_P(x)/D_{\rm wr}.
$$

This is a symmetric subadditive length, independent of the level and the subgroup. We also write $\lambda_{\rm ret}(x)$ for the same number.

---

<a id="25_comparison/7_flags::lem::return"></a>`lem::return` << [def::length](#25_comparison/7_flags::def::length), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [25_comparison/5_perfect::def::perfect](5_perfect.md#25_comparison/5_perfect::def::perfect), [24_flags/1_data::def::flag_data](../24_flags/1_data.md#24_flags/1_data::def::flag_data), [24_flags/1_data::def::control](../24_flags/1_data.md#24_flags/1_data::def::control)

**Lemma (Simultaneous return).**
Let $\log n>20a$ and let $(\Gamma,Y)$ be a current action. Take $\widehat x\in\widehat P_\Gamma$ with $q_\Gamma(x)\ne1$ and $\ell_P(x)\le DX^{-7.5\mathscr R}$. Consider any finite family of linear $\widehat\Gamma$-modules $E$ in the characteristic of $P$ of dimensions at most $X^2$, with invariant flags of lengths at most $K^{2/3}$. There exists $\widehat z\in\widehat P_\Gamma$ satisfying

$$
 \begin{gathered}
 q_\Gamma(z)\ne1,\qquad 1+\lambda_{\rm ret}(\widehat z)
     \le X^{20000}(1+\lambda_{\rm ret}(\widehat x)),\\
 \operatorname{rank}_E(\widehat z-I)\le
          144^2\sum_{M}\operatorname{rank}_M(\widehat x-I)
                            \quad\text{for every }E ,
 \end{gathered}
$$

where the sum runs over the layers of the flag on $E$.

**Proof.**
Apply [whole_flag](../24_flags/7_reversal.md#24_flags/7_reversal::thm::whole_flag) to $\widehat P_\Gamma\triangleleft\widehat\Gamma$ with length $\lambda_{\rm ret}$. Use the covering map $\tau:\widehat P_\Gamma\to P_\Gamma$, $\pi=q_\Gamma\circ\tau$ and balls $P_\Gamma\cap V_s$. The central kernel consists of determinant-one scalars, of order at most $n$. Thus $h(\widehat P_\Gamma)\le2X$. The image has log order at most $X$. Its factors have growing dimensions and the required characteristic and Witt indices by [size](1_weight.md#25_comparison/1_weight::lem::size) and [normal](5_perfect.md#25_comparison/5_perfect::lem::normal).

Use the generating set of the full socle given by [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base). Lift it symmetrically to $\widehat\Gamma$, including the identity. Since its letters have $Y$-length at most $Q^{1/10}$, their normalized lengths are at most

$$
           Q^{1/10} X^{F+20}/D_{\rm wr}\le X^3.
$$

They induce inner actions which generate each active factor and preserve all individual orders. Thus even when $\Gamma$ permutes factors, the required generators exist.

Put $b=X^{20000}(1+\lambda_{\rm ret}(\widehat x))$. By [weight](1_weight.md#25_comparison/1_weight::def::weight) and [size](1_weight.md#25_comparison/1_weight::lem::size),

$$
      D_{\rm wr}b=X^{20000}(D_{\rm wr}+\ell_P(x))
                   \le DX^{-7\mathscr R}.
$$

Each element in the projection kernel of normalized length at most $b$ centralizes $\widehat P_\Gamma$ by [kernel](5_perfect.md#25_comparison/5_perfect::lem::kernel). The required model on $P_\Gamma\cap V_{D_{\rm wr}b}$ is the restriction supplied by [windows](2_windows.md#25_comparison/2_windows::lem::windows). This verifies [control](../24_flags/1_data.md#24_flags/1_data::def::control) and completes the application. $\blacksquare$
