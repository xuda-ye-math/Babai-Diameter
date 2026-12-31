---
namespace: 21_separation/4_smoothing
imports:
  - ../1_foundations/1_notation.md
  - ../10_scales/1_parameters.md
  - ../19_paths/5_setting.md
  - 1_states.md
---

# The initial ball for small intersections

The growth bound at $W^{300}$ lets us sample directly in $D_1$. One state on the separating projection supplies both the order estimate and the bound on loss under projection.

---

<a id="21_separation/4_smoothing::as::small"></a>`as::small` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections), [19_paths/5_setting::as::large](../19_paths/5_setting.md#19_paths/5_setting::as::large)

**Assumption (The remaining range).**
Suppose

$$
   \Gamma_{.08}<.1f,\qquad
   \Gamma_{.04}<\eta f,\qquad
   h(D_{W^{300}})\le (1+1/j)f .
$$

Use $\eta=1/(\ell\sqrt j)$ and set $w=1000\ell$.

---

<a id="21_separation/4_smoothing::lem::common"></a>`lem::common` << [as::small](#21_separation/4_smoothing::as::small), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (A state for the initial ball).**
We have $W^{300}\le R^{.001}$ and $h(D_{W^{300}})=f+o(f)$. There is a matrix state $\sigma=\Pi\sigma\Pi$ with

$$
 \begin{aligned}
     \nu\|\sigma\|&\ll1,\\
     |\operatorname{tr}(\sigma U_x)|&\le 3W^{-1000}
                           &&(1\ne x\in D_{R^{.05}}),\\
     \|(I-\Pi)U_x\sqrt{\sigma}\|_2&\ll R^{-149}
                           &&(x\in D_R).
 \end{aligned}
$$

**Proof.**
By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) and [large](../19_paths/5_setting.md#19_paths/5_setting::as::large), $w=o(\log R)$, $w^2=o(f)$ and $w^6\le W^{300}\le R^{.001}$. By [small](#21_separation/4_smoothing::as::small) and monotonicity,

$$
   0\le h(D_{w^6})-f\le h(D_{W^{300}})-f\le f/j=o(f),\qquad
   w\Gamma(w^6)\le1000f/\sqrt j=o(f).
$$

Use [coefficients](1_states.md#21_separation/1_states::lem::coefficients) at $t=1$ and $e^{-w}=W^{-1000}$. $\blacksquare$
