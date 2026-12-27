---
namespace: 33_tests/2_models
imports:
  - 1_growth.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../30_exclusion/1_data.md
  - ../31_models/1_data.md
  - ../31_models/3_reduced.md
  - ../32_coordinate/1_windows.md
  - ../32_coordinate/5_projection.md
---

# Two models on the retained coordinate

The original parameter $X$ supports long tests on soluble samples. A second parameter controls the dimension in the moment argument. The radii for those moments are much smaller than the radii permitted for the second model.

---

<a id="33_tests/2_models::def::threshold"></a>`def::threshold` << [33_tests/1_growth::def::choices](1_growth.md#33_tests/1_growth::def::choices), [33_tests/1_growth::as::flat](1_growth.md#33_tests/1_growth::as::flat)

**Definition (A second moment parameter).**
For the middle range set

$$
           W_0=K^{\beta_m+2.5t},\qquad
           \tau=f K^{-\beta_m-2.8t}.
$$

For the large range set

$$
           W_0=W K^{-t},\qquad
           \tau=f K^{.7t}/(3W).
$$

In both cases $W_0\to\infty$, $W_0\le K$, $\tau=o(f/W_0)$, and $f/k^2=o(\tau)$. Indeed in the large range $W\ge K^{.25+22t}$ and $W\le W_+$ by [choices](1_growth.md#33_tests/1_growth::def::choices).

---

<a id="33_tests/2_models::lem::models"></a>`lem::models` << [33_tests/1_growth::as::flat](1_growth.md#33_tests/1_growth::as::flat), [def::threshold](#33_tests/2_models::def::threshold), [25_comparison/2_windows::def::separated](../25_comparison/2_windows.md#25_comparison/2_windows::def::separated), [31_models/1_data::as::entry](../31_models/1_data.md#31_models/1_data::as::entry), [30_exclusion/1_data::as::environment](../30_exclusion/1_data.md#30_exclusion/1_data::as::environment)

**Lemma (Availability of both models).**
Fix an integer $a_0\ge2000$, as large as needed. For sufficiently large fixed $C_R$ the following models on $T$ are available.

1. On $J_{\rm old}^{\lfloor X^{a_0+5}\rfloor}$ there is an original model of absolute trace gap $\gamma$, error at most $X^{-1000}$ and dimension $d_+\le X^3$ with $\log(2+d_+/f)\le K^{\delta+2.1t}$ and $\log(2d_+)\le k+O(L)$.

2. There is a symmetric $J\ni1$ containing $V'_v$ with $\log|J^{P_s^{a_0}}|\le P_s$. On this power there is a model of absolute trace gap $\gamma$, error at most $P_s^{-a_0}$ and dimension $d$ satisfying

   $$
          f\le d\le P_s^3,\qquad \log(2+d/f)=o(W_0).
   $$

   If $P_s<X$ we have $J=C^*_{P_s^{a_0+2}}$ and $\log(2+d/f)\le u+O(1)$.

Here $\gamma=10^{-36}/4$. In particular $W_d=\log(2d)=(1+o(1))k$ and $W_d,W_0=o(\log P_s)$.

**Proof.**

1. **Original model.** Use [original](../31_models/1_data.md#31_models/1_data::lem::original) with exponent $a_0+5$.

2. **Second model.** The interval satisfies $2v<P_s$ by [window](../32_coordinate/1_windows.md#32_coordinate/1_windows::lem::window), and $V'_z$ has log size at least $(1-o(1))f$ by [projection](../32_coordinate/5_projection.md#32_coordinate/5_projection::lem::projection). Thus $C^*_{P_s}$ contains a nonidentity element.

   When $P_s<X$, the growth test for the full labels implies its version for $\Omega$ by projection. Use [ranges](../31_models/3_reduced.md#31_models/3_reduced::cor::ranges) and [reduced_model](../31_models/3_reduced.md#31_models/3_reduced::thm::reduced_model) with exponent $a_0$. The resulting alphabet contains $V'_v$ and has the required volume and model bounds. In the middle range $u/W_0=K^{-2.5t}$ and in the other reduced range $u/W_0=K^{-19t}$.

   When $P_s=X$ take $J=J_{\rm old}^{\lfloor X\rfloor}$. This contains $V'_v$ by [original](../31_models/1_data.md#31_models/1_data::lem::original). The log order of $T$ is at most $X$. Use [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows) at exponent $a_0+1$ with accuracy $a_0$. Its dimension $d'$ satisfies $\log(2d')\le k+O(L)$. If $d'<f$, take $\lceil f/d'\rceil$ copies, preserving both error and gap and giving dimension less than $2f\le2X$. Now $\log(2+d/f)=O(L)=o(K^{\delta+2.5t})=o(W_0)$.

Finally $\log f=k+O(L)$ by [sizes](../32_coordinate/1_windows.md#32_coordinate/1_windows::lem::sizes) and in all cases $L+W_0=o(k)$ and $k=o(\log P_s)$, using [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size) for $P_s=X$. $\blacksquare$
