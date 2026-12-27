---
namespace: 33_tests/3_caps
imports:
  - 1_growth.md
  - 2_models.md
  - ../22_caps/1_windows.md
  - ../23_return/8_crossing.md
  - ../30_exclusion/1_data.md
  - ../30_exclusion/8_windows.md
  - ../31_models/1_data.md
  - ../32_coordinate/1_windows.md
  - ../32_coordinate/5_projection.md
  - ../32_coordinate/6_images.md
---

# An upper bound on local centralizers

In the middle range we apply a derived length reduction at the original parameter before using the smaller one. In the large range the bound follows from the simultaneous estimates on common centralizers and on longer products.

---

<a id="33_tests/3_caps::lem::middle"></a>`lem::middle` << [33_tests/1_growth::as::flat](1_growth.md#33_tests/1_growth::as::flat), [33_tests/2_models::def::threshold](2_models.md#33_tests/2_models::def::threshold), [30_exclusion/1_data::as::environment](../30_exclusion/1_data.md#30_exclusion/1_data::as::environment), [31_models/1_data::as::entry](../31_models/1_data.md#31_models/1_data::as::entry)

**Lemma (Soluble subsets in the middle range).**
Suppose $k\le K^{.75+400t}$. For any soluble subgroup $H\le T$,

$$
                       \log |H\cap V'_{2b_0}|=o(\tau).
$$

**Proof.**

1. **Domain and threshold.** Write $k_m=\log P_s$, $\delta_0=(\beta_m+t)/\eta_m$ and $A_m=2\delta_0$. Apply [models](2_models.md#33_tests/2_models::lem::models) with $a_0\ge D'+2$ for the fixed error exponent $D'$ of [environment](../30_exclusion/1_data.md#30_exclusion/1_data::as::environment). In that environment use the parameter $P_s$, the group $L_{\rm ext}$ and the word balls of $\Omega$. On $C^*_{P_s^{D'+2}}\subseteq J$ the second model supplies the needed gap, error and log volume bound. Its dimension satisfies

   $$
           \log(2+d/f)\le K^{\beta_m}+O(1).
   $$

   We have $\log f\ge(1-o(1))K^{.5+100t}$. Moreover

   $$
       k_m^{A_m+51t}\sim K^{.5-128t+51\eta_m t}
                              =o(\log U).
   $$

   Hence the log size of the inner ball at radius $\lfloor\exp(k_m^{A_m+51t})\rfloor$ is at most $2f$ by the first growth test at $i=1$. This verifies the volume condition in [middle_exclusion](../30_exclusion/8_windows.md#30_exclusion/8_windows::cor::middle_exclusion).

2. **The sample.** Set $Y'=H\cap V'_{2b_0}$. Its log size $g$ is at most $2f$ and we can suppose $g\ge f/K$, since $f/K=o(\tau)$. In the middle range $4b_0=4q<v\le\exp K^{\delta+30t}$, so $Y'\subseteq C^*_{4q}$ satisfies [preliminary](../31_models/1_data.md#31_models/1_data::lem::preliminary). Use the left differences of the resulting subset. They generate a group of derived length $O(K^{\delta+2.1t})=o(k_m)$ and have log size at least $(1-o(1))g$. Their length is at most $8q<\lfloor\exp(k_m^{A_m+44t})\rfloor$ by $\delta+30t<.5-128t+44\eta_m t$.

   Apply [middle_exclusion](../30_exclusion/8_windows.md#30_exclusion/8_windows::cor::middle_exclusion) to these differences. This gives

   $$
       g\ll f k_m^{-\delta_0-3t}
         \ll f K^{-\beta_m-(1+3\eta_m)t}=o(\tau),
   $$

   since $1+3\eta_m>2.8$. $\blacksquare$

---

<a id="33_tests/3_caps::lem::large"></a>`lem::large` << [33_tests/1_growth::as::flat](1_growth.md#33_tests/1_growth::as::flat), [33_tests/2_models::def::threshold](2_models.md#33_tests/2_models::def::threshold), [22_caps/1_windows::def::detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data), [22_caps/1_windows::def::small_images](../22_caps/1_windows.md#22_caps/1_windows::def::small_images), [22_caps/1_windows::def::cap](../22_caps/1_windows.md#22_caps/1_windows::def::cap)

**Lemma (The large range).**
Suppose $k>K^{.75+400t}$. Then the volume cap on the retained coordinate satisfies $\mathcal A(b_0)<\tau$.

**Proof.**
Use the parameters $P=P_s$, $Q=Q'$ and $W$ from [choices](1_growth.md#33_tests/1_growth::def::choices) in [detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data). The $D$ in that definition is $K^t$. We check the hypotheses.

1. **Scales.** By [sizes](../32_coordinate/1_windows.md#32_coordinate/1_windows::lem::sizes) and [models](2_models.md#33_tests/2_models::lem::models), $\log f\sim k=o(\log P_s)$. We have $K^{1/4}\le W\le W_+$. In the reduced case,

   $$
              W^2K^{501t}=K^{2\eta-1-255t}=o(K^\eta)=o(k).
   $$

   For $P_s=X$ the left side is $K^{1-492t}=o(k)$ by $k\ge K^{1-250t}$.

2. **Groups and sets.** We have $\log|T|\le X$ and the automorphism and inner group properties by [original](../31_models/1_data.md#31_models/1_data::lem::original). The balls and the effect of conjugation are given by [projection](../32_coordinate/5_projection.md#32_coordinate/5_projection::lem::projection). The radii and both volume estimates hold by [volume](1_growth.md#33_tests/1_growth::lem::volume). The common centralizer condition holds by [images](../32_coordinate/6_images.md#32_coordinate/6_images::thm::images).

3. **Models.** For the sufficiently large fixed exponent $C$ in the detection data, take $a_0\ge C+2$ in [models](2_models.md#33_tests/2_models::lem::models) and $J_{\rm loc}=J$ there. This contains $V'_{Q'}$ and its required power has log size at most $P_s$. The dimension bound for the short model follows from $\log(2+d/f)=o(W_0)$ with $W_0=WK^{-t}$. Also $V'_{X^C}\subseteq C^*_{2X^C}$ lies in the domain of the original model by [original](../31_models/1_data.md#31_models/1_data::lem::original). The bound on $d_+$ and both trace gaps follow.

Use [cap_exclusion](../23_return/8_crossing.md#23_return/8_crossing::thm::cap_exclusion) to conclude, since its upper threshold is precisely $f K^{.7t}/(3W)$. $\blacksquare$

---

<a id="33_tests/3_caps::cor::centralizers"></a>`cor::centralizers` << [33_tests/1_growth::as::flat](1_growth.md#33_tests/1_growth::as::flat), [33_tests/2_models::def::threshold](2_models.md#33_tests/2_models::def::threshold), [22_caps/1_windows::def::cap](../22_caps/1_windows.md#22_caps/1_windows::def::cap)

**Corollary (A common test radius).**
Write $b_1=\min(b_0,Q')$. Then $z k^{100}P_0=o(b_1)$ and

$$
         \log|C_T(y)\cap V'_{b_1}|\le\tau\qquad
                         (1\ne y\in V'_{b_1}).
$$

**Proof.**
The comparison with $b_0$ follows from [window](../32_coordinate/1_windows.md#32_coordinate/1_windows::lem::window). For $Q'$ note that $v/z=e(c)$ dominates $K^{120}P_0$ in both ranges. In the large range use [large](#33_tests/3_caps::lem::large).

In the middle range let $A'=C_T(y)\cap V'_{b_1}$. The radical quotient of $\langle A'\rangle$ takes at most $\exp(f/(4k^2))$ values on $A'$ by [images](../32_coordinate/6_images.md#32_coordinate/6_images::thm::images). In each fiber left division by one element gives a subset of that radical lying in $V'_{2b_0}$. Its log size is $o(\tau)$ by [middle](#33_tests/3_caps::lem::middle). Use $f/k^2=o(\tau)$ from [threshold](2_models.md#33_tests/2_models::def::threshold). $\blacksquare$
