---
namespace: 33_tests/1_growth
imports:
  - ../22_caps/1_windows.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../31_models/1_data.md
  - ../32_coordinate/1_windows.md
  - ../32_coordinate/5_projection.md
  - ../32_coordinate/6_images.md
---

# Testing growth in the full label group

The tests use the original letters of a trial. In particular, the extra radii for a single coordinate will be paid for by enlarging the whole generating set when a growth test fails.

---

<a id="33_tests/1_growth::def::choices"></a>`def::choices` << [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [32_coordinate/1_windows::def::ranges](../32_coordinate/1_windows.md#32_coordinate/1_windows::def::ranges), [25_comparison/2_windows::def::small](../25_comparison/2_windows.md#25_comparison/2_windows::def::small)

**Definition (Model parameters and growth tests).**
Use $e(b)=\lceil\exp K^b\rceil$ as in [ranges](../32_coordinate/1_windows.md#32_coordinate/1_windows::def::ranges). Put

$$
        I_+=\lceil K^{\delta+4t}\rceil,\qquad
        W_+=K^{\delta+3.5t},\qquad
        \eta_m=.75+410t,\qquad \beta_m=.25-65t .
$$

In the two ranges above the small range choose $P_s$ and, when $P_s<X$, a threshold $u$ as follows. For the large range also specify $W$.

* For $K^{.5+100t}<k\le K^{.75+400t}$ put $P_s=e(\eta_m)$ and $u=K^{\beta_m}$.
* For $K^{.75+400t}<k<K^{1-250t}$ take $\eta$ satisfying

  $$
         .75+400t\le\eta<1-250t,\qquad K^\eta<k\le K^{\eta+t}.
  $$

  Use a finite list starting at $.75+400t$ with spacing $t$. Set

  $$
      P_s=e(\eta+2t),\qquad u=K^{\eta+2t+\delta-1+100t},
                         \qquad W=K^{\eta-.5-378t}.
  $$

* For $k\ge K^{1-250t}$ put $P_s=X$ and $W=W_+$.

Test the following inequalities on the labels $\Sigma$ in the action or parent case, with $C_R$ sufficiently large but fixed.

$$
 \begin{aligned}
        \log|\Sigma^{U^i}|&\le 2^i f
                &&(1\le i\le I_+),\\
        \log|\Sigma^{P_s^{C_R}}|&\le f e^u
                &&(P_s<X).
 \end{aligned}
$$

In the small range test only the first family. In this chapter we work above the small range. The constants in the tests may be chosen uniformly since the list of $\eta$ is finite.

---

<a id="33_tests/1_growth::lem::parent"></a>`lem::parent` << [def::choices](#33_tests/1_growth::def::choices), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [32_coordinate/1_windows::def::ranges](../32_coordinate/1_windows.md#32_coordinate/1_windows::def::ranges)

**Lemma (Automatic inequalities at the parent).**
In the parent case both tests hold for every fixed $C_R$.

**Proof.**
The log size of the word ball at $a\ge1$ is bounded by $H(a)$ and $\log(H(a)/h)\le L(\log a)/K$ by [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison). We have

$$
             L\log U/K=O(K^{-98t})=o(1),
$$

which proves the first family uniformly in $i$. In the middle range

$$
        L\log P_s/K=O(K^{.25-88t})=o(K^{\beta_m}).
$$

In the first part of the large range $L\log P_s/K=O(u K^{-98t})$. This gives the second test. $\blacksquare$

---

<a id="33_tests/1_growth::as::flat"></a>`as::flat` << [def::choices](#33_tests/1_growth::def::choices), [32_coordinate/5_projection::def::interval](../32_coordinate/5_projection.md#32_coordinate/5_projection::def::interval), [31_models/1_data::as::entry](../31_models/1_data.md#31_models/1_data::as::entry)

**Assumption (A retained coordinate without growth).**
Assume all the applicable tests hold in [interval](../32_coordinate/5_projection.md#32_coordinate/5_projection::def::interval). Use the coordinate of [projection](../32_coordinate/5_projection.md#32_coordinate/5_projection::lem::projection) with the simple group $T$ and letters $\Omega$ as in [entry](../31_models/1_data.md#31_models/1_data::as::entry). Write $Q'=\lfloor q/K^{12}\rfloor$. In particular [images](../32_coordinate/6_images.md#32_coordinate/6_images::thm::images) applies at $Q'$.


---

<a id="33_tests/1_growth::lem::volume"></a>`lem::volume` << [as::flat](#33_tests/1_growth::as::flat), [22_caps/1_windows::def::detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data)

**Lemma (Long products in a single coordinate).**
In the large range we have

$$
 \begin{gathered}
       b_0\exp(K^{.5+180t})\le Q'\le\exp(K^{.5+230t}),
             \qquad \log|V'_{Q'}|\le 3f,\\
       \log|V'_{B_c(j)}|\ll_c f\sqrt{2j}
               \qquad (1\le j\le\exp(cW_+))
 \end{gathered}
$$

for every fixed $c\ge1$, using $B_c(j)$ of [detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data).

**Proof.**
By [window](../32_coordinate/1_windows.md#32_coordinate/1_windows::lem::window) we have $v/z=e(.5+200t)$ and $b_0/z=e(\delta+20t)$. This gives both radius bounds after division by $100K^{12}$ and rounding. Since $2Q'<U$, the first test at $i=1$ gives the stated volume at $Q'$.

For the other volumes put $i=\lceil\log(2B_c(j))/\log U\rceil$. Uniformly in $j$,

$$
 i\le1+O_c\left(K^{-90t}
       +K^{-96.5t}(1+\lambda)^c\log(2j)\right)\le I_+,
$$

because $\log(2j)=O_c(W_+)$ and $\log U\gg K^{.5+400t}$. Every member of the projected ball lifts to a label of length at most $2B_c(j)$. Its log size is at most $2^i f\ll_c f\sqrt{2j}$, since the coefficient of $\log(2j)$ in the bound for $i$ tends to zero. $\blacksquare$
