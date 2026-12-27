---
namespace: 31_models/1_data
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../6_diameter/1_record.md
  - ../7_local/4_balls.md
  - ../8_soluble/1_extraction.md
  - ../12_coordinates/2_sections.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
---

# A simple factor and its original model

We retain a model on long words in a generating set for the simple group. The elements used at a reduced scale will be inner words in a possibly larger group of automorphisms.

---

<a id="31_models/1_data::as::entry"></a>`as::entry` << [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [12_coordinates/2_sections::def::selected](../12_coordinates/2_sections.md#12_coordinates/2_sections::def::selected)

**Assumption (Entry to a simple factor).**
Suppose $k>K^{.5+100t}$. Use either of the following choices.

1. For the extremal group put $T=L_{\rm ext}=P$, $\Omega=J_{\rm old}=S$ and $f=h$.
2. In a current action take a slow coordinate $i$. Put $T=T_i$, $L_{\rm ext}=L_i$, $\Omega=\Omega_i$, $J_{\rm old}=J_i$ and retain $f=\log|\Sigma|$ from the action.

Identify $T$ with its inner automorphisms in both cases. Write

$$
   C_v^*=T\cap\Omega^{\lfloor v\rfloor}\quad(v\ge0).
$$

Require $f\ge h\exp(-4L_-)$ and $\log f\le k+O(L)$.

---

<a id="31_models/1_data::lem::original"></a>`lem::original` << [as::entry](#31_models/1_data::as::entry), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large), [25_comparison/2_windows::def::separated](../25_comparison/2_windows.md#25_comparison/2_windows::def::separated), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Lemma (The original alphabet and model).**
We have $T\triangleleft L_{\rm ext}=\langle\Omega\rangle\le\operatorname{Aut}T$. The group $T$ is large with natural dimension $n_T\le n\le X$. Its order is less than $|P|$ or it is a copy of $P$ with its natural dimension. Moreover

$$
  T=\langle J_{\rm old}\rangle,\qquad
  C_v^*\subseteq J_{\rm old}^{\lfloor v\rfloor},\qquad
  D_{J_{\rm old}}\ge D X^{-R_0-4}.
$$

For every fixed $A\ge1$ there is a separated model on $J_{\rm old}^{\lfloor X^A\rfloor}$ of dimension $d_b$ satisfying

$$
   \log(2d_b)\le k+O_A(L),\qquad
   \log(2+d_b/f)\le K^{\delta+2.1t}.
$$

**Proof.**

The action on a selected factor contains its inner automorphisms by [selected](../12_coordinates/2_sections.md#12_coordinates/2_sections::def::selected). The size and dimension bounds follow from [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size) and $n^2\ll\log|P|\le X$ by [support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support). If $|T|=|P|$, the subgroup of $P$ furnishing the section must be $P$ itself. Its only simple socle factor is then the original group. For a slow coordinate apply [slow](../25_comparison/2_windows.md#25_comparison/2_windows::lem::slow) for generation, rewriting and displacement. In the first choice these assertions follow from the definitions.

Apply part 1 of [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows) with accuracy exponent $1000$ for the first dimension bound. Since $\log f\ge k-4L_-$, the second left hand side is $O_A(1+L+4L_-)$. This is $o(K^{\delta+2.1t})$ for fixed $t>0$. $\blacksquare$

---

<a id="31_models/1_data::lem::preliminary"></a>`lem::preliminary` << [as::entry](#31_models/1_data::as::entry), [25_comparison/2_windows::def::separated](../25_comparison/2_windows.md#25_comparison/2_windows::def::separated), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Preliminary reduction of a soluble sample).**
Let $1\le b\le\exp K^{\delta+30t}$, and let $Y\subseteq C_b^*$ generate a soluble group. Suppose

$$
         f/K\le g=\log|Y|\le3f .
$$

Then there is a subset $Y'\subseteq Y$ with

$$
       \log|Y'|\ge (1-O(K^{-2}))g,\qquad
       \operatorname{dl}\langle (Y')^{-1}Y'\rangle\ll K^{\delta+2.1t}.
$$

The set $(Y')^{-1}Y'$ is symmetric, contains $1$, has length at most two in $Y\cup Y^{-1}$ and has log size at least $\log|Y'|$.

**Proof.**

In [sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::as::sample) take $G=T$, $V_v=J_{\rm old}^{\lfloor v\rfloor}$, $s=b$, the sample parameter $k$ equal to $K=\log X$, and the sample log size equal to $g$. Then $\log|G|\le X$ and $Y\subseteq V_b$ by [original](#31_models/1_data::lem::original). Since $b\le X$, the model from that lemma with $A=401$ is available on $V_{bX^{400}}$. Its absolute trace gap gives a real trace gap $10^{-36}/4$. The dimension satisfies $d_b\le X^3=\exp(3K)$.

Now $\log g\ge k-4L_--\log K$, so $g\ge K^5$ eventually. The logarithm in the sample assumption is bounded by

$$
 \log\big(K^4(2+d_b/g)\big)
    \le 5\log K+\log(2+d_b/f)
    \ll K^{\delta+2.1t}=o(K).
$$

The result follows from [derived_sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::derived_sample). For the size of the difference set one may fix any $y_0\in Y'$ and use the injection $y\mapsto y_0^{-1}y$. $\blacksquare$
