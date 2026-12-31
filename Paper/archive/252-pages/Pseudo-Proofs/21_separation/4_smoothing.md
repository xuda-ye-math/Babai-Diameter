---
namespace: 21_separation/4_smoothing
imports:
  - ../1_foundations/1_notation.md
  - ../10_scales/1_parameters.md
  - ../19_paths/5_setting.md
  - 1_states.md
---

# One interval for the small intersections

The interval chosen for the order estimate is also wide enough for the coefficient estimate. The original state will serve both for bounding the loss of a table and for estimating the distribution of orders.

---

<a id="21_separation/4_smoothing::as::small"></a>`as::small` << [21_separation/1_states::as::separated](1_states.md#21_separation/1_states::as::separated), [21_separation/1_states::def::intersections](1_states.md#21_separation/1_states::def::intersections), [19_paths/5_setting::as::large](../19_paths/5_setting.md#19_paths/5_setting::as::large)

**Assumption (The remaining range).**
Suppose

$$
             \Gamma_{.08}<.1f,\qquad
             \Gamma_{.04}<\eta f,\qquad \eta=\frac1{\ell\sqrt j}.
$$

Set $w=\ell j^{1/4}$.

---

<a id="21_separation/4_smoothing::lem::common"></a>`lem::common` << [as::small](#21_separation/4_smoothing::as::small), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (A ball and a state on the separating projection).**
There exist $u\ge1$ and a matrix state $\sigma=\Pi\sigma\Pi$ with the following properties. Write $V_z=D_{uz}$, $F=h(V_1)$. Then

$$
 \begin{gathered}
       u W^{300}\le R^{.001},\qquad f\le F\le1.001 f,\qquad
       h(V_{W^{300}})=F+o(F),\\
       \nu\|\sigma\|\ll1,\qquad
       |\operatorname{tr}(\sigma U_x)|\le 3e^{-w}
                            \quad(1\ne x\in D_{R^{.01}}),\\
       \|(I-\Pi)U_x\sqrt{\sigma}\|_2\ll R^{-149}
                            \quad(x\in D_R).
 \end{gathered}
$$

**Proof.**
By [scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales) there are

$$
         \left\lfloor\frac{.001\log R}{300\log W}\right\rfloor
                  \sim\frac{.001 j}{300}\longrightarrow\infty
$$

full intervals of ratio $W^{300}$ on the geometric progression starting at $1$ and ending at or before $R^{.001}$. The total increase of $h(D_t)$ is at most $.001 f$ by [large](../19_paths/5_setting.md#19_paths/5_setting::as::large). Choose an interval $[u,uW^{300}]$ of least increment. This gives the first line.

To apply [coefficients](1_states.md#21_separation/1_states::lem::coefficients), take $t=u$ and $s=a=R^{.01}$. Indeed $w\to\infty$, $w=o(\log R)$, $w^2=o(f)$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) and $w^6\le W^{300}$. Since $tw^6\le u W^{300}\le R^{.001}$, the choice of interval and [small](#21_separation/4_smoothing::as::small) give

$$
      h(D_{tw^6})-h(D_t)=o(f),\qquad
      w\Gamma(tw^6)\le w\eta f=j^{-1/4} f=o(f).
$$

Also $t\le s$, $tw^6\le R^{.05}$ and $4s\le R^{.04}$. Thus the second increment condition holds directly by [small](#21_separation/4_smoothing::as::small) and [large](../19_paths/5_setting.md#19_paths/5_setting::as::large),

$$
      h(D_{4s})-h(D_s)+\Gamma(4s)\le(.001+\eta)f<f/4.
$$

This proves all the claims for $\sigma$. $\blacksquare$
