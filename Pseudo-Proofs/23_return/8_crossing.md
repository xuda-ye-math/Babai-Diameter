---
namespace: 23_return/8_crossing
imports:
  - ../21_closures/10_return.md
  - ../22_caps/1_windows.md
  - ../22_caps/20_phases.md
  - ../22_caps/7_activity.md
  - ../6_diameter/1_record.md
  - 2_blocks.md
  - 4_return.md
  - 5_layers.md
  - 7_successor.md
---

# Excluding the larger subgroup

Write $x^g=gxg^{-1}$ and $D(B)=\partial B=B^{-1}B$. All the balls in the argument carry their original group operations. In particular the two model maps need have no compatibility with each other.

---

<a id="23_return/8_crossing::lem::images"></a>`lem::images` << [23_return/7_successor::def::crossing](7_successor.md#23_return/7_successor::def::crossing), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [22_caps/1_windows::def::small_images](../22_caps/1_windows.md#22_caps/1_windows::def::small_images)

**Lemma (Simultaneous centralization of shifted tables).**
Use the alphabet at the next index, the alternating diameter bound and the small image condition. For every tuple $g_1,\ldots,g_l\in\Sigma^s$ of length $1\le l\le d_0$ we have

$$
       Y=\bigcup_{a=1}^l D(B_2)^{g_a},\qquad
       H=\langle Y\rangle,\qquad
                     h(q_H(Y))\le\xi .
$$

**Proof.**
Use $u\in\mathcal U_i$ from [common](7_successor.md#23_return/7_successor::lem::common). Put $r=(4s+2)R_0$. We have $3r\le R_s$ and $u\in V_{2R_*}\subseteq V_{R_l}$ by [both](5_layers.md#23_return/5_layers::lem::both), [long](5_layers.md#23_return/5_layers::def::long) and [windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows). As $Y_0\subseteq\mathcal D\subseteq\Sigma$, each $Y_0^{g_a}$ lies in $\Sigma^{2s+1}$. Restrict it to a largest left coset of $C_T(u)$, and left divide by an element of the restriction. This gives

$$
 \begin{gathered}
    Q_a\subseteq C_T(u)\cap C_T(D(B_2)^{g_a})\cap V_r,\\
    h(Q_a)\ge\Gamma-\epsilon_0,\qquad \epsilon_0=C'\eta\Gamma+10m_0
 \end{gathered}
$$

with $C'$ fixed. Indeed $h(Y_0)\ge(1-O(\eta))\Gamma$ and $Y_0$ centralizes $B_2$ by [output](../22_caps/20_phases.md#22_caps/20_phases::def::output) and [activity](../22_caps/7_activity.md#22_caps/7_activity::def::activity). The left differences are conjugates of elements of $\partial Y_0\subseteq\mathcal D$.

Starting with $Q_1$, retain a set $Q'$ in $V_{2r}$ centralizing $u$ and the tables through index $a-1$. The products $xy^{-1}$ for $x\in Q'$, $y\in Q_a$ lie in $C_T(u)\cap V_{3r}$. This has log size at most $\Gamma$ by [windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows) since $u\ne1$. Take a largest fiber and fix a pair $(x_0,y_0)$ in it. On that fiber

$$
                         x_0^{-1}x=y_0^{-1}y .
$$

The common elements are distinct for distinct pairs. They centralize $u$ and the tables through index $a$, lie in $V_{2r}$ by the right-hand expression, and have log count at least $h(Q')-\epsilon_0$.

After the last step the log count is at least $\Gamma-d_0\epsilon_0>0$. Indeed

$$
   d_0\epsilon_0/\Gamma
         \ll K^{.009t}\big(K^{-1.1t}+K^{-6.7t}\big)=o(1)
$$

by $\Gamma\ge fK^{.7t}/(3W)$. Take a nonidentity element in the resulting set. It centralizes $Y$, and both it and $Y$ belong to $V_{R_s}\subseteq V'_Q$. Since $Y$ is symmetric and contains $1$, [small_images](../22_caps/1_windows.md#22_caps/1_windows::def::small_images) gives the desired bound. $\blacksquare$

---

<a id="23_return/8_crossing::thm::cap_exclusion"></a>`thm::cap_exclusion` << [22_caps/1_windows::def::detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data), [22_caps/1_windows::def::cap](../22_caps/1_windows.md#22_caps/1_windows::def::cap), [22_caps/1_windows::def::small_images](../22_caps/1_windows.md#22_caps/1_windows::def::small_images), [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)

**Theorem (Exclusion of the volume cap).**
Assume the alternating diameter bound. For the detection data satisfying the small image condition we have, for all sufficiently large parameters,

$$
                     \mathcal A(b_0)<\frac{fK^{.7t}}{3W}.
$$

**Proof.**

1. **The return hypotheses.** Suppose the opposite inequality holds along a subsequence. By [choose](../22_caps/1_windows.md#22_caps/1_windows::lem::choose) take nested windows and by [joint](../22_caps/20_phases.md#22_caps/20_phases::prop::joint) take joint phase and column data. Use [masks](4_return.md#23_return/4_return::def::masks) and [layers](5_layers.md#23_return/5_layers::def::layers). The long model and the stable subset $B_2$ exist by [long](5_layers.md#23_return/5_layers::def::long) and [stable](5_layers.md#23_return/5_layers::lem::stable). By [endpoint](7_successor.md#23_return/7_successor::lem::endpoint) we have $i<\ell$. Take $\Sigma$ and $L_+$ from [crossing](7_successor.md#23_return/7_successor::def::crossing).

   We check the hypotheses of [return_data](../21_closures/10_return.md#21_closures/10_return::as::return_data) with balls $V_a=V'_{r_0a}$, model $\pi_+$ and table $B_2$. The parameters $s,d_0$ match [long](5_layers.md#23_return/5_layers::def::long), and $E=WK^t$, $W_+=K^{.5-496.5t}$. The required bounds on $k,f,\Gamma$ follow from [detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data) and [windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows). The model has the prescribed radius, error and dimension by [long](5_layers.md#23_return/5_layers::def::long). Also

   $$
          \log R_0\le WK^{11t},\qquad
          B_2\cup D(B_2)\subseteq\mathcal D\subseteq\Sigma\subseteq V_{2R_0}.
   $$

   The table is pairwise commuting, stable at $\xi$ on $V_{X^{C_{\rm mod}}}$ and has log size at least $\Gamma/(5E)$. The image conditions for all tuples including $1$ hold by [images](#23_return/8_crossing::lem::images).

2. **The volume estimates.** The soluble bound on $V_{R_l}$ is part of [windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows). To check the other volume bound fix $c>0$ and $1\le m\le\lceil e^{3W_+}\rceil$. Choose $c'\ge c+5$. Since $r_0\le Q\le\exp(K^{.5+230t})$,

   $$
         r_0\left\lceil\exp\!\big(c(K^{.5+310t}+W_+\log(2m))\big)\right\rceil
                                                \le B_{c'}(m).
   $$

   Indeed $\log r_0+\log 2=o(K^{.5+310t})$ and the coefficient of $W_+\log(2m)$ on the right in the exponent is at least $c'$. As $m\le\exp(c'W_+)$, [detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data) bounds the log size by $O_c(f\sqrt{2m})$, as required.

3. **The last conjugacy class.** Now [soluble_closure](../21_closures/10_return.md#21_closures/10_return::thm::soluble_closure) gives $1\ne z\in\Sigma^s$ whose normal closure in $L_+$ is soluble. We have $z\in V_{2sR_0}\subseteq V_L$ and $3L<R_l$ by [scales](2_blocks.md#23_return/2_blocks::lem::scales) and [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons). Consider the map $x\mapsto z^x$ on $L_+\cap V_L$. Its image lies in the soluble normal closure intersected with $V_{3L}$ and has log size at most $2\Gamma$.

   Each fiber, after left division by one of its elements, lies in $C_T(z)\cap V_{2L}$ and has log size at most $2\Gamma$. Both bounds use [windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows). Thus $h(L_+\cap V_L)\le4\Gamma$, contradicting the defining increase in [crossing](7_successor.md#23_return/7_successor::def::crossing). $\blacksquare$
