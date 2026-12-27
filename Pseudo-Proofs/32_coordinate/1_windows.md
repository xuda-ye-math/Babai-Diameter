---
namespace: 32_coordinate/1_windows
imports:
  - ../1_foundations/1_notation.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/3_records.md
  - ../31_models/1_data.md
---

# Windows for the middle and large volumes

We next handle the two ranges above the small initial volume. First we estimate the intersection with a soluble coset in the full action. Then we pass to a single simple group where both tests on matrix coefficients will be made.

---

<a id="32_coordinate/1_windows::def::ranges"></a>`def::ranges` << [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Definition (Two remaining ranges).**
Suppose $k>K^{.5+100t}$. Set

$$
 \begin{array}{c|c|c|c}
      &\text{condition}&a&c\\ \hline
   \text{middle}& k\le(\log X)^{.75+400t} &\delta+40t&\delta+20t\\
   \text{large}& k>(\log X)^{.75+400t}&.5+290t&.5+200t
 \end{array}
$$

For this argument put $e(b)=\lceil\exp K^b\rceil$ and

$$
 \begin{gathered}
      s_{\rm nat}=e(a),\qquad r=e(a+2t),\qquad
      l=\lfloor\exp K^{a+11t}\rfloor,\qquad
      V=e(a+12t),\\
      E=e(a+13t),\qquad T_0=e(a+17t),\qquad P_0=e(\delta+10t).
 \end{gathered}
$$

Use either a current action with $f\ge h e^{-4L_-}$ or, for $n\le e^{10w}$, the parent itself. In the parent case use $Y=\Sigma=S$, $f=h$, $A=A_0=P$, $C_s=B_s$, with identity label map and identity projection $\pi$. There is then one coordinate, the parent, with $\Omega=S$. In both cases put

$$
              \Lambda=\pi(A_0),\qquad \mathcal V_s=\pi(C_{2s}).
$$

In the current action $\pi$ denotes projection to the slow factors. We refer to the two cases as the action and parent cases.


---

<a id="32_coordinate/1_windows::lem::sizes"></a>`lem::sizes` << [def::ranges](#32_coordinate/1_windows::def::ranges), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost), [31_models/1_data::as::entry](../31_models/1_data.md#31_models/1_data::as::entry)

**Lemma (Volumes and lengths).**
In both cases $\log f=k+O(L)$ and $E_{\rm rec}+K e^{7w}+K T_0=o(f K^{-b})$ for every fixed $b>0$. Each retained coordinate gives the hypotheses of [entry](../31_models/1_data.md#31_models/1_data::as::entry). Also

$$
 \begin{gathered}
   \log|\mathcal V_1|\ge f-o(f K^{-b}),\qquad
   2s_{\rm nat}^5<r,\quad e^w V\le E,\quad
   8L'T_0<U,\quad 2MT_0<\mathcal M,\quad 3E<u_* .
 \end{gathered}
$$

In the parent case $\log|B_E|=(1+o(1))h$.

**Proof.**
The upper estimate for $\log f$ follows from $|\Sigma|\le|B_{X^F}|$ and [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison). The lower one holds by the requirement on $f$. In both ranges $L=o(k)$, $h>e^L$ and $K^{a+17t}=o(k)$, giving the cost bound by [cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost) and the hypotheses on $f$ for a retained coordinate. The label group modulo $A_0$ has log order $O(K e^w)$ by [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size) and [Kohl](../references.md#references::ref::Kohl). Left divide the largest outer class in $\Sigma$ by one of its members, and project. By [fibers](../25_comparison/3_records.md#25_comparison/3_records::cor::fibers) projection costs at most $O(E_{\rm rec})$ in log size. Both costs vanish in the parent case.

The length comparisons follow by comparing log powers, using $a>\delta$ and $a+17t\le.5+307t$. In the parent case we have $L\log E/K=O(K^{-195t})$ in either range. Apply [comparison](../25_comparison/1_weight.md#25_comparison/1_weight::lem::comparison) and use $S\subseteq B_E$. $\blacksquare$


---

<a id="32_coordinate/1_windows::lem::window"></a>`lem::window` << [def::ranges](#32_coordinate/1_windows::def::ranges), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/3_records::def::cost](../25_comparison/3_records.md#25_comparison/3_records::def::cost)

**Lemma (Short test interval).**
Suppose $\log|\Sigma^E|\le2f$. We can choose integers $z,v$ with

$$
 \begin{gathered}
     v=z e(c),\qquad v\le\exp K^{c+\tau},\qquad
        \tau=\begin{cases}10t&\text{in the middle range},\\
                            20t&\text{in the large range},
             \end{cases}\\
     f_*=\log|\mathcal V_z|\ge(1-o(1))f,\qquad
          \log|\mathcal V_v|=(1+o(1))f_*.
 \end{gathered}
$$

In particular $2v<s_{\rm nat}$, $e^w v<r$ and $z k^{100} P_0=o(v)$. Put $q=\lfloor v/100\rfloor$. In the middle range put $b_0=q$. In the large range put $b_0=z e(\delta+20t)$. We have $z k^{100}P_0=o(b_0)$ in either case.

**Proof.**
Take consecutive intervals of ratio $e(c)$ starting at $1$, with upper endpoint at most $\exp K^{c+\tau}$. There are $\gg K^\tau$ intervals. By [sizes](#32_coordinate/1_windows::lem::sizes) the ratio of final to initial log size is bounded since $2\exp K^{c+\tau}<E$. The least ratio of consecutive log sizes is $1+o(1)$. Use the corresponding interval. The remaining comparisons follow from $c+\tau<a$, $\delta+10t<c$ and $k\le K$. $\blacksquare$
