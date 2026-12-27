---
namespace: 23_return/5_layers
imports:
  - ../14_extremum/1_dimension.md
  - ../20_rectangles/2_stability.md
  - ../22_caps/1_windows.md
  - ../22_caps/20_phases.md
  - ../22_caps/7_activity.md
  - ../6_diameter/1_record.md
  - ../7_local/3_chains.md
  - 1_columns.md
  - 2_blocks.md
  - 4_return.md
---

# The first increase in subgroup volume

Assume the alternating diameter bound<sup>[alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating)</sup>. Use detection data, nested windows, joint phase and column data, and deletion of the retained blocks<sup>[detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data), [windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows), [output](../22_caps/20_phases.md#22_caps/20_phases::def::output), [masks](4_return.md#23_return/4_return::def::masks)</sup>. Keep $X,K$ for the long model and $\pi$ for the short model. Group calculation is always in $T$. In particular $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$.

---

<a id="23_return/5_layers::def::long"></a>`def::long` << [22_caps/1_windows::def::detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data), [22_caps/1_windows::def::windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows)

**Definition (Long model parameters).**
Choose an integer $C_0\ge10000$ from [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections), and a fixed integer $C_{\rm mod}\ge10C_0+10^{13}\gamma^{-2}$. Use the local model $\pi_+$ on $V_{X^{C_{\rm mod}+400}}$, and put

$$
  \xi=\frac{f}{4k^2},\qquad
  s=\lceil e^{K^{.015t}}\rceil,\qquad d_0=\lceil K^{.009t}\rceil,\qquad
                  n_0=\lceil 10^6\gamma^{-2}K\rceil .
$$

This restriction of $\pi_+$ is available if $C\ge C_{\rm mod}+401$, since $r_0\le Q=X^{o(1)}$. Its dimension satisfies $d_+\le X^3$ and $\log^+(d_+/f)=o(W_+)$ by $\log f=o(K)$ and $\delta+2.1t<\delta+3.5t$. We have $s^{10}+n_0^{10}=o(v)$.

---

<a id="23_return/5_layers::lem::stable"></a>`lem::stable` << [def::long](#23_return/5_layers::def::long), [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable), [23_return/4_return::def::masks](4_return.md#23_return/4_return::def::masks)

**Lemma (An initial table stable on the long ball).**
There is a nonempty subset $B_2\subseteq B$ with $h(B_2)\ge\Gamma/(5E)$, stable at cost $\xi$ on $V_{X^{C_{\rm mod}}}$, such that $\partial B_2$ centralizes $\mathcal D$ and every $F_0(R)$ for $1\le R\le R_{\rm ret}$. Also $B_2\cup\partial B_2\subseteq\mathcal D$.

**Proof.**
Use [initial](1_columns.md#23_return/1_columns::lem::initial) for $B_1$ of log size at least $\Gamma/(4E)$. The initial centralization applies since $s_c=o(\sqrt d)$ and $2R_{\rm ret}<R_l$. Apply [stable_subtable](../20_rectangles/2_stability.md#20_rectangles/2_stability::lem::stable_subtable) to this commuting table in the long model at radius $X^{C_{\rm mod}}$ and cost $\xi\gg K^3$. The log loss is

$$
    O_\gamma(\xi(1+\log(2+d_+/\xi)))\ll_\gamma \xi K^{\delta+2.2t}=o(\Gamma/E).
$$

Indeed the ratio of the last power bound to $\Gamma/E$ is at most a constant times
$\mathcal H K^{\delta+1.5t}/k^2=o(1)$ by $\mathcal H K^{500t}=o(k)$ and $k>K^{.75+400t}$. This gives $B_2$. Membership in $\mathcal D$ follows from [activity](../22_caps/7_activity.md#22_caps/7_activity::def::activity). $\blacksquare$

---

<a id="23_return/5_layers::def::layers"></a>`def::layers` << [def::long](#23_return/5_layers::def::long), [23_return/4_return::def::masks](4_return.md#23_return/4_return::def::masks), [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable)

**Definition (Two systems of subgroups).**
Choose $B_2$ as in [stable](#23_return/5_layers::lem::stable) and $1\ne p_0\in\partial B_2$. Define

$$
       H_j=\langle\mathcal D,F_j(R_0)\rangle,\qquad
       i=\max\{0\le j\le\ell:h(H_j\cap V_L)\le4\Gamma\}.
$$

The choice of $p_0$ is possible by [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons). The maximum exists since $H_0\le C_T(p_0)$, $p_0\in V_{r_*}$ and $L<R_l$. Among $\lceil EK^{8t}\rceil$ consecutive intervals of ratio $2v$ starting at $2vR_0$, choose one with minimum increase of $h(H_i\cap V_{\cdot})$. Write its left endpoint as $R_*$. For $0\le j\le i$ put

$$
 \begin{gathered}
    F'_j=H_i\cap F_j(R_*),\qquad H'_j=\langle\mathcal D,F'_j\rangle,\\
    N'_j=\langle p_0^{H'_j}\rangle,\qquad
    P'_j=Z(N'_j),\qquad
    \mathcal U_j=(\{p_0\}\cup F'_j)\cap(P'_j\setminus\{1\}).
 \end{gathered}
$$

Here $P'_j$ is abelian and normal in $H'_j$. Both systems of generated subgroups are increasing with $j$, with $H_j\le H'_j\le H_i$ for $0\le j\le i$, in particular $H'_i=H_i$.

---

<a id="23_return/5_layers::lem::both"></a>`lem::both` << [def::layers](#23_return/5_layers::def::layers), [23_return/2_blocks::def::return_scales](2_blocks.md#23_return/2_blocks::def::return_scales)

**Lemma (Both choices for the return).**
The radius $2vR_*$ is at most $R_{\rm ret}$ and $\Gamma/\log L_1=o(m_1)$. In [overlap](4_return.md#23_return/4_return::lem::overlap) we may use either of

$$
          (\mathfrak A,R,m)=(T,R_0,m_0),\qquad
          (\mathfrak A,R,m)=(H_i,R_*,m_1)
$$

with every $0\le j\le\ell$.

**Proof.**
The last endpoint of the intervals defining $R_*$ has logarithm at most

$$
           WK^{11t}+O(E K^{8t}K^{.03t})<WK^{12t}.
$$

It is less than $L$. Hence by the defining bound on $H_i$ the selected increase is at most $4\Gamma/(EK^{8t})=o(m_1)$. The increase needed in $T$ is at most $m_0 K^{-t}$ by [windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows). Both $m_0,m_1$ exceed $f/K^3$ by [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons), and $\log L_1=\log N_{\rm av}\ge E K^{20t}$. Thus $\Gamma/\log L_1=o(m_1)$ and

$$
                 3f\log v=o(m_0\log N_{\rm av}),\qquad
                 4\Gamma\log v=o(m_1\log N_{\rm av}).
$$

Since $h(V_L)\le h(V'_Q)\le3f$ and $\mathcal D\subset H_i$, the hypotheses hold. $\blacksquare$

---

<a id="23_return/5_layers::lem::truncate"></a>`lem::truncate` << [def::layers](#23_return/5_layers::def::layers)

**Lemma (Centralizing a short automorphism orbit).**
Let $\Psi$ be a symmetric set of automorphisms containing $1$, either $\Omega$ or the conjugations by a symmetric set in $V_{2 R_{\rm ret}}$ containing $1$. If $u\in V_{2 R_{\rm ret}}$ commutes with every $\psi(p_0)$ for $\psi\in\Psi^{n_0}$ then $u$ centralizes the entire $\langle\Psi\rangle$-orbit of $p_0$.

**Proof.**
Each automorphism increases a radius $a\ge1$ in $V_a$ by at most $4R_{\rm ret}+c_0$, by the ball product rule or the external action in [detection_data](../22_caps/1_windows.md#22_caps/1_windows::def::detection_data). Hence all images of $u,p_0$ by words of length at most $2X+2+n_0$ lie in $V_{X^3}$.

Let $M_l$ centralize the orbit of length at most $l$, that is, $M_l=\bigcap_{\psi\in\Psi^l} C_T(\psi(p_0))$. Apply [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) with both test and witness radii $X^3$ and model $\pi_+$. The required radius $10X^3(1+\lceil10^4\gamma^{-2}\log(2d_+)\rceil)$ is covered.

If at every $0\le l<n_0$ the intersection of $M_l$ with $V_{X^3}$ decreased strictly at $l+1$, one new test from each step witnessing that decrease would give a strict chain of length $n_0$, impossible since $d_+\le X^3$. Fix $l$ at which these intersections agree.

Every element of $M_l\cap V_{X^3}$ therefore belongs to $M_{l+1}$, so all its images by $\Psi$ belong to $M_l$. Starting at $u$, all its images up to length $2X+2$ remain in $M_l$ by the radius bound. In particular $u$ centralizes the orbit of $p_0$ up to that length, by symmetry.

The subgroups generated by the successive orbit sets stabilize by this length since each strict increase at least doubles the order and $\log|T|\le X$. At equality the subgroup is invariant under $\Psi$ and contains the whole orbit. $\blacksquare$
