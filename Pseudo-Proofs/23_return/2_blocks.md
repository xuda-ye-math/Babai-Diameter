---
namespace: 23_return/2_blocks
imports:
  - ../22_caps/13_measurements.md
  - ../22_caps/18_nets.md
  - ../22_caps/19_width.md
  - ../22_caps/1_windows.md
  - ../22_caps/20_phases.md
  - 1_columns.md
---

# A restriction on any union of retained blocks

We work with the retained blocks<sup>[retained](1_columns.md#23_return/1_columns::def::retained)</sup> and the data of [output](../22_caps/20_phases.md#22_caps/20_phases::def::output). Write $h_*$ for any uniform upper bound $o(f/K^c)$ for every fixed $c>0$. Different instances of this bound can be added a fixed number of times. For $J$ a sum of retained blocks, write $r=\operatorname{rank}J$.

---

<a id="23_return/2_blocks::lem::high"></a>`lem::high` << [23_return/1_columns::def::retained](1_columns.md#23_return/1_columns::def::retained), [22_caps/13_measurements::def::shifts](../22_caps/13_measurements.md#22_caps/13_measurements::def::shifts)

**Lemma (The high spectral part).**
For any nonempty finite family of labels of group values in $V_\rho$, one can restrict at log cost at most $h_*+r e^{O(\mathcal H)}$ so that every retained pair $x,y$ satisfies

$$
        \|(\pi(x)-\pi(y)) E_0 J\|_2\ll e^{-\mathcal L_{1.48}}\sqrt r.
$$

**Proof.**
Assume $r>0$. Let $I$ consist of the $i$ in these blocks with $E_0 f_i=f_i$. With probability at least $1/2$ under the distribution of [shifts](../22_caps/13_measurements.md#22_caps/13_measurements::def::shifts),

$$
                    \sum_{i\in I}d_i(U)^2\le2r e^{-\mathcal L_{1.55}}
$$

by the retention criterion. For each such $U$,

$$
 \sum_{i\in I}
  \big(\|(I-E_h)U f_i\|^2+a_l(U f_i)^2\big)
     \ll r\left(e^{-\mathcal L_{1.55}}+
                 e^{-2\mathcal L_{1.53}}+l\zeta^2\right).
$$

For the first term commute $U$ past $E_h$ and use $\|(E_h-E_0)C\|_2\le e^{-\mathcal L_{1.53}}$. For the second term compare $L_{U f_i}$ with $\widehat U L_{f_i}\bar U^*$, whose distance to rank $l$ is at most $\sqrt l\zeta$ by [marking](1_columns.md#23_return/1_columns::lem::marking).

Use the event just obtained in [shifts](../22_caps/13_measurements.md#22_caps/13_measurements::def::shifts) on the given labels. This costs $O(f e^{-C_hW}+1)$ and provides a common unitary $U_0$ and, for each retained $x$, a unitary $U_x$ in the event with $\|U_x-U_0\pi(x)\|\le P^{-C}$.

Apply [vectors](../22_caps/18_nets.md#22_caps/18_nets::cor::vectors) with $A=R$, $b=\beta$, $\sigma$ the threshold for $E_h$ and $\epsilon=e^{-\mathcal L_{1.48}}$. For every $x$ record nearest net points for $U_x f_i$, $i\in I$. Each record costs at most

$$
      O(l\beta^2\sigma^{-2}\epsilon^{-2}\log(2d))\le e^{O(\mathcal H)} .
$$

The aggregate squared error is $O(r\epsilon^2)$, since the preceding squared error estimate times $1+\beta/\sigma^2$ is $o(r\epsilon^2)$ by [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons) and [scales](1_columns.md#23_return/1_columns::def::scales). Keep a largest common class and remove the common left multiplier $U_0$, adding error at most $2P^{-C}\sqrt r$. This gives the claim. $\blacksquare$

---

<a id="23_return/2_blocks::prop::columns"></a>`prop::columns` << [23_return/1_columns::def::retained](1_columns.md#23_return/1_columns::def::retained), [22_caps/20_phases::def::output](../22_caps/20_phases.md#22_caps/20_phases::def::output)

**Proposition (All columns in the selected blocks).**
There is a fixed $C_w\ge1$ such that for every $J$ and every nonempty family with group values in $V_\rho$, a nonempty subfamily at log cost at most

$$
                         h_*+r e^{C_w\mathcal H}
$$

has

$$
                   \|(\pi(x)-\pi(y))J\|_2\le e^{-\mathcal L_{1.4}}\sqrt r
$$

for all pairs of its values $x,y$.

**Proof.**
First use [high](#23_return/2_blocks::lem::high). Next use [width](../22_caps/19_width.md#22_caps/19_width::prop::width) for the indices $a$ with $P_a J\ne0$. They are nonexceptional by construction and there are at most $r$ of them, since $P_a,J$ are coordinate projections in the original basis. Write $M=\pi(x)-\pi(y)$ on the resulting restriction. By $B'_a=B'_aP_a$ and orthogonality of the input blocks,

$$
                     \|MB'J\|_2\le e^{-\mathcal L_{1.55}}\sqrt r .
$$

The selected error bounds imply

$$
              \|E_h V J-E_0 J V J\|_2\le e^{-\mathcal L_{1.525}}\sqrt r.
$$

Indeed $\|(I-J)VJ\|_2\le e^{-\mathcal L_{1.53}}\sqrt r$ by comparing $V$ with $\mathscr P(V)$. After this replacement $\|(E_h-E_0)J\|_2\le e^{-\mathcal L_{1.53}}\sqrt r$ is multiplied by at most $\|V\|\le e^{100W}$. Consequently [high](#23_return/2_blocks::lem::high) yields $\|M E_h VJ\|_2\le e^{-\mathcal L_{1.47}}\sqrt r$.

On the range of $J$ take

$$
                    A_J=\sum_{C\le J} C(I-Z-FV)C .
$$

Its distance from the identity of that space is at most $1/5$ by the two operator norm tests, so the inverse there has norm at most $5/4$. Extend by zero on the orthogonal complement. Since $\Pi J=J$,

$$
 \|(B'+E_h V)J-A_J\|_2
      =\|(I-Z-FV)J-A_J\|_2\le 2e^{-\mathcal L_{1.53}}\sqrt r
$$

by the selected errors for $Z,FV$. Thus $\|MA_J\|_2$ is bounded by the sum of the preceding bounds, with the last one multiplied by two. Right multiplication by the inverse gives the conclusion by [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons). This also covers $J=0$ by taking the whole family. $\blacksquare$

---

<a id="23_return/2_blocks::def::return_scales"></a>`def::return_scales` << [23_return/1_columns::def::scales](1_columns.md#23_return/1_columns::def::scales), [23_return/1_columns::def::retained](1_columns.md#23_return/1_columns::def::retained)

**Definition (Displacement scales).**
Select $C_{\rm sep}>C_w+1$ with $C_w$ from [columns](#23_return/2_blocks::prop::columns). Put

$$
 \begin{gathered}
      s_c=\sqrt d\,e^{-C_{\rm sep}\mathcal H},\qquad
      N_{\rm av}=L_1=\lceil e^{\mathcal L_{1.2}}\rceil,\qquad
      L_z=\lceil e^{18\mathcal L_{1.54}}\rceil,\qquad
      R_{\rm ret}=\lceil e^{WK^{12t}}\rceil.
 \end{gathered}
$$

For a sum $J$ of retained blocks define

$$
     r_J(x)=\|(\pi(x)-I)J\|_2,\qquad
     \mathcal P_J(M)=\sum_{C\le J} CMC,\qquad
     D_J(G)=\mathbb E r_J(G)^2
$$

for group elements and group-valued random variables in the model domain.

---

<a id="23_return/2_blocks::lem::scales"></a>`lem::scales` << [def::return_scales](#23_return/2_blocks::def::return_scales), [22_caps/1_windows::def::windows](../22_caps/1_windows.md#22_caps/1_windows::def::windows)

**Lemma (Costs at the displacement threshold).**
For each fixed $c>0$ we have

$$
 \begin{gathered}
   100 N_{\rm av}(L_z r_*+v^c R_{\rm ret})\le L,\qquad
   v^c R_{\rm ret}\le\rho,\qquad
   P^{-1}d=o(s_c^2),\qquad 2\sqrt{R_b}=o(s_c).
 \end{gathered}
$$

For any sum $J'$ of retained blocks with rank at most $R_b N_{\rm av} v^c s_c^2$, a nonempty family in $V_\rho$ can be restricted at log loss at most $h_*$ to have

$$
                \|(\pi(x)-\pi(y))J'\|_2=o(s_c)
$$

for all remaining pairs.

**Proof.**
The logarithms of the terms in the first radius comparison are bounded by $O(\mathcal L_{1.54}+WK^{12t}+cK^{.03t})=o(\log L)$. The second follows similarly. The other two comparisons follow from $\mathcal H=o(\min(\log P,\log d))$ in [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons). Apply [columns](#23_return/2_blocks::prop::columns). The rank cost is at most

$$
       d\exp\big((C_w-2C_{\rm sep})\mathcal H+O(W+\mathcal L_{1.2}+cK^{.03t})\big)
                        =o(f/K^b)
$$

for each fixed $b>0$ by [comparisons](../22_caps/1_windows.md#22_caps/1_windows::lem::comparisons). The diameter estimate follows from $e^{-\mathcal L_{1.4}}\sqrt{R_b N_{\rm av} v^c}=o(1)$. $\blacksquare$

---

<a id="23_return/2_blocks::lem::averaging"></a>`lem::averaging` << [def::return_scales](#23_return/2_blocks::def::return_scales)

**Lemma (Conjugation and off-block terms).**
There is a random product $z$ of at most $L_z$ elements of $B\cup\mathcal Z$ with the following property. Take any $G$ supported in $V_L$, independent of $z$, with $D_J(G)\le N_{\rm av}v^c s_c^2$ for a fixed $c>0$. For $G'=zGz^{-1}$ and $w'=\mathbb E\pi(G')J$ we have uniformly

$$
          D_J(G')\le D_J(G)+o(s_c^2),\qquad
                        \|w'-\mathcal P_J(w')\|_2=o(s_c).
$$

**Proof.**
For each test $b$ from [partition](1_columns.md#23_return/1_columns::lem::partition) choose an independent uniform integer $n_b\in\{0,\ldots,l_z-1\}$ with $l_z=\lceil\tau^{-14}\rceil$. Let $z$ be the product of $b^{n_b}$ in a fixed order and use the corresponding diagonal unitary $D_z$ formed from the $D_b$. The length is at most $e^{3\mathcal L_{1.54}} l_z\le L_z$.

By model multiplication and the diagonal approximation, $\pi(G')$ differs from $D_z\pi(G)D_z^*$ by at most $P^{-55}$ in operator norm. Indeed $L_z=P^{o(1)}$ and $L+2L_z r_*<R_l$. As $D_z$ commutes with $J$, this changes the expected squared displacement by at most $O(P^{-55}d)=o(s_c^2)$.

Write $w=\mathbb E\pi(G)J$. By Jensen, $\|w-J\|_2\le\sqrt{N_{\rm av}v^c}\,s_c$. In the original diagonal basis consider entries of $w-J$ whose column belongs to $J$ and whose row is outside that column's block.

By retention the column is outside the boundary set, so the phases on these two indices differ by $\gg\tau^{10}$ at some test. The average conjugation multiplier on this entry is at most $O(\tau^{-10}/l_z)$ in modulus by the finite geometric sum for that test and independence. All columns outside $J$ are zero. Consequently

$$
          \|w'-\mathcal P_J(w')\|_2
             \ll P^{-55}\sqrt d+
                     \frac{\tau^{-10}}{l_z}\sqrt{N_{\rm av}v^c}\,s_c=o(s_c).
$$

This estimate uses the displacement of the mean from $J$, which is controlled by the energy hypothesis. $\blacksquare$
