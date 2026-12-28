---
namespace: 22_return/5_layers
imports:
  - 1_columns.md
  - 2_blocks.md
  - 4_return.md
  - ../1_foundations/1_notation.md
  - ../6_diameter/1_record.md
  - ../7_local/2_trace.md
  - ../7_local/3_chains.md
  - ../19_caps/1_windows.md
  - ../21_decoding/6_phases.md
---

# A common local model for the return argument

---

<a id="22_return/5_layers::def::long"></a>`def::long` << [19_caps/1_windows::def::detection_data](../19_caps/1_windows.md#19_caps/1_windows::def::detection_data), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Definition (Second model at the return scale).**
In addition to the short model with parameter $f$ on $T$ take an integer $P$ with $e(.53)\le P\le e^K$. Suppose $h(V_{P^{500}})\le P$. Use a second local unitary model $\pi_+$ on $V_{P^{4C_{\rm soc}+1700}}$ with

$$
         d_+\le P^3,\qquad \log(2+d_+/f)=o(\log f),
$$

operator error $\le P^{-1000}$ and fixed trace gap $0<\gamma_+\le1/10$. Here $C_{\rm soc}$ is from [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small). The two models need only be defined on the indicated balls of the same group.

---

<a id="22_return/5_layers::def::layers"></a>`def::layers` << [def::long](#22_return/5_layers::def::long), [19_caps/1_windows::def::activity](../19_caps/1_windows.md#19_caps/1_windows::def::activity), [21_decoding/6_phases::def::output](../21_decoding/6_phases.md#21_decoding/6_phases::def::output), [22_return/2_blocks::def::return_scales](2_blocks.md#22_return/2_blocks::def::return_scales), [22_return/4_return::def::masks](4_return.md#22_return/4_return::def::masks)

**Definition (Layers and their central elements).**
Use joint data and fix $R$ from [overlap](4_return.md#22_return/4_return::lem::overlap). Choose $B_1$ from [initial](1_columns.md#22_return/1_columns::lem::initial) and $1\ne p_0\in\partial B_1$, possible since $h(B_1)\ge(1-o(1))b\to\infty$. For $0\le j\le\ell$ put

$$
 \begin{aligned}
  F_j&=F_j(R),\qquad H_j=\langle\mathcal D,F_j\rangle,\qquad
  N_j=\langle gp_0g^{-1}:g\in H_j\rangle,\\
  A_j&=Z(N_j),\qquad
  \mathcal U_j=(\{p_0\}\cup F_j)\cap(A_j\setminus\{1\}),\qquad
  n_0=\lceil10^6\gamma_+^{-2}K\rceil .
 \end{aligned}
$$

We have $p_0\in\mathcal D\subseteq V_{r_*}\subseteq V_R$ and the groups $H_j,N_j$ increase with $j$. In particular each $N_j\triangleleft H_j$ and $A_j$ is an abelian normal subgroup of $H_j$.

---

<a id="22_return/5_layers::lem::truncate"></a>`lem::truncate` << [def::layers](#22_return/5_layers::def::layers)

**Lemma (Truncation of an automorphism orbit).**
Take a symmetric set $\Psi$ of automorphisms of $T$, containing $1$, with $\psi(V_s)\subseteq V_{s+4R}$ for $s\ge1$. If $u\in V_{2R}$ commutes with all $\psi(p_0)$ for $\psi\in\Psi^{n_0}$, then it centralizes the full $\langle\Psi\rangle$-orbit of $p_0$.

**Proof.**
Apply [orbit_tests](../7_local/3_chains.md#7_local/3_chains::lem::orbit_tests) in $T\rtimes\langle\Psi\rangle$ with alphabet $\Psi$, initial test $p_0$, candidates $V_{P^3}\subseteq T$, $m=n_0$ and $L=2P$. Images of $u$ or $p_0$ through $2P+n_0$ steps stay in $V_{P^3}$ since $R,n_0=P^{o(1)}$.

All test and witness pairs lie in $T$. By [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) there are fewer than $n_0$ strict drops, since $256\gamma_+^{-2}\log d_+\le768\gamma_+^{-2}K<n_0$ and the second model covers radius $(2+4n_0)P^3$.

The products in the volume condition lie in $V_{2P^4}$, of log size at most $P<2P\log2$. By hypothesis $u$ passes every test, so it centralizes the full orbit. $\blacksquare$
