---
namespace: 15_windows/1_scales
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../2_models/7_compression.md
  - ../5_diameter/2_socle.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/1_generation.md
  - ../11_residuals/3_normal.md
  - ../11_residuals/4_tests.md
  - ../12_states/1_state.md
  - ../12_states/3_disjoint.md
---

# Two word balls for small tables

In a state with a small table we use a second, wider word ball to bound the length needed for lifts. Its radius is chosen from an extremum over subgroups, before the table used in the transition is known.

---

<a id="15_windows/1_scales::as::low"></a>`as::low` << [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Assumption (Volume bounds for a small table).**
Assume a state satisfying the query bound with

$$
              \log R\le b<b_*,\qquad h(A^R)\le2b,\qquad h(A^{W^{300}})\le(1+1/j)b .
$$

For word balls in this chapter use $V_s=A^{\lfloor s\rfloor}$, with $A^0=\{1\}$. They are increasing balls since the sum of floors is at most the floor of the sum. The length in $A$ is distinct from original length in the state.

---

<a id="15_windows/1_scales::def::candidates"></a>`def::candidates` << [as::low](#15_windows/1_scales::as::low), [11_residuals/1_generation::def::residual](../11_residuals/1_generation.md#11_residuals/1_generation::def::residual), [5_diameter/2_socle::def::socle](../5_diameter/2_socle.md#5_diameter/2_socle::def::socle)

**Definition (Subgroups and a maximum over their socles).**
Consider all

$$
 C=C^{-1}\ni1,\qquad C\subseteq A^R,\qquad J=\langle C\rangle\in\mathcal C .
$$

For each put $F=J/\operatorname{Rad}J$ and $E=\operatorname{Soc}F$. Let $H_*$ be the maximum of $\log_2|T|$ over all nonabelian simple factors $T$ of these socles that are not isomorphic to any alternating group. Take $H_*=0$ for an empty list. Set

$$
             t=\max\{\ell^2,H_*^{2/5}\},\qquad L=\lceil e^t\rceil .
$$

---

<a id="15_windows/1_scales::lem::room"></a>`lem::room` << [def::candidates](#15_windows/1_scales::def::candidates), [11_residuals/4_tests::def::radii](../11_residuals/4_tests.md#11_residuals/4_tests::def::radii), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready)

**Lemma (Bounds on the wider radius).**
Uniformly over the candidates,

$$
       h(F)\ll W^2\log(2W),\qquad H_*\ll W^2\log(2W),
       \qquad t\le W^{.95},\qquad R<L<L+2b_0\le U_* .
$$

**Proof.**
Since $A^R\subseteq D_R$, [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) gives representatives of original length at most $2P^5$ for all elements of $C$. Now [radical_bound](../11_residuals/3_normal.md#11_residuals/3_normal::lem::radical_bound) gives the first bound and $T$ is a section of $F$, giving the second. Thus $t\ll\ell^2+W^{4/5}(\log(2W))^{2/5}\ll W^{.9}$. As $\log R\sim j\ell=o(\ell^2)$, $\log U_*\sim W\ell$ and $b_0=\lceil W^5\rceil$, the remaining inequalities follow. $\blacksquare$

---

<a id="15_windows/1_scales::as::windows"></a>`as::windows` << [as::low](#15_windows/1_scales::as::low), [def::candidates](#15_windows/1_scales::def::candidates), [12_states/3_disjoint::def::disjoint](../12_states/3_disjoint.md#12_states/3_disjoint::def::disjoint)

**Assumption (The two word balls after testing).**
Assume in addition

$$
               h(A^L)\le b L^{1/\ell}
$$

and that no pair $x,y\in A^L$, including $x=y$, is disjoint in $Q$.

---

<a id="15_windows/1_scales::lem::models"></a>`lem::models` << [as::windows](#15_windows/1_scales::as::windows), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/2_displacement::def::regular](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::regular), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready)

**Lemma (Two compressions of a regular representation).**
For $N_0\in\{R,L\}$ put $h_{N_0}=h(A^{N_0})$ and

$$
        q_{N_0}=\left\lfloor N_0^{1/4000000}\right\rfloor^{1000}
                  \sim N_0^{1/4000}.
$$

On $A^{q_{N_0}}$ there is a local unitary model $\pi_{N_0}$ of dimension $d_{N_0}$ with error at most $q_{N_0}^{-9}$. Every nonidentity value has operator distance at least $5\cdot10^{-5}$ from every unit scalar. It is the polar compression of a true unitary representation to a projection whose commutators with the representation on this ball have operator norm at most $q_{N_0}^{-6}$. The distance from the compression before taking polar factors is at most $q_{N_0}^{-12}$. Moreover,

$$
            d_R\ll b/(j\ell),\qquad
            \log(2d_L)\ll\sqrt j\,\ell+t/\ell .
$$

**Proof.**
By [low](#15_windows/1_scales::as::low) and [windows](#15_windows/1_scales::as::windows),

$$
 \log(2h_R)\le\sqrt j\,\ell+O(1)=o(\log R),\qquad
 \log(2h_L)\le\sqrt j\,\ell+t/\ell+O(1)=o(\log L).
$$

Here $\ell^2\le t$ and $j\le\sqrt{\log\ell}$. By [room](#15_windows/1_scales::lem::room) and [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives), every member of $A^L$ has original length at most $2P^5$. Thus [exclusion](../11_residuals/3_normal.md#11_residuals/3_normal::thm::exclusion) prevents any nontrivial normal subgroup of $Q$ from lying in either ball. The centralizer condition follows from the absence of disjoint pairs by [disjoint](../12_states/3_disjoint.md#12_states/3_disjoint::def::disjoint). Part 2 of [local_model](../2_models/7_compression.md#2_models/7_compression::thm::local_model) now gives the models with $d_{N_0}\ll1+h_{N_0}/\log N_0$. Substitution, using $b\ge\log R\sim j\ell$, proves both dimension estimates. $\blacksquare$
