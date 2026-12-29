---
namespace: 15_windows/3_narrow
imports:
  - ../1_foundations/1_notation.md
  - ../3_sections/1_setup.md
  - ../5_diameter/2_socle.md
  - ../6_local/1_averages.md
  - ../6_local/2_trace.md
  - ../7_soluble/1_tables.md
  - ../7_soluble/2_visible.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/1_generation.md
  - ../12_states/1_state.md
  - ../13_charges/6_decreases.md
  - 1_scales.md
  - 2_lifts.md
---

# Controlling the loss in a narrow word ball

---

<a id="15_windows/3_narrow::def::narrow"></a>`def::narrow` << [15_windows/1_scales::as::windows](1_scales.md#15_windows/1_scales::as::windows), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Definition (Parameters for a narrow ball).**
Use the model $\pi_R$ of [models](1_scales.md#15_windows/1_scales::lem::models). Set

$$
  d=d_R,\qquad w=\log(2b/\log 2),\qquad
  u=j^{3/4}\ell,\qquad Z_0=2^{\lceil u\rceil},\qquad Z=Z_0^{300}.
$$

---

<a id="15_windows/3_narrow::lem::narrow_bounds"></a>`lem::narrow_bounds` << [def::narrow](#15_windows/3_narrow::def::narrow), [15_windows/1_scales::as::low](1_scales.md#15_windows/1_scales::as::low)

**Lemma (Available lengths and dimension).**
The assumptions on $u$ in [local_parameters](2_lifts.md#15_windows/2_lifts::lem::local_parameters) hold with $N_0=R$. Moreover

$$
 w\longrightarrow\infty,\qquad
 w=O(\sqrt j\,\ell)=o(\log Z_0),\qquad
 d\ll b/(j\ell),\qquad d w=o(b).
$$

**Proof.**
The first two assertions use $\log R\le b<b_*$ and $j\to\infty$. Since $h_R\le2b$, $\log(2h_R)=O(w)$. By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), $\log\log P\sim\ell=o(u)$ and $u=o(\log R)$, with $u\le W$ eventually. By [models](1_scales.md#15_windows/1_scales::lem::models) the dimension has the indicated bound, hence $dw/b=O(1/\sqrt j)$. $\blacksquare$

---

<a id="15_windows/3_narrow::lem::loss"></a>`lem::loss` << [def::narrow](#15_windows/3_narrow::def::narrow), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [3_sections/1_setup::as::local_data](../3_sections/1_setup.md#3_sections/1_setup::as::local_data), [6_local/2_trace::def::trace_gap](../6_local/2_trace.md#6_local/2_trace::def::trace_gap)

**Lemma (A fibre estimate with two choices of model).**
Let $c\ge1$ be fixed and put $s=Z_0^{c+2}$. For any nonempty $T\subseteq V_{Z_0^c}$ and $L_T=\langle T\rangle$ we have

$$
        h(T)-h(\rho_{L_T}(T))\ll d\log(2d)=o(b).
$$

If a model of dimension at most $3d$ satisfies the local matrix data with parameter $Z$, separation $10^{-5}$ and a fixed trace gap $\gamma>0$ on $V_{s Z^{300}}$, then

$$
        h(T)-h(\rho_{L_T}(T))
             \ll_\gamma d+w^2\log(2w)=o(b/w).
$$

**Proof.**
Take a largest fibre $T_0\subseteq T$ under $\rho_{L_T}$ and put $C=T_0^{-1}T_0$. Thus $C\subseteq V_{2Z_0^c}\subseteq A^R$ by [narrow_bounds](#15_windows/3_narrow::lem::narrow_bounds) and [local_parameters](2_lifts.md#15_windows/2_lifts::lem::local_parameters). Since $\langle C\rangle$ is a subgroup of the kernel, [projection](../12_states/1_state.md#12_states/1_state::lem::projection) and [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality) put it in $\mathcal C$. This is a candidate as in [candidates](1_scales.md#15_windows/1_scales::def::candidates), so use its groups $J,F,E$.

Fix $a\in T_0$. Split $a^{-1}T_0\subseteq C$ by the image in $F$, and let $T_1$ be a largest part. The set $B=T_1^{-1}T_1$ lies in $C\cap\operatorname{Rad}J$ and has at least $|T_1|$ elements. Thus

$$
          h(T)-h(\rho_{L_T}(T))\le h(T_0)\le h(F)+h(B).
$$

By [narrow_bounds](#15_windows/3_narrow::lem::narrow_bounds) and [local_parameters](2_lifts.md#15_windows/2_lifts::lem::local_parameters), $B$ generates a soluble group of derived length at most $\lceil4\log_2 Z\rceil$. The original model $\pi_R$ satisfies [local_data](../3_sections/1_setup.md#3_sections/1_setup::as::local_data) for this $s,Z$. Hence [soluble_table](../7_soluble/1_tables.md#7_soluble/1_tables::lem::soluble_table) gives $h(B)\ll d$ in both cases.

By [short_lifts](2_lifts.md#15_windows/2_lifts::prop::short_lifts) there is a symmetric set $S_0\ni1$ of lifts onto $E$ of $C$-length $W^{O(1)}$. In $A$ these words have length at most $2Z_0^cW^{O(1)}\le s$ by $\ell=o(\log Z_0)$. The restriction to $\langle S_0\rangle$ has soluble kernel contained in $\operatorname{Rad}J$. By [local_parameters](2_lifts.md#15_windows/2_lifts::lem::local_parameters) again, the kernel has derived length at most $\lceil4\log_2 Z\rceil$.

Write $l$ for the number of factors of $E$. Apply [visible_size](../7_soluble/2_visible.md#7_soluble/2_visible::lem::visible_size), first with $\pi_R$, and in the second case with the given model. Both use the same volume bound. With [automorphisms](../11_residuals/1_generation.md#11_residuals/1_generation::lem::automorphisms) this gives

$$
 h(F)\le2h(E)+\log(l!)\ll
 \begin{cases}
 d\log(2d)&\text{in the first case},\\
 w^2\log(2w)&\text{in the second case}.
 \end{cases}
$$

Here $\log(6d)=O(w)$ by [narrow_bounds](#15_windows/3_narrow::lem::narrow_bounds), and if $E=1$ then $F=1$ by [socle](../5_diameter/2_socle.md#5_diameter/2_socle::def::socle). Combining the estimates proves the claims since $dw=o(b)$ and $w^3\log(2w)=o(b)$. $\blacksquare$

---

<a id="15_windows/3_narrow::def::effective"></a>`def::effective` << [def::narrow](#15_windows/3_narrow::def::narrow), [6_local/2_trace::def::trace_gap](../6_local/2_trace.md#6_local/2_trace::def::trace_gap), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Definition (The extra trace condition).**
Write $s_0=Z_0^4$ and $D_0'=s_0 Z^{300}$. The additional data are a local model $\tau$ on $V_{D_0'}$ of dimension $p_1\le3d$ with

$$
 \begin{gathered}
   \text{error}\le 10 Z^{-2000},\qquad
   p_1^{-1}|\operatorname{tr}\tau(x)|\le1-10^{-36}/4,\qquad
   \min_{|\zeta|=1}\|\tau(x)-\zeta I\|\ge 5\cdot10^{-5}
                               \quad(1\ne x\in V_{D_0'}).
 \end{gathered}
$$

Require a finite-dimensional unitary representation $\widehat U$ of $Q$ and a rank $p_1$ projection $\Pi$ supporting this model such that for $x\in V_{D_0'}$,

$$
 \|[\Pi,\widehat U_x]_{\rm add}\|\le 2q_R^{-6}+Z^{-1960},\qquad
 \|\Pi\widehat U_x\Pi-\tau(x)\|\le q_R^{-12}+Z^{-3920}.
$$

Here the model is extended by zero off the range of $\Pi$.

---

<a id="15_windows/3_narrow::prop::trace_or_step"></a>`prop::trace_or_step` << [def::effective](#15_windows/3_narrow::def::effective), [15_windows/1_scales::as::windows](1_scales.md#15_windows/1_scales::as::windows), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [13_charges/6_decreases::def::cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost)

**Proposition (Obtaining a trace gap or keeping a fixed fraction).**
Under the two word ball assumptions, at least one of the following holds.

1. There are data as in [effective](#15_windows/3_narrow::def::effective). The stronger estimate of [loss](#15_windows/3_narrow::lem::loss) holds for $c=2$.
2. There is a transition as in [centralizer](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer) with $r'=rR$, $\delta'\le\delta$ and $b'\ge b/3$. Its loss parameter can be taken to be zero.

**Proof.**
For the simultaneous tests fix $k_0=10^{12}$ and

$$
                      R'=D_0'(Z^2)^{10 k_0}.
$$

This is a fixed power of $Z_0$. By [narrow_bounds](#15_windows/3_narrow::lem::narrow_bounds) and [local_parameters](2_lifts.md#15_windows/2_lifts::lem::local_parameters), $R'+2<q_R$, $h(V_{R'})\le Z_0$ and the error of $\pi_R$ is at most $Z^{-2000}$. Also $3d\le Z^3$, since $\log(6d)=O(w)=o(\log Z_0)$. The scalar separation is given by [models](1_scales.md#15_windows/1_scales::lem::models). These verify the conditions of [averaging](../6_local/1_averages.md#6_local/1_averages::as::averaging) with parameter $Z^2$, output radius $D_0'$ and input radius $R'$. The output ball contains $A$, so has more than one element.

1. **Successful tests.**
   If the commutator condition in [tests](../6_local/2_trace.md#6_local/2_trace::as::tests) holds, apply [trace_gap](../6_local/2_trace.md#6_local/2_trace::thm::trace_gap) and [realization](../6_local/2_trace.md#6_local/2_trace::cor::realization). By [models](1_scales.md#15_windows/1_scales::lem::models) the original projection has commutator norm at most $q_R^{-6}$ on the entire input ball. This gives precisely [effective](#15_windows/3_narrow::def::effective). Also $10 Z^{-2000}\le Z^{-1000}$ for large $Z$, so we have the stronger case of [loss](#15_windows/3_narrow::lem::loss) at $s=s_0$.

2. **Failure of a test.**
   In the remaining case, take nonidentity $x_1,\ldots,x_{k_0},z\in V_{R'}$ violating the tests. In particular for each $g\in A$ fewer than $k_0/24$ of the $x_i$ fail to commute with $z^g$. Averaging over $i$ gives one $x_i$ commuting with $z^g$ for at least $23|A|/24$ values of $g\in A$. Each distinct successful conjugate lies in the first of the following sets, and its multiplicity is bounded by the size of the second,

   $$
                 C_Q(x_i)\cap V_{R'+2},\qquad C_Q(z)\cap V_2 .
   $$

   Indeed, two equal conjugates give a left difference of conjugators centralizing $z$. The larger set $T$ is symmetric, contains $1$ and has $h(T)\ge b/2-O(1)$.

   Since $R'=Z_0^{90004+6000k_0}$, the constant $c=90005+6000k_0$ gives $R'+2\le Z_0^c$. Use the first estimate of [loss](#15_windows/3_narrow::lem::loss) with this $c$, so $h(\rho_{\langle T\rangle}(T))\ge b/3$. The element centralized by $T$ belongs to $V_{R'}$, and $V_{R'+2}\subseteq A^R\subseteq D_R$. Hence [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives) gives original length at most $2P^5$. Apply [centralizer](../13_charges/6_decreases.md#13_charges/6_decreases::lem::centralizer) with $t=R$. The size bound gives the assertion about [cost](../13_charges/6_decreases.md#13_charges/6_decreases::def::cost). $\blacksquare$
