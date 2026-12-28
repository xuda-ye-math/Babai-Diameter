---
namespace: 21_decoding/5_width
imports:
  - 4_nets.md
  - ../1_foundations/4_spectral.md
  - ../19_caps/1_windows.md
  - ../20_measurements/1_translates.md
  - ../20_measurements/2_design.md
  - ../20_measurements/3_derivative.md
  - ../20_measurements/5_phase_samples.md
---

# Truncating the derivative and recording selected blocks

Use the derivatives and restrictions of [gradients](../20_measurements/3_derivative.md#20_measurements/3_derivative::def::gradients) and [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare), with the sampling parameters of [sampling_scale](../20_measurements/1_translates.md#20_measurements/1_translates::def::sampling_scale). Throughout, a uniform cost $h_*$ means a nonnegative bound which is $o(f/K^c)$ for every fixed $c>0$. It may be increased by a fixed polynomial in $K$ while retaining this property.

---

<a id="21_decoding/5_width::def::factors"></a>`def::factors` << [20_measurements/3_derivative::def::gradients](../20_measurements/3_derivative.md#20_measurements/3_derivative::def::gradients), [20_measurements/2_design::def::geometry](../20_measurements/2_design.md#20_measurements/2_design::def::geometry)

**Definition (Two factors of each derivative).**
For $\nu=(i,\mathcal B)$ write $A=A_\nu$ in the following definitions. Define $M_\nu:H\otimes\mathscr H\to H$ on pure tensors by

$$
                 M_\nu(v\otimes z)=(Az)v .
$$

Use $N_\nu$ obtained by replacing every singular value $s$ of $M_\nu$ by $\min(s,\lambda)$, where $\lambda=e^{\mathcal L_{1.47}}$. Define $J_\nu:H\to H\otimes\mathscr H$ by

$$
 \begin{aligned}
       J_\nu x&=\sum_a VP_a x\otimes A D_a
                                      &&(\mathcal B=\mathcal E),\\
       J_\nu x&=\sum_{a,b\sim a,h}e_{bh}\otimes A(VP_a x\otimes\bar e_{bh})
                                      &&(\mathcal B=\mathcal J).
 \end{aligned}
$$

Here $(e_{bh})_h$ is an orthonormal basis of $Q_bH$. The second expression is independent of these bases by the pairing of $e_{bh}$ and $\bar e_{bh}$. Put

$$
    B'=\sum_\nu N_\nu J_\nu,\qquad B'_a=B'P_a,\qquad
                                     Z=\Pi-V-B'.
$$

---

<a id="21_decoding/5_width::lem::truncate"></a>`lem::truncate` << [def::factors](#21_decoding/5_width::def::factors), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Truncation estimates).**
We have $M_\nu J_\nu=\sum_a B_{\nu a}$, $\|J_\nu\|\le e^{O(W)}$ and

$$
 \begin{gathered}
        \|B'\|+\|Z\|\le e^{\mathcal L_{1.49}},\qquad
        \|Z\|_1\le d/D_*+d e^{-\mathcal L_{1.46}},\\
    \|U N_\nu-N_\nu(U\otimes\widehat U)\|_2
                           \le\|[\widehat U,A_\nu]_{\rm add}\|_2
               \qquad(U\text{ unitary}).
 \end{gathered}
$$

**Proof.**
The product formula for $\mathcal E$ follows by applying $A_\nu$ twice. In the rectangle formula the value at $x$ is the sum of $A_\nu^2(VP_a x\otimes\bar e_{bh})$ contracted on the second factor with $\bar e_{bh}$. This is the partial trace in [gradients](../20_measurements/3_derivative.md#20_measurements/3_derivative::def::gradients).

For $\mathcal E$, factor $V\otimes I$ out of $J_\nu$ and use orthogonality of the $P_a$ and $\|A_\nu D_a\|_2^2\le r_b$ from [stationarity](../20_measurements/3_derivative.md#20_measurements/3_derivative::lem::stationarity). For $\mathcal J$, use Cauchy–Schwarz on the at most $r_b$ neighbors contributing at each $e_{bh}$. Then

$$
       \|J_\nu x\|^2\le r_b\sum_a q_{\nu a}\|P_a x\|^2
                             \le r_b^2\|x\|^2 ,
$$

where $q_{\nu a}$ is the squared norm sum of that lemma.

We have $\|M_\nu\|_2=\|A_\nu\|_2$ by rearranging entries, and for every unitary $U$,

$$
       \|U M_\nu-M_\nu(U\otimes\widehat U)\|_2
                              =\|[\widehat U,A_\nu]_{\rm add}\|_2 .
$$

Indeed, on $v\otimes z$ the difference is $((\widehat U A_\nu-A_\nu\widehat U)z)Uv$, so sum over orthonormal bases of $v$ and $z$. Truncation contracts the distance between $M_\nu$ and $U M_\nu(U\otimes\widehat U)^*$ in Hilbert–Schmidt norm. Apply the function $s\mapsto\max(-\lambda,\min(s,\lambda))$ to the self-adjoint dilations with the rectangular matrices in their upper right corners.

This gives the dilations of the truncated matrices by singular value decomposition. For any two self-adjoint matrices, summing the squared differences of their eigenvalues against the squared overlaps of their two eigenbases gives the squared Hilbert–Schmidt distance. A scalar function of Lipschitz constant one can only decrease that sum. This proves the commutator estimate.

The bound on $\|B'\|$ follows from the bound for $J_\nu$, the inequality $\|N_\nu\|\le\lambda$ and the number of terms from [stopping](../20_measurements/2_design.md#20_measurements/2_design::lem::stopping). Thus $Z=\Pi-V-B'$ has the stated operator bound as well. Also

$$
      \|M_\nu-N_\nu\|_1\le\lambda^{-1}\|M_\nu\|_2^2
                                  \le d e^{O(W)}/\lambda .
$$

Since $Z=L_0 V+\sum_\nu(M_\nu-N_\nu)J_\nu$ by [stationarity](../20_measurements/3_derivative.md#20_measurements/3_derivative::lem::stationarity), the trace norm estimate follows. $\blacksquare$

---

<a id="21_decoding/5_width::lem::commute"></a>`lem::commute` << [def::factors](#21_decoding/5_width::def::factors), [20_measurements/5_phase_samples::def::parameters](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::parameters)

**Lemma (Near commutation of the factors).**
If the unitary $U$ preserves every $P_a,Q_b$ and satisfies the last bound in [derivative_average](../20_measurements/3_derivative.md#20_measurements/3_derivative::lem::derivative_average), then

$$
      \|[U,V]_{\rm add}\|_2+\|[U,B']_{\rm add}\|_2+\|[U,Z]_{\rm add}\|_2
                                  \le e^{-\mathcal L_{1.63}}\sqrt d .
$$

In particular this holds for the restricted label differences in [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare). For such a difference replaced by the model of its group value the bound holds with $1.63$ replaced by $1.62$.

**Proof.**
Write $V^\sharp=UVU^*$, and $J_\nu^\sharp$ for $J_\nu$ at $V^\sharp$ keeping $A_\nu$ fixed. We compare $J_\nu^\sharp U$ to $(U\otimes\widehat U)J_\nu$. For $\mathcal E$ the discrepancy consists of terms

$$
         UVP_a x\otimes(A_\nu\widehat U-\widehat U A_\nu)D_a .
$$

On squaring the Hilbert–Schmidt norm the inputs for distinct $a$ are orthogonal. The result is bounded by

$$
      r_b D_*^2\|\mathcal E(V)\|\,
                             \|[A_\nu,\widehat U]_{\rm add}\|_2^2.
$$

For $\mathcal J$ use bases $Ue_{bh}$ in the expression for $J_\nu^\sharp$. Within each fixed input block the first tensor factors are orthonormal. Summing on basis vectors of $P_aH$ gives the bound $\|\mathcal J(V)\|\,\|[A_\nu,\widehat U]_{\rm add}\|_2^2$, since the sum of the outer products of $Ve\otimes\bar e_{bh}$ over the indicated bases and neighbors is $\mathcal J(V)$.

Next compare $J_\nu^\sharp$ to $J_\nu$. In the rectangle case the squared difference is given by the corresponding sum in [midpoint](../20_measurements/3_derivative.md#20_measurements/3_derivative::lem::midpoint). In the other case split first at $V^\sharp P_a x\otimes A_\nu D_a$ to get the squared norm bound

$$
   2r_b D_*^2\sum_a\|A_\nu(D_a(V^\sharp)-D_a)\|_2^2
                              +2r_b\|V^\sharp-V\|_2^2 .
$$

Use [midpoint](../20_measurements/3_derivative.md#20_measurements/3_derivative::lem::midpoint), [convex](../20_measurements/2_design.md#20_measurements/2_design::lem::convex) and [comparisons](../19_caps/1_windows.md#19_caps/1_windows::lem::comparisons) in these bounds. We obtain

$$
        \|J_\nu U-(U\otimes\widehat U)J_\nu\|_2^2
                                      \le d e^{-\mathcal L_{1.68}} .
$$

Multiply this error by $\lambda$ in norm, and use the commutator estimate of [truncate](#21_decoding/5_width::lem::truncate) with the bound for $\|J_\nu\|$ on its right. Summation over $\nu$ yields the assertion for $B'$. The bounds on $V$ and $Z$ follow from [midpoint](../20_measurements/3_derivative.md#20_measurements/3_derivative::lem::midpoint) and $Z=\Pi-V-B'$.

For the model replacement the change in each commutator is at most $2\varepsilon\sqrt d$ times the corresponding operator norm, negligible by [truncate](#21_decoding/5_width::lem::truncate) and [comparisons](../19_caps/1_windows.md#19_caps/1_windows::lem::comparisons). $\blacksquare$

---

<a id="21_decoding/5_width::prop::width"></a>`prop::width` << [def::factors](#21_decoding/5_width::def::factors), [20_measurements/5_phase_samples::def::parameters](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::parameters)

**Proposition (Restriction for any chosen set of blocks).**
One may mark a collection of first blocks of total rank at most $d e^{-\mathcal L_{1.60}}$ as exceptional. For any set $I$ of the other first blocks, and any nonempty finite family of labels with values in $V_\rho$, some nonempty subfamily has log loss at most

$$
                       h_*+|I|e^{O(\mathcal H)}
$$

and every pair $x,y$ of retained values satisfies

$$
       \bigg\|(\pi(x)-\pi(y))B'\sum_{a\in I}P_a\bigg\|_2
            \le e^{-\mathcal L_{1.55}}\sqrt{|I|}+e^{-50Z_*}\sqrt d.
$$

The bounds are uniform in $I$ and in the family.

**Proof.**

1. **The commutator errors.** For $\nu=(i,\mathcal B)$ and $U=\pi(g)^*\pi(h)$ with $g,h$ independent of law $\mu_i$, write

   $$
         U N_\nu J_\nu=N_\nu(U\otimes\widehat U)J_\nu+Y_\nu .
   $$

   By [truncate](#21_decoding/5_width::lem::truncate) and [derivative_average](../20_measurements/3_derivative.md#20_measurements/3_derivative::lem::derivative_average),

   $$
                        \mathbb E\|Y_\nu\|_2^2\le d e^{-\mathcal L_{1.71}} .
   $$

   Fix $g=g_0$ keeping this estimate for the mean over $h$. Mark all indices $a$ with $\mathbb E_h\|Y_\nu P_a\|_2^2>e^{-\mathcal L_{1.68}}$. By orthogonality and $r_b\le e^{O(W)}$, the total rank marked over all $\nu$ is at most $d e^{-\mathcal L_{1.60}}$. For a given $I$ avoiding them, at least half the $\mu_i$ mass has

   $$
                 \sum_{a\in I}\|Y_\nu P_a\|_2^2
                                 \le 2 |I| e^{-\mathcal L_{1.68}} .
   $$

   By [translate](../20_measurements/1_translates.md#20_measurements/1_translates::lem::translate) and [local_law](../20_measurements/1_translates.md#20_measurements/1_translates::lem::local_law) we can restrict the given labels with log loss $O(f e^{-C_hW}+1)$ and take $h=z_0 x$ in that event with a common $z_0$. The matrices $U$ are then within Hilbert–Schmidt distance $\varepsilon\sqrt d$ of $\pi(g_0)^*\pi(z_0)\pi(x)$.

2. **A net for the main term.** It remains to record the main term. The set

   $$
          \{N_\nu(v\otimes z):\|v\|\le1,\ \|z\|_2\le1\}
   $$

   has an $e^{-\mathcal L_{1.56}}$-net of log size $e^{O(\mathcal H)}$. Indeed, $N_\nu=C_\nu M_\nu$ with a contraction $C_\nu$ on $H$ by the singular value truncation. Use [vectors](4_nets.md#21_decoding/4_nets::cor::vectors) and $\mathfrak b(A_\nu^2)\le e^{O(\mathcal H)}$ from [stationarity](../20_measurements/3_derivative.md#20_measurements/3_derivative::lem::stationarity), then apply $C_\nu$ to the net. The factor $\log(2d)$ and the reciprocal squared precision are absorbed since $\log K=o(\mathcal H)$ and $\mathcal L_{1.56}=o(\mathcal H)$.

   On a basis vector of $P_aH$, the formula for $J_\nu$ gives at most $e^{O(W)}$ pure tensors, each with product of norms $\le e^{O(W)}$ by the weights in [stationarity](../20_measurements/3_derivative.md#20_measurements/3_derivative::lem::stationarity). The unitary $U\otimes\widehat U$ preserves that form and those bounds. Thus fixed multiples of the last net, scaled to the respective upper bounds, suffice to record the resulting vectors after $N_\nu$.

3. **Combining the records.** Use one such record per summand and column on $I$ and keep a largest common class. Its additional log cost is $\le |I| e^{O(\mathcal H)}$. The aggregate Hilbert–Schmidt diameter over $I$ for the main term is at most $\sqrt{|I|}\,e^{O(W)-\mathcal L_{1.56}}$. The contribution of $Y_\nu$ has norm at most $\sqrt{2|I|}e^{-\mathcal L_{1.68}/2}$ on each label. The model error uses the sum $P_I=\sum_{a\in I}P_a$ once. Indeed,

   $$
       \|(U-\pi(g_0)^*\pi(z_0)\pi(x))N_\nu J_\nu P_I\|_2
                    \le\varepsilon\sqrt d\,e^{\mathcal L_{1.47}+O(W)}
   $$

   by the operator bounds for $N_\nu,J_\nu$. Removing the common unitary multiplier preserves the diameter.

   Perform these restrictions in succession for each $\nu$, with its own $g_0,z_0$. By [stopping](../20_measurements/2_design.md#20_measurements/2_design::lem::stopping) and the choice of $C_h$, the total translation cost is $O(e^{8C_tW}(f e^{-C_hW}+1))=o(f/K^c)$ for every fixed $c>0$. Summing the diameter bounds in norm over at most $4e^{8C_t W}$ terms gives the claimed bound since $\mathcal L_{1.55}=o(\mathcal L_{1.56})$ and $\mathcal L_{1.47}=o(Z_*)$. $\blacksquare$
