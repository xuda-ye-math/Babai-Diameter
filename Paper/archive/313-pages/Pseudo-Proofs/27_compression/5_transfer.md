---
namespace: 27_compression/5_transfer
imports:
  - 2_radius.md
  - 3_probes.md
  - 4_layers.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/5_perfect.md
  - ../25_comparison/7_flags.md
  - ../25_comparison/8_tower.md
  - ../26_ranks/1_actions.md
  - ../26_ranks/7_trials.md
---

# Passage between consecutive rank levels

One list of probes works at every sampling radius with fixed subgroup, kernel and generating set. The sample will be taken from a standard table so that passing to its left differences has a direct size estimate.

---

<a id="27_compression/5_transfer::thm::passage"></a>`thm::passage` << [27_compression/2_radius::def::flat](2_radius.md#27_compression/2_radius::def::flat), [27_compression/3_probes::def::probes](3_probes.md#27_compression/3_probes::def::probes), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [26_ranks/7_trials::def::reduced](../26_ranks/7_trials.md#26_ranks/7_trials::def::reduced), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [25_comparison/7_flags::def::length](../25_comparison/7_flags.md#25_comparison/7_flags::def::length)

**Theorem (A sample with forward and reverse estimates).**
Consider a reduction of the test at level $j<J_*$, with a flat interval at $s$. Write $\mathscr E$ for the original family of the level. There exists a sample $\mathcal A\subseteq Y_H(3sr_H)$ with distinct $\alpha_H$ labels and

$$
                       \log|\mathcal A|\ge b/(2\lambda^2).
$$

Set $Z_{\rm new}=\mathcal A^{-1}\mathcal A\cup Y_{N_H}$ and $J=\langle Z_{\rm new}\rangle$. There is a family $\mathscr E'$ giving an input at level $j+1$ on $J$. For every $\widehat x\in\widehat P_J$ with $q_J(x)\ne1$ and $\ell_P(x)\le DX^{-8\mathscr R}$ there exists $\widehat y\in\widehat P_H$ with

$$
 \begin{gathered}
      q_H(y)\ne1,\qquad
      1+\lambda_{\rm ret}(\widehat y)\le X^{30000}(1+\lambda_{\rm ret}(\widehat x)),\\
      r_{\mathscr E}(\widehat y)\ll r_{\mathscr E'}(\widehat x)+n K^{-10}.
 \end{gathered}
$$

Here $\lambda_{\rm ret}(\widehat z)=\ell_P(z)/X^{F+C_0}$. The output also belongs to the perfect subgroup on the cover at the start of the level and is nontrivial modulo the radical there.

**Proof.**
Choose the probes $d_l$ of [tested](3_probes.md#27_compression/3_probes::lem::tested) before testing any sampling radii. Keep the flags and family $\mathscr F$ of [refined](4_layers.md#27_compression/4_layers::lem::refined). At a flat interval consider the sets

$$
        \mathcal O_l=\{\alpha_H(g d_l g^{-1}):g\in Y_H(sr_H)\}.
$$

Every conjugate here has quotient displacement at most $(2s+\lceil K^{300}\rceil)r_H\le3sr_H$. Indeed $d_l$ uses at most $\lceil K^{300}\rceil<s_0$ original letters by [probes](3_probes.md#27_compression/3_probes::def::probes) and the parameter bounds in [flat](2_radius.md#27_compression/2_radius::def::flat), since $K=O(\sqrt{Z_b})$. Hence $\mathcal O_l\subseteq\Xi_{3s}$. In both cases below $Z_{\rm new}$ is symmetric, contains $1$ and lies in $V_{2X^{25}}$ by the table bounds, so it defines a current action on $J$.

1. **A large set of conjugates.** Suppose $\log|\mathcal O_l|\ge b/\lambda^2$ for some $l$. Choose one representative per such label in $Y_H(3sr_H)$. Its operators on the $D_\nu$ agree with those of the corresponding actual conjugate by [reduce](../26_ranks/7_trials.md#26_ranks/7_trials::lem::reduce). Indeed the representative has parent displacement at most $X^{25}$ and the conjugate at most $2X^{25}+\lceil K^{300}\rceil X^{26}\le X^{28}$.

   Each conjugate has weighted sum of ranks on the $D_\nu$ after subtracting identity at most $\kappa\rho/8$. This follows by conjugation invariance of ranks, the low step on $(Z')^M$ and restriction to the subquotients. Use [exact](2_radius.md#27_compression/2_radius::lem::exact) on the representatives to obtain $\mathcal A$. It has the required log size and $\ell_i(z)=o(\rho_{j+1})$ throughout $J$, including the added kernel.

   Use $\mathscr E'=\mathscr F$ restricted to $J$. The total weighted dimension is unchanged from $\mathscr E$ and the individual weights are at least $n^{-15j}$. Dimensions and module conditions follow by [modules](../26_ranks/1_actions.md#26_ranks/1_actions::lem::modules). The side algebras for $J$ are contained in the images of those before the low step by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). Thus [refined](4_layers.md#27_compression/4_layers::lem::refined) bounds the weighted sum of their maxima at $z\in J$ by

   $$
                      4\ell_i(z)+24ne^{-7u}=o(\rho_{j+1}),
   $$

   since $\rho_{j+1}\ge nK^{-3}$ and $\log K=o(u)$. This gives the [entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry) condition. In the reverse direction use $\widehat x_1=\widehat x$.

2. **Small sets of conjugates.** Otherwise take one element of $Y_H(sr_H)$ for each label in $\Xi_s$. Record its conjugations of all probe labels and keep a largest fiber. Its log size is at least

   $$
               b-\sum_l\log|\mathcal O_l| \ge b-O(b/\lambda),
   $$

   since there are $O(\lambda)$ probes. Take this fiber as $\mathcal A$. It lies in $Y_H(3sr_H)$ by the choice of representatives on nested balls in [position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position). The labels of every left difference centralize all probe labels. The generators of $N_H$ have identity label.

   Take $\mathscr E'=\mathscr D$ from [tested](3_probes.md#27_compression/3_probes::lem::tested) on $J$. The weights are at least $n^{-15(j+1)}$ by [trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial). Twice the total weighted dimension bounds the sum of both side maxima on every element of $J$, so the estimate $o(\rho_{j+1})$ on that dimension gives the input. This includes an empty probe list. Obtain $\widehat x_1$ by [lift](4_layers.md#27_compression/4_layers::lem::lift).

3. **A common return.** In either case $\widehat x_1\in\widehat P_H$ with $q_H(x_1)\ne1$, using [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). We have

   $$
    \begin{aligned}
       r_{\mathscr F}(\widehat x_1)
         &\ll r_{\mathscr E'}(\widehat x)+nK^{-10},\\
       1+\lambda_{\rm ret}(\widehat x_1)
         &\le X^3(1+\lambda_{\rm ret}(\widehat x)),\\
       \ell_P(x_1)
         &\le X^3(X^{F+C_0}+DX^{-8\mathscr R})
                        \le DX^{-7.5\mathscr R}.
    \end{aligned}
   $$

   The last comparison uses [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size) and [weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight). All flags used for $\mathscr F$ are invariant under $\widehat H$ and have length $O(u)<K^{2/3}$. The original spaces have dimension at most $n^2\le X^2$. Apply [return](../25_comparison/7_flags.md#25_comparison/7_flags::lem::return) to $(H,Z')$ and multiply its simultaneous estimates by the original weights. Summation gives the asserted rank bound, and the length multiplier is at most $X^{20000+3}$. The final assertion follows by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). $\blacksquare$
