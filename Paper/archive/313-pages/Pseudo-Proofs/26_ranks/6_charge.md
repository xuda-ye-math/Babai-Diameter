---
namespace: 26_ranks/6_charge
imports:
  - 1_actions.md
  - 2_weights.md
  - 4_history.md
  - 5_covers.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
---

# The sum of the measured ranks

Before a restriction we choose a three-layer flag on each side using only the previous restrictions. The two ends can be charged to a decreasing potential. The middle is bounded by the increase of a row and column cover. We allow the successive testing elements to have arbitrary length.

---

<a id="26_ranks/6_charge::def::test"></a>`def::test` << [26_ranks/4_history::def::history](4_history.md#26_ranks/4_history::def::history), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family), [26_ranks/2_weights::def::measured](2_weights.md#26_ranks/2_weights::def::measured), [26_ranks/1_actions::def::entry](1_actions.md#26_ranks/1_actions::def::entry)

**Definition (Current flag and measured rank).**
Before the $i$-th charge, take independent uniform $g_l\in\Delta_l$ for $l<i$ in the construction of [history](4_history.md#26_ranks/4_history::def::history). In each block $(E,s)$ form the two covers $L_i,L_i'$ for the prefix $B_1,\ldots,B_i$ by [cover](5_covers.md#26_ranks/5_covers::lem::cover). From their laws set

$$
    W_i=C(L_i),\qquad U_i=C(L_i')^\circ
$$

as in [deterministic](5_covers.md#26_ranks/5_covers::lem::deterministic). At index $i$ use the layers $F$ of

$$
                       0\le W_i\cap U_i\le U_i\le E.
$$

The spaces here are deterministic. Write $A_{i,F}$ for the image of the current side on a layer. Define

$$
           \ell_i(y)=\sum_{E,s}a_E\sum_{F} L_{A_{i,F}}(y),
$$

using $\lambda_E$ throughout, with zero layers omitted. The first and last layers are the ends. Changes of group or letters without a charge leave this choice of $W_i,U_i$ in place and use the current algebras. Before the first charge, $W_1=0$ and $U_1=E$.

The test at index $i$ uses the distribution of $g_1,\ldots,g_{i-1}$ only. No actual restriction or witness depends on any realization. In particular one can fix a history first and then average over a product of uniform measures without conditioning on the choice of restrictions.

---

<a id="26_ranks/6_charge::lem::invariant"></a>`lem::invariant` << [def::test](#26_ranks/6_charge::def::test), [26_ranks/4_history::def::history](4_history.md#26_ranks/4_history::def::history), [26_ranks/2_weights::def::measured](2_weights.md#26_ranks/2_weights::def::measured), [26_ranks/1_actions::def::entry](1_actions.md#26_ranks/1_actions::def::entry), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action)

**Lemma (Invariance and size).**
The spaces $W_i$ increase and $U_i$ decrease in each block. Both are invariant under the current group and both sides. Moreover

$$
   \sum_{E,s}a_E(\dim W_i+\operatorname{codim}U_i)\le64\rho ,
           \qquad \ell_i(y)\le16\rho\quad(y\in\Gamma_i).
$$

The function $\ell_i$ is a weighted sum of ranks $\operatorname{rank}_{M_\nu}(T_{\nu,y}-I)$ in genuine linear representations of $\Gamma_i$. With their weights denoted by $\omega_\nu$,

$$
                    \sum_\nu\omega_\nu\dim M_\nu\le14n .
$$

When the group is equipped with a current action, these operators at small parent displacement are determined by the current labels as in [equality](1_actions.md#26_ranks/1_actions::lem::equality).

**Proof.**
Each realized prefix is closed under independent multiplication by the current side by [total](4_history.md#26_ranks/4_history::lem::total). The distribution of the whole prefix is invariant under conjugation by the current group because $\Gamma_i\le\Delta_l$ for each $l<i$ and these earlier conjugators were chosen independently. Thus [cover](5_covers.md#26_ranks/5_covers::lem::cover) and [deterministic](5_covers.md#26_ranks/5_covers::lem::deterministic) give invariance under the group and the chosen side. Use [modules](1_actions.md#26_ranks/1_actions::lem::modules) for the other side. The same two lemmas give monotonicity and the bound $4\cdot8\cdot2\rho$ by [total](4_history.md#26_ranks/4_history::lem::total).

For each side the sum of the three maxima $s_{A_{i,F}}(y)$ is bounded by the maximum on the initial space for this side, by the simultaneous minor argument in [flags](1_actions.md#26_ranks/1_actions::lem::flags) and inclusion of algebras. Now use [decrease](2_weights.md#26_ranks/2_weights::lem::decrease) and the input inequality. Each measured rank comes from an invariant ideal quotient with scalar kernel acting trivially by [modules](1_actions.md#26_ranks/1_actions::lem::modules). The dimension sum is at most $7$ times the weighted dimension for each of two sides, proving the last bound. $\blacksquare$

---

<a id="26_ranks/6_charge::prop::sum"></a>`prop::sum` << [def::test](#26_ranks/6_charge::def::test), [26_ranks/4_history::def::history](4_history.md#26_ranks/4_history::def::history), [26_ranks/1_actions::def::entry](1_actions.md#26_ranks/1_actions::def::entry), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Proposition (The charge for a level).**
For $m$ successive charged restrictions as above,

$$
       \sum_{i=1}^m\ell_i(x_i)
                  \ll \rho\big(1+u+\log(2+mn/\rho)\big).
$$

In particular if $\ell_i(x_i)>\sigma\rho$ at every charge, then

$$
         m\ll u/\sigma=O(K^{.5001004}).
$$

**Proof.**

1. **Middle layers.** Fix the current conjugate $y_i$ and an arbitrary $b\in D_{i,E,s}$ for this choice. As a member of the current algebra $b$ preserves the deterministic $W_i,U_i$. Its rank on $U_i/(W_i\cap U_i)$ is exactly $r_{W_i,U_i^\circ}(b)$ in the notation of [deterministic](5_covers.md#26_ranks/5_covers::lem::deterministic). Take the expectation there only over earlier choices. For every realization one has

   $$
       r_{L_i,L_i'}(b)\le
           \dim L_{i+1}-\dim L_i+\dim L_{i+1}'-\dim L_i',
   $$

   since the expanded cover kills $b$ and a quotient loses at most the dimensions removed. Hence twice the expected right side bounds the maximum middle rank. It is legitimate to maximize before averaging over $y_i$ since the right side is independent of $b$. The maximum equals the one for $x_i$ by conjugation invariance under $\Delta_i$. Now average over $g_i$ as well. Weighted summation telescopes to at most $32\rho$ by [cover](5_covers.md#26_ranks/5_covers::lem::cover) and [total](4_history.md#26_ranks/4_history::lem::total). The total measured middle contribution is at most $16\cdot32\rho$ by [decrease](2_weights.md#26_ranks/2_weights::lem::decrease).

2. **Changing the algebras.** At the ends use

   $$
       \Psi_i=\sum_{E,s}a_E\sum_{F\ \mathrm{an\ end}}\Psi_E(A_{i,F};F).
   $$

   It is initially zero. First keep the flags and restrict the algebras to the next subgroup. The lifts of $x_i$ centralize its perfect subgroup. By [equality](1_actions.md#26_ranks/1_actions::lem::equality) and [decrease](2_weights.md#26_ranks/2_weights::lem::decrease) the potential drops by at least the measured end contribution divided by $6\log 2$. Any further uncharged restriction before the new test can only decrease the potential.

3. **Changing the flags.** With the restricted algebra, the old and new first layers have the common invariant subspace $W_i\cap U_{i+1}$. Its codimension in the new first layer is at most $\dim W_{i+1}-\dim W_i$. The old last layer is a quotient of the new last layer, of kernel dimension $\dim U_i-\dim U_{i+1}$. Use [change](2_weights.md#26_ranks/2_weights::lem::change) on both comparisons. The weighted sum $q_*$ of all these added dimensions $q$, over both ends, all blocks and all updates, is at most $64\rho$ by [invariant](#26_ranks/6_charge::lem::invariant). We include the final update using $\Delta_m$.

   The sum of all potential increases is at most a constant times

   $$
              q_*(1+u)+\sum_{i,E,s,F}a_E q\log(d_E/q).
   $$

   Ignoring zero terms and applying concavity with weights $a_E q/q_*$ bounds the sum with the logarithm by $q_*\log(4mn/q_*)$ when $q_*>0$. This is $O(\rho(1+\log(2+mn/\rho)))$ by setting $z=q_*/\rho$ and bounding $z\log(1/z)$ above for $0<z\le64$. The potential stays nonnegative. Together with steps 1 and 2 this proves the first assertion.

4. **Number of charges.** For $m\le\lceil K^2\rceil$ the logarithm in the result is $O(\log K)=o(u)$ since $\rho\ge nK^{-3}$. Thus $m\ll u/\sigma=o(K^2)$ if every charge is above the threshold. Applying this to prefixes rules out reaching the cutoff. To get the displayed power use $u=O(K^{.5001})$ and $\sigma=K^{-.4t}$ with $t=10^{-6}$. $\blacksquare$
