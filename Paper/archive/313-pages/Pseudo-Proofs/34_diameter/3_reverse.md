---
namespace: 34_diameter/3_reverse
imports:
  - 2_forward.md
  - ../1_foundations/3_classical.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/5_perfect.md
  - ../25_comparison/7_flags.md
  - ../26_ranks/1_actions.md
  - ../27_compression/3_probes.md
  - ../27_compression/5_transfer.md
---

# Returning to the natural module

We use word length only for the last generating set. At all earlier levels the same displacement on the parent group measures the length of the returning element.

---

<a id="34_diameter/3_reverse::lem::last"></a>`lem::last` << [34_diameter/2_forward::def::procedure](2_forward.md#34_diameter/2_forward::def::procedure), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [27_compression/3_probes::def::probes](../27_compression/3_probes.md#27_compression/3_probes::def::probes), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/7_flags::def::length](../25_comparison/7_flags.md#25_comparison/7_flags::def::length), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Lemma (A commutator at the last level).**
At the final input $(\Gamma,Y,\mathscr E)$ of [forward](2_forward.md#34_diameter/2_forward::prop::forward) there is a $\widehat z\in\widehat P_\Gamma$ with

$$
      q_\Gamma(z)\ne1,\qquad
      1+\lambda_{\rm ret}(\widehat z)\le D_1 X^{C_0+61},
      \qquad r_{\mathscr E}(\widehat z)\le\rho_{J_*}.
$$

**Proof.**
By [terminal](../25_comparison/5_perfect.md#25_comparison/5_perfect::cor::terminal) there exists $x\in P_\Gamma$ with $q_\Gamma(x)\ne1$ and $|x|_Y\le D_1 X^{C_0+60}$. Its image cannot commute with every generator modulo the radical, since $q_\Gamma(P_\Gamma)$ is centerless by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). Take $y\in Y$ with $q_\Gamma([x,y])\ne1$. Lift $x$ to $\widehat P_\Gamma$ and $y$ to $\widehat\Gamma$. Then $\widehat z=[\widehat x,\widehat y]\in\widehat P_\Gamma$ by normality. Each letter of $Y$ has displacement at most $X^{25}$ and hence normalized length at most one by [length](../25_comparison/7_flags.md#25_comparison/7_flags::def::length). This gives the length estimate.

For either side of a space $E$, equivariance in [family](../26_ranks/1_actions.md#26_ranks/1_actions::def::family) gives

$$
   \operatorname{rank}(\theta_s(\widehat z)-I)
    =\operatorname{rank}\big(\theta_s(\widehat x)-T_y\theta_s(\widehat x)\big)
    \le s_{A_s}(y).
$$

The equality follows by right multiplication by the invertible $T_y\theta_s(\widehat x)$. Use $R_E(\widehat z)=\theta_1(\widehat z)\theta_2(\widehat z)$, subadditivity of rank distance and the weighted input bound at $J_*$. $\blacksquare$

---

<a id="34_diameter/3_reverse::prop::impossible"></a>`prop::impossible` << [34_diameter/2_forward::def::procedure](2_forward.md#34_diameter/2_forward::def::procedure), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/7_flags::def::length](../25_comparison/7_flags.md#25_comparison/7_flags::def::length), [27_compression/3_probes::def::probes](../27_compression/3_probes.md#27_compression/3_probes::def::probes), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Proposition (Contradiction to the support bound).**
There is no sequence as in [extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal).

**Proof.**
Start with [last](#34_diameter/3_reverse::lem::last) and use the changes of [forward](2_forward.md#34_diameter/2_forward::prop::forward) in reverse order. Write $\Gamma_j,\mathscr E_j$ for the group and family at the start of level $j$. At each change the new group is $\Gamma_{j+1}$ and the group after the reduction is some $H\le\Gamma_j$.

1. **Length.** Each use of [passage](../27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) multiplies one plus the normalized length by at most $X^{30000}$. Including all $J_*$ uses, the displacement of each projected element is therefore at most

   $$
          D_1 X^{F+2C_0+61+30000J_*}\le DX^{-9\mathscr R}
   $$

   by [weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight). This verifies inductively the required bound $DX^{-8\mathscr R}$ before each application.
2. **Nontriviality and rank.** Given $\widehat x_{j+1}\in\widehat P_{\Gamma_{j+1}}$ with nontrivial radical image, [passage](../27_compression/5_transfer.md#27_compression/5_transfer::thm::passage) returns $\widehat x_j\in\widehat P_H$ with $q_H(x_j)\ne1$. By [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal) this puts $\widehat x_j$ in $\widehat P_{\Gamma_j}$ with $q_{\Gamma_j}(x_j)\ne1$. The return estimate is already for $\mathscr E_j$. Thus $r_j=r_{\mathscr E_j}(\widehat x_j)$ satisfies $r_j\ll r_{j+1}+nK^{-10}$, even when there were several charges within level $j$. As $J_*$ is fixed,

   $$
          r_0\ll_t \rho_{J_*}+nK^{-10}
             \ll_t nK^{-2.4}=o(n K^{-1.01}).
   $$

The first family is the natural module of the cover with weight one. Consequently the nonidentity element $x_0\in P$ has projective support at most $r_0$, by using the scalar $1$ in the minimization. Since $x_0\in V_{DX^{-7\mathscr R}}$, this contradicts [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows). $\blacksquare$
