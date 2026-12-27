---
namespace: 34_diameter/3_reverse
imports:
  - 1_passage.md
  - ../1_foundations/3_classical.md
  - 2_forward.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/5_perfect.md
  - ../26_ranks/1_actions.md
  - ../27_compression/3_probes.md
  - ../27_compression/5_transfer.md
---

# Returning a short nonidentity word

The input inequality at the last level bounds the rank of a commutator in its actual representations. We return this word through the levels, preserving nontriviality by the radical quotients. Length is measured by the projected word in the group, even for elements of the natural cover.

---

<a id="34_diameter/3_reverse::lem::last"></a>`lem::last` << [34_diameter/2_forward::def::procedure](2_forward.md#34_diameter/2_forward::def::procedure), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [27_compression/3_probes::def::probes](../27_compression/3_probes.md#27_compression/3_probes::def::probes), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Lemma (Last level).**
At the final input $(\Gamma,Y,\mathscr E)$ of [forward](2_forward.md#34_diameter/2_forward::prop::forward) there is $\widehat z\in\widehat P_\Gamma$ with

$$
     q_\Gamma(z)\ne1,\qquad
     |\widehat z|_Y+1\le D_1 X^{C_0+61},\qquad
     r_{\mathscr E}(\widehat z)\le\rho_{J_*}.
$$

**Proof.**
By [terminal](../25_comparison/5_perfect.md#25_comparison/5_perfect::cor::terminal) there exists $x\in P_\Gamma$ with $q_\Gamma(x)\ne1$ and $|x|_Y\le D_1 X^{C_0+60}$. Its image cannot commute with every generator modulo the radical, since $q_\Gamma(P_\Gamma)$ is centerless by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). Take $y\in Y$ with $q_\Gamma([x,y])\ne1$. Lift $x$ to $\widehat P_\Gamma$ and $y$ to $\widehat\Gamma$. Then $\widehat z=[\widehat x,\widehat y]\in\widehat P_\Gamma$ by normality, with the stated length.

On $E$, for either side, equivariance gives

$$
          \operatorname{rank}(\theta_s(\widehat z)-I)
          =\operatorname{rank}\big(\theta_s(\widehat x)
                           -T_y\theta_s(\widehat x)\big)
          \le s_{A_s}(y).
$$

Use $R_E(\widehat z)=\theta_1(\widehat z)\theta_2(\widehat z)$ and sum with weights. The input bound at $J_*$ proves the claim. $\blacksquare$

---

<a id="34_diameter/3_reverse::prop::impossible"></a>`prop::impossible` << [34_diameter/2_forward::def::procedure](2_forward.md#34_diameter/2_forward::def::procedure), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [27_compression/3_probes::def::probes](../27_compression/3_probes.md#27_compression/3_probes::def::probes), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Proposition (Contradiction to the support bound).**
There is no extremal sequence as in [extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal).

**Proof.**
Pass through the levels from [forward](2_forward.md#34_diameter/2_forward::prop::forward) in reverse order, starting with [last](#34_diameter/3_reverse::lem::last).

1. **The word at each level.** At the change at level $j$, write $(H,Z)$ for the action after reduction, $J$ for the new group at $j+1$ and $\mathscr E'$ for its family. A word $\widehat x\in\widehat P_J$ nontrivial under $q_J$ can be read in $Z$ at a cost bounded by the forward length multiplier for this change. Once $|\widehat x|_Z\le DX^{-9R}$ we have the reverse estimate of [change](1_passage.md#34_diameter/1_passage::lem::change). The output is in $\widehat P_H$ and is nontrivial under $q_H$. Hence by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal) it belongs to the perfect group on the cover at the start of level $j$ and remains nontrivial modulo the radical there. Its rank is already measured on that level's starting family.

   Rewriting the output in the earlier generators costs only the product of the corresponding preceding length bounds within level $j$, since the perfect groups are all inside the same natural cover. In particular the charges at this level require no further rank estimate.

2. **Length.** Each forward multiplier is used at most once in these rewritings. There is one additional multiplier $X^{30000}$ per level by [passage](../27_compression/5_transfer.md#27_compression/5_transfer::thm::passage). Including the next prospective use, all lengths plus one are therefore bounded by

   $$
          D_1 X^{C_0+61} X^{o(1)} X^{30000J_*}
                           \le DX^{-9R},
   $$

   using [forward](2_forward.md#34_diameter/2_forward::prop::forward), $D_1=DX^{-10R}$ and the choice of $R$ in [weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight). This proves inductively that all the reverse estimates apply.

3. **Rank.** If $r_{j+1}$ is the input rank for the reverse operation, the output rank satisfies $r_j\le C(r_{j+1}+nK^{-10})$ with a constant independent of $X$. Since $J_*$ is fixed, this gives

   $$
      r_0\ll_t \rho_{J_*}+nK^{-10}
                \ll_t n K^{-2.4}=o(n K^{-1.01}).
   $$

   At level zero the family is the natural module of the cover with weight one. The projected word is nonidentity and has projective support at most $r_0$. Its length in $S$ is at most $DX^{-9R}$. This contradicts [windows](../25_comparison/2_windows.md#25_comparison/2_windows::lem::windows). $\blacksquare$
