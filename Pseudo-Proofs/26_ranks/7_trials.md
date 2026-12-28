---
namespace: 26_ranks/7_trials
imports:
  - 1_actions.md
  - 2_weights.md
  - 4_history.md
  - 6_charge.md
  - ../11_support/1_counting.md
  - ../11_support/3_probes.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/2_windows.md
  - ../25_comparison/5_perfect.md
  - ../25_comparison/8_tower.md
---

# Local alternatives at a fixed rank level

A trial uses only a rank function on a concrete group and the selected labels of its short words. The two possible restrictions are distinguished by a single high test or by a low bound on an entire word ball. After the latter restriction there is one more test on the centralizer of the new perfect subgroup.

---

<a id="26_ranks/7_trials::def::trial"></a>`def::trial` << [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [26_ranks/1_actions::def::entry](1_actions.md#26_ranks/1_actions::def::entry), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight)

**Definition (A trial).**
Assume $\log n>20a$. Take $0\le j<J_*$, $\rho=\rho_j$ and a position $(\Gamma,N)$ with standard table $Y=Y(r)$ generating $\Gamma$ at a radius $1\le r\le X^2$. Use the current labels $\Sigma=\alpha_\Gamma(Y)$, $f=\log|\Sigma|$, and require

$$
       Y\subseteq V_{X^{25}},\qquad f\ge h e^{-4L_-}.
$$

A trial uses a finite sum

$$
       \ell(y)=\sum_\nu\omega_\nu\operatorname{rank}(T_{\nu,y}-I)
$$

with weights that are integral powers of two and genuine linear representations of $\Gamma$ over the algebraic closure of the defining field. Write $M_\nu$ for their spaces. Require

$$
             \omega_\nu\ge n^{-15(j+1)},\qquad
                   \sum_\nu \omega_\nu\dim M_\nu\le14n .
$$

We allow an empty sum. We require that on $\Gamma\cap V_{X^{F+10}}$ each operator be determined by the label $\alpha_\Gamma(y)$. In particular $\ell$ is defined on $\Sigma^U$ by lifting to $Y^U$, since $U=M^{50000}<X$ eventually. Rank is unchanged under inversion and conjugation. A group element or short label is **high** if $\ell>\sigma\rho$, and **low** otherwise.

The function in [test](6_charge.md#26_ranks/6_charge::def::test) satisfies all the requirements on the rank function by [invariant](6_charge.md#26_ranks/6_charge::lem::invariant) and the individual weight bound in [measured](2_weights.md#26_ranks/2_weights::def::measured). Indeed $X^{F+10}<DX^{-7\mathscr R}/2$ by [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size).

---

<a id="26_ranks/7_trials::def::step"></a>`def::step` << [def::trial](#26_ranks/7_trials::def::trial), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [25_comparison/2_windows::def::action](../25_comparison/2_windows.md#25_comparison/2_windows::def::action), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Definition (Restriction after a trial).**
A step from a trial is determined by an actual symmetric generating set $Z'$ of a subgroup $H\le\Gamma$ such that

$$
       1\in Y_N\subseteq Z'\subseteq Y^U,\qquad
        f'=\log|\alpha_H Z'|\ge f K^{-20}.
$$

In particular $N\le H$ and $Z'\subseteq V_{X^{26}}$. At least one of the following must hold.

1. There is an $x\in\Gamma$ with $\ell(x)>\sigma\rho$ and $[x,H]\subseteq C_\Gamma(P_\Gamma)$.
2. We have $\ell(z)\le\kappa\rho/8$ on $(Z')^M$.

We call these a high step and a low step respectively. In the first case the lifts of $x$ centralize $\widehat P_H$ by [commute](../25_comparison/5_perfect.md#25_comparison/5_perfect::cor::commute). In particular it suffices that a high $x\in Y^{L'}$ has label centralizing $\alpha_\Gamma(Z')$. Indeed all the corresponding words have parent displacement at most $X^{26}$ by [scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales), so the short commutator condition in that corollary applies.

---

<a id="26_ranks/7_trials::def::reduced"></a>`def::reduced` << [def::step](#26_ranks/7_trials::def::step), [26_ranks/6_charge::def::test](6_charge.md#26_ranks/6_charge::def::test), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [25_comparison/1_weight::def::scales](../25_comparison/1_weight.md#25_comparison/1_weight::def::scales)

**Definition (Reduction of a low step).**
Use the actual test $\ell_i$ of a rank level and a low step with new group $H$ and generators $Z'$. Write $M_\nu$ for its measured ideal quotients before the step, with actions $T_{\nu}$, and set

$$
                   \mathcal C=C_H(P_H).
$$

A reduction consists of flags $0\le C_\nu\le U_\nu\le M_\nu$ invariant under the restricted action and both independent actions of $\widehat P_H$, with

$$
  \sum_\nu\omega_\nu(\dim C_\nu+\operatorname{codim}U_\nu)
                      \le16\sigma\rho,\qquad
              D_\nu=U_\nu/C_\nu,\qquad T_\nu(\mathcal C)|_{D_\nu}=1.
$$

The independent actions on an ideal quotient are the left and right multiplications of [modules](1_actions.md#26_ranks/1_actions::lem::modules), restricted by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal).

---

<a id="26_ranks/7_trials::lem::reduce"></a>`lem::reduce` << [def::reduced](#26_ranks/7_trials::def::reduced), [def::step](#26_ranks/7_trials::def::step), [26_ranks/4_history::def::history](4_history.md#26_ranks/4_history::def::history), [26_ranks/6_charge::def::test](6_charge.md#26_ranks/6_charge::def::test), [11_support/3_probes::def::rectangle](../11_support/3_probes.md#11_support/3_probes::def::rectangle), [25_comparison/8_tower::def::position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Lemma (A final kernel test).**
For the actual test $\ell_i$, a high step can be charged as in [history](4_history.md#26_ranks/4_history::def::history). After a low step, either the same restriction can be charged with $\ell_i(x_i)>\sigma\rho$ or there is a reduction. In the reduction the operators on all $D_\nu$ at $H$ are determined by $\alpha_H$ at parent displacement at most $DX^{-7\mathscr R}/2$. Each restricted action on $D_\nu$ factors through $H/N_H$ for any soluble normal subgroup $N_H$ of $H$ generated in $V_{X^{25}}$.

**Proof.**
For a high step use [commute](../25_comparison/5_perfect.md#25_comparison/5_perfect::cor::commute). If $\ell_i(x_i)>\sigma\rho$ for any $x_i\in\mathcal C$ in a low step, charge it. Every lift centralizes $\widehat P_H$ by perfectness as in [kernel](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::kernel). The element is used only for the charge and may have arbitrary length. This argument requires no high step with this witness.

Otherwise fix $\nu$, suppress the index and on $M_\nu$ minimize over arbitrary subspaces $W,U$ the function

$$
     \frac{\dim W+\operatorname{codim}U}{8}
             +\mathbb E_{g\in\mathcal C}\operatorname{rank}
                          (P_W(T_g-I)|_U)
$$

with $P_W$ the quotient modulo $W$ and $g$ uniform. There are finitely many values. The function is submodular in the two coordinates by the rank identity in [stable_minima](../11_support/3_probes.md#11_support/3_probes::lem::stable_minima). Hence there is a unique largest minimizing pair. Conjugation by $H$ permutes $\mathcal C$ by normality, so the pair is invariant under the action of $H$. The independent actions of $\widehat P_H$ commute with the operators of $\mathcal C$ by equivariance and centralization on the cover. They also preserve both subspaces. With $C=W\cap U$, comparison with $(0,M_\nu)$ gives the required size bound after weighted summation, even with $8$ in place of $16$.

On $D=U/C$ write $b_g=T_g-I$. Its rank equals the rectangular rank in the objective. For any fixed subspace $F\le D$, enlarge $W$ by the inverse image of $F$ in $U$. The dimension penalty increases by $\dim F/8$ and the rank drops by $\dim(F\cap\operatorname{im}b_g)$. Thus the expected intersection dimension is at most $\dim F/8$.

For $F'\le D^*$ shrink $U$ to the inverse image of $(F')^\circ$. Restriction of rows to this space kills their intersection with $F'$, so the same argument bounds its expected dimension by $\dim F'/8$. By [rank_difference](../11_support/1_counting.md#11_support/1_counting::lem::rank_difference), for each $c\in\mathcal C$,

$$
 \mathbb E_g\operatorname{rank}(b_g-b_c)
      \ge\mathbb E_g\operatorname{rank}b_g+\tfrac34\operatorname{rank} b_c.
$$

Left multiplication by $T_c^{-1}$ makes the left side the expected rank of $b_{c^{-1}g}$, so $b_c=0$. Thus $\mathcal C$ acts trivially on every $D_\nu$.

Elements with equal labels in the stated range have difference of displacement at most $DX^{-7\mathscr R}$. This difference lies in $\mathcal C$ by [kernel](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::kernel) applied to $H$ with its generators $Z'\subseteq V_{X^{26}}$. The specified generators of $N_H$ have identity label since $N_H\le\operatorname{Rad}H$. Each is therefore trivial on every $D_\nu$, as is $N_H$ itself. No such triviality on the full $M_\nu$ is needed. $\blacksquare$
