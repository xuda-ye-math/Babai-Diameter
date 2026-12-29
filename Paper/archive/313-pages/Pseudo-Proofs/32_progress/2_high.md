---
namespace: 32_progress/2_high
imports:
  - 1_transfer.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/5_perfect.md
  - ../25_comparison/6_chains.md
  - ../26_ranks/7_trials.md
---

# High labels and centralizers

---

<a id="32_progress/2_high::lem::high"></a>`lem::high` << [32_progress/1_transfer::def::tables](1_transfer.md#32_progress/1_transfer::def::tables), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [25_comparison/6_chains::def::tests](../25_comparison/6_chains.md#25_comparison/6_chains::def::tests)

**Lemma (High conjugacy classes).**
Suppose the passing trial has no high step. For a high $x\in Y^{L'}$ and $Y_N\subseteq A=A^{-1}\subseteq Y^{L'}$ let

$$
 m_H=\lceil10^6\gamma^{-2}K\rceil,\qquad
 b_x(A)=h\big(\alpha_\Gamma(x^{A^{m_H+1}})\big).
$$

Then

$$
 \begin{aligned}
 h(q_{F_A}A)&\le m_H b_x(A)+fK^{-20}+O(E),\\
 h(\alpha_\Gamma A)&\le m_H b_x(A)+fK^{-20}+O(E)+f/K^{.119}.
 \end{aligned}
$$

In particular $b_x(A)=0$ when $\alpha_\Gamma A$ centralizes $\alpha_\Gamma(x)$.

**Proof.**
Apply [chain](../25_comparison/6_chains.md#25_comparison/6_chains::lem::chain) to $\beta_\Gamma$ on $q_\Gamma(P_\Gamma)$. Take its fewer than $m_H$ conjugators $g_j\in A^{m_H}$. Partition $B'=A$ by the tuple

$$
                      \big(\alpha_\Gamma(x^{y g_j})\big)_j
                             \qquad(y\in A).
$$

There are at most $\exp(m_H b_x(A))$ parts. For two elements $y_1,y_2$ of a part, the label of $y_1^{-1}y_2$ commutes with the labels of all $x^{g_j}$. Restricting the selected action gives the same commutation in $\beta_\Gamma$. The chain lemma applies because the displacements of $x$ and of the differences are at most $2L'X^{25}$, below $DX^{-7\mathscr R}/20$ by [size](../25_comparison/1_weight.md#25_comparison/1_weight::lem::size). It gives commutation with $x^g$ for every $g\in F_A$ in this action.

Conjugating back, the entire difference table $Z'$ of [tables](1_transfer.md#32_progress/1_transfer::def::tables) centralizes $x$ in the action $\beta_\Gamma$, since $Y_N$ is already in its kernel. Each commutator with a generator from $Z'$ has parent displacement below $X^{27}$. By [kernel](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::kernel) it centralizes $P_\Gamma$. The subgroup $C_\Gamma(P_\Gamma)$ is normal, so $[x,H]\subseteq C_\Gamma(P_\Gamma)$ for $H=\langle Z'\rangle$.

Absence of a high step forces $h(\alpha_H Z')<fK^{-20}$. The first inequality follows from [partition](1_transfer.md#32_progress/1_transfer::lem::partition). For the second apply [coset](1_transfer.md#32_progress/1_transfer::lem::coset) to $A$ in $F_A$, using $L'<e(.492)$. $\blacksquare$
