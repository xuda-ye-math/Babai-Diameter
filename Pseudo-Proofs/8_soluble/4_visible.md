---
namespace: 8_soluble/4_visible
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/1_setup.md
  - ../4_sections/5_lifting.md
  - ../4_sections/6_simple.md
  - ../4_sections/7_dimensions.md
  - ../7_local/2_trace.md
---

# Total order of simple factors with short lifts

A fixed gap in the ordinary normalized trace makes each simple factor use a positive fraction of the total dimension in one of the three actions of a short section.

---

<a id="8_soluble/4_visible::lem::visible_size"></a>`lem::visible_size` << [4_sections/1_setup::as::local_data](../4_sections/1_setup.md#4_sections/1_setup::as::local_data), [4_sections/1_setup::def::section](../4_sections/1_setup.md#4_sections/1_setup::def::section), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Order of a product with short lifts under a trace gap).**
Assume the local model hypotheses, including the operator separation on $V_R$. In addition assume a fixed trace gap $0<\gamma<1$ on $V_{sX^{200}}$, so that

$$
          \operatorname{Re}\operatorname{tr}\pi(y)\le(1-\gamma)d
                          \qquad(1\ne y\in V_{sX^{200}}).
$$

Suppose $q:J\to P=\prod_{i\in I}T_i$ is a surjective homomorphism from $J\le G$ with soluble kernel, each $T_i$ is nonabelian simple and $q(J\cap V_s)=P$. Then

$$
      |I|\ll_\gamma\log^2(2d),\qquad
          \log|P|+\log(|I|!)\ll_\gamma\log^4(2d).
$$

**Proof.**

We may assume $I$ is nonempty. Replace $\pi$ by the direct sum of $r=\lceil(2\gamma d)^{-1}\rceil$ copies and write $d'=rd$. If $r>1$, then $d'\le d+(2\gamma)^{-1}=O_\gamma(1)$, so the dimension bound $d'\le X^3$ still holds for large $X$. Direct sum preserves the operator error and separation, and $\log(2d')\ll_\gamma\log(2d)$.

For every nonidentity $y$ in the indicated ball, the repeated model $\pi'$ satisfies

$$
          \|\pi'(y)-I\|_2^2
            =2d'-2\operatorname{Re}\operatorname{tr}\pi'(y)
            \ge 2\gamma d'\ge1 .
$$

The Hilbert–Schmidt norm is unnormalized<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>. Thus we may use [displacement](../4_sections/7_dimensions.md#4_sections/7_dimensions::as::displacement) with $\kappa=2\gamma d'$.

Split the factors using [three_actions](../4_sections/5_lifting.md#4_sections/5_lifting::lem::three_actions). Apply [permutation_weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::lem::permutation_weights), [column_weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::lem::column_weights) and [central_weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::lem::central_weights) to the three products. Regard their lists of labels as disjoint. Their combined weight is at most $3d'$.

In the notation of [weights](../4_sections/7_dimensions.md#4_sections/7_dimensions::def::weights), factor $i$ has weight $w_i\gg\kappa$ and each label $E$ is assigned to at most $O(\log^2(2n_E))$ factors. Consequently

$$
 \begin{aligned}
       \gamma d' |I|&\ll\sum_{i\in I} w_i
        =\sum_E n_E\,\#\{i:E\in\mathcal E_i\}\\
       &\ll \sum_E n_E\log^2(2n_E)
        \le 3d'\log^2(2d').
 \end{aligned}
$$

This gives the bound on $|I|$. It holds for any product whose preimage has the same lifting and kernel properties.

Write $I_{\mathrm a}$ for the indices of alternating factors and choose $m_i\ge5$ with $T_i\simeq A_{m_i}$ for each of them. Replace each such factor by the subgroup formed by $\lfloor m_i/5\rfloor$ copies of $A_5$ acting on disjoint sets of five letters. These groups commute and their product is direct. Keep all the other factors unchanged, obtaining a subgroup $P'\le P$.

The restriction of $q$ to $q^{-1}(P')$ has the same kernel. Every element of $P'$ still has a lift in $V_s$ because any of its given lifts belongs to this preimage. Repeating the factor count gives

$$
      |I\setminus I_{\mathrm a}|+\sum_{i\in I_{\mathrm a}}
                     \lfloor m_i/5\rfloor\ll_\gamma\log^2(2d).
$$

Since $\lfloor m_i/5\rfloor\ge m_i/10$, the sum of the $m_i$ is $O_\gamma(\log^2(2d))$. Each $\log|A_{m_i}|$ is at most $m_i\log m_i$. Hence the alternating factors contribute at most $O_\gamma(\log^2(2d)\log\log(4d))$ to $\log|P|$.

For every other factor [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section) gives $\log |T_i|\ll\log^2(2d)$ by restriction to its preimage. Their sum is $O_\gamma(\log^4(2d))$. Finally

$$
          \log(|I|!)\le |I|\log(2|I|)
                 \ll_\gamma\log^2(2d)\log\log(4d).
$$

Combining the estimates gives the result. $\blacksquare$
