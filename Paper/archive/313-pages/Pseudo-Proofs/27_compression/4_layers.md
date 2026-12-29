---
namespace: 27_compression/4_layers
imports:
  - 3_probes.md
  - ../1_foundations/1_notation.md
  - ../25_comparison/1_weight.md
  - ../25_comparison/5_perfect.md
  - ../25_comparison/6_chains.md
  - ../25_comparison/7_flags.md
  - ../26_ranks/1_actions.md
  - ../26_ranks/3_layers.md
  - ../26_ranks/6_charge.md
  - ../26_ranks/7_trials.md
---

# A fixed choice of layers for the last test

The flag used to pass to smaller ranks can also be used in the opposite direction. In this section the algebras in the measurement are always those immediately before the low step. In passing to a new group they can shrink.

---

<a id="27_compression/4_layers::lem::refined"></a>`lem::refined` << [26_ranks/6_charge::def::test](../26_ranks/6_charge.md#26_ranks/6_charge::def::test), [26_ranks/7_trials::def::reduced](../26_ranks/7_trials.md#26_ranks/7_trials::def::reduced), [26_ranks/1_actions::def::entry](../26_ranks/1_actions.md#26_ranks/1_actions::def::entry), [27_compression/3_probes::def::probes](3_probes.md#27_compression/3_probes::def::probes), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal)

**Lemma (Returning to the two actions).**
For the last test $\ell_i$ at a reduction let $\mathscr E$ be the input family for the rank level. There are flags of length $O(u)$ on the original $E$, preserved by the group before the low step and both of its sides on the cover. Give all their layers $V$ the respective original weights $a_E$. Denote the resulting list by $\mathscr F$. Then

$$
  \sum_{E,s} a_E\sum_{V} s_{A_{s,V}}(y)
           \le 4\ell_i(y)+24ne^{-7u}\qquad (y\in H).
$$

Here $H$ is the group after the step and $A_{s,V}$ is the image on $V$ of the side algebra immediately before it. For $\widehat a,\widehat y\in\widehat P_H$ this also gives

$$
      r_{\mathscr F}([\widehat a,\widehat y])
                      \le4\ell_i(y)+24ne^{-7u}.
$$

**Proof.**
Fix $E$ and a side. On each of the at most three layers in [test](../26_ranks/6_charge.md#26_ranks/6_charge::def::test) take the flag of [layers](../26_ranks/3_layers.md#26_ranks/3_layers::lem::layers) and concatenate by full preimages. All of them are invariant under both sides by [modules](../26_ranks/1_actions.md#26_ranks/1_actions::lem::modules). Combine the flags for the two sides on $E$ by [flags](../26_ranks/1_actions.md#26_ranks/1_actions::lem::flags). This preserves the length bound and can only reduce the sum for either side. Adding the estimates with the original weights gives the first assertion since their weighted dimensions sum to at most $n$ and there are two sides and at most three layers each.

By [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal) and equivariance, on each such layer

$$
 \begin{aligned}
  \operatorname{rank}\big(\theta_s([\widehat a,\widehat y])-I\big)
        &=\operatorname{rank}\big(\theta_s(\widehat a)
                                   -T_y\theta_s(\widehat a)\big)\\
        &\le s_{A_{s,V}}(y).
 \end{aligned}
$$

The product of the two actions is $R$ there. Sum the two ranks to conclude. $\blacksquare$

---

<a id="27_compression/4_layers::lem::lift"></a>`lem::lift` << [27_compression/3_probes::def::probes](3_probes.md#27_compression/3_probes::def::probes), [25_comparison/1_weight::def::weight](../25_comparison/1_weight.md#25_comparison/1_weight::def::weight), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect), [26_ranks/7_trials::def::reduced](../26_ranks/7_trials.md#26_ranks/7_trials::def::reduced), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [25_comparison/1_weight::as::extremal](../25_comparison/1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/7_flags::def::length](../25_comparison/7_flags.md#25_comparison/7_flags::def::length)

**Lemma (Two uses of a triple commutator).**
Take $\mathscr F$ from [refined](#27_compression/4_layers::lem::refined), $\mathscr D$ and $J$ as in [tested](3_probes.md#27_compression/3_probes::lem::tested). Suppose $\widehat x\in\widehat P_J$ satisfies $q_J(x)\ne1$ and $\ell_P(x)\le DX^{-8\mathscr R}$. Write $\lambda_{\rm ret}(\widehat y)=\ell_P(y)/X^{F+C_0}$. There is $\widehat x_1\in\widehat P_H$ satisfying

$$
 \begin{gathered}
     q_H(x_1)\ne1,\qquad 1+\lambda_{\rm ret}(\widehat x_1)\le X^3(1+\lambda_{\rm ret}(\widehat x)),\\
     r_{\mathscr F}(\widehat x_1)\ll
                       r_{\mathscr D}(\widehat x)+nK^{-10}.
 \end{gathered}
$$

**Proof.**

1. **The first word.** We have $\widehat x\in\widehat P_H$ and $q_H(x)\ne1$ by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). Apply [triple](../25_comparison/6_chains.md#25_comparison/6_chains::lem::triple) to $(H,Z')$ to obtain $d,g_1,g_2$ and $z$ as in [tested](3_probes.md#27_compression/3_probes::lem::tested) with $q_H(z)\ne1$. Lift the defining word taking lifts of the letters and using $\widehat x$, so $\widehat z\in\widehat P_H$ by normality. This gives the rank bound on the three layers of every $M_\nu$ in weighted sum.

2. **The second word.** In $q_H(P_H)$ the conjugates of $q_H(z)$ under $H$ generate a nontrivial product of simple groups by [normal](../25_comparison/5_perfect.md#25_comparison/5_perfect::lem::normal). By [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) the conjugators of $Z'$-length at most $\lceil2X\rceil$ suffice. As the generated product is centerless one can first make $q_H([z,z^a])$ nonidentity and then choose $b$ with

   $$
            z'=[[z,z^a],z^b],\qquad q_H(z')\ne1,
                    \qquad a,b\in (Z')^{\lceil2X\rceil}.
   $$

   On each $M_\nu$ replace all three diagonal blocks of the matrices of $z,z^a,z^b$ by identities, in a basis adapted to $C_\nu\le U_\nu\le M_\nu$. Conjugation preserves the ranks of the diagonal differences since $H$ preserves the flag. The cost per matrix equals the sum of these three ranks. The corrected word is trivial by the same three-block calculation as in [tested](3_probes.md#27_compression/3_probes::lem::tested). Thus for the lift $\widehat z'$ given by this word,

   $$
          \ell_i(z')\ll r_{\mathscr D}(\widehat x)+nK^{-10}.
   $$

3. **The side actions.** The image $q_H(z')$ lies in the product generated by conjugates of $q_H(x)$. Again use [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) to choose $\widehat c$ a conjugate of $\widehat x$ by a lift of a word in $(Z')^{\lceil2X\rceil}$ with $q_H([c,z'])\ne1$. Set $\widehat x_1=[\widehat c,\widehat z']$. It lies in $\widehat P_H$ and the asserted rank bound follows by [refined](#27_compression/4_layers::lem::refined), since $e^{-7u}=o(K^{-10})$.

   Every letter of $Z'$ has parent displacement at most $X^{26}$ and hence $\lambda_{\rm ret}\le1$ on any lift. The expanded word has a bounded number of occurrences of $\widehat x^{\pm1}$ and of lifted words of length at most $\lceil2X\rceil$ in $Z'$. By symmetry and subadditivity its normalized length is $O(\lambda_{\rm ret}(\widehat x)+X)$, giving the claimed multiplier. $\blacksquare$
