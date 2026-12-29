---
namespace: 30_models/3_adaptive
imports:
  - 1_smoothing.md
  - 2_conjugates.md
  - ../1_foundations/1_notation.md
  - ../4_sections/1_setup.md
  - ../29_support/1_classes.md
  - ../29_support/2_models.md
  - ../29_support/3_blocks.md
  - ../29_support/4_centers.md
---

# Choosing the conjugators after the tests

---

<a id="30_models/3_adaptive::prop::separation"></a>`prop::separation` << [30_models/1_smoothing::def::path](1_smoothing.md#30_models/1_smoothing::def::path), [29_support/3_blocks::def::cover](../29_support/3_blocks.md#29_support/3_blocks::def::cover), [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Proposition (Projective separation on the short quotient).**
For every active representative, the projection $P_0$ of [cut](1_smoothing.md#30_models/1_smoothing::lem::cut) in the complexified representation has rank $p$ with

$$
 \begin{gathered}
 \tfrac14 fR^{-180}\le p \le f\exp(K^{.109}),\qquad
 \max_{g\in S_T^R}\|P_0 U_g-U_g P_0\|_2\le R^{-250}\sqrt f,\\
 \inf_{\substack{1\ne x\in S_T^{\lfloor R^{1/8}\rfloor}\\|\zeta|=1}}
        \|(U_x-\zeta I)P_0\|_2> R^{-90}\sqrt f .
 \end{gathered}
$$

**Proof.**
Write $\psi=\psi_i$, $\Omega=\Omega_i$, $\mathcal V_s=S_T^{\lfloor s\rfloor}$, $\mathcal W_s=\Omega^{\lfloor s\rfloor}$. By [center](../29_support/4_centers.md#29_support/4_centers::prop::center) and [cut](1_smoothing.md#30_models/1_smoothing::lem::cut) the upper rank and commutation bounds hold. For the lower rank bound it suffices to prove separation, since the action on the range of $P_0$ has displacement at most $2\sqrt p$ from any unit scalar, and there is a nonidentity letter by activity.

**Starting word.** Suppose the separation fails at $x,\zeta$. By [injective](../29_support/3_blocks.md#29_support/3_blocks::lem::injective) the projected $x$ is nontrivial. Choose $s\in S_T$ such that $a=[x,s]$ has $\psi(a)\ne1$ by [source](../29_support/2_models.md#29_support/2_models::lem::source). Then

$$
 |a|_{S_T}\le 4R^{1/8},\qquad
 \|D_a P_0\|_2\le 4R^{-90}\sqrt f .
$$

Indeed expand $U_xU_s-U_sU_x$ with $U_x-\zeta I$ in place of $U_x$, then move $P_0$ past the suffixes at total cost $O(R^{-250}\sqrt f)$. By the same commutation estimate, any conjugate of $a^{\pm1}$ by a word of length at most $R^{1/4}$ has displacement on $P_0$ at most $5R^{-90}\sqrt f$. For products of up to $6^{m+1}=R^{o(1)}$ such conjugates this becomes at most $R^{-85}\sqrt f$ by telescoping. All such products have length at most $R^{1/3}$. Thus for every segment derivative $C$ and each of these products $y$,

$$
 \|D_y C\|_2+\|C D_y\|_2\le R^{-70}\sqrt f
$$

by [cut](1_smoothing.md#30_models/1_smoothing::lem::cut). All the matrices used in [contract](2_conjugates.md#30_models/2_conjugates::lem::contract) are real on the original space.

**A family of lists.** Let $\ell$ be the chain bound of [tests](../29_support/2_models.md#29_support/2_models::lem::tests) for $\Omega$, using [orbit](../29_support/2_models.md#29_support/2_models::lem::orbit), enlarged to an integer at least two. Put $d_*=\lceil K^{.35}\rceil$, $f_i=h(\Omega)$ and

$$
 \begin{gathered}
 b_j=\frac{f_i}{\ell(2\ell)^j},\quad
 t_j=(d_*+m-j+2)\ell,\quad n_j=(\ell+1)^{d_*}(1+\ell^2)^{m-j},\\
 r_j=R^{1/3-j},\qquad 0\le j\le m.
 \end{gathered}
$$

Here $m=O(K^{.48})$, $\log n_0=O((m+d_*)\log K)=o(K^{.49})$ and $b_m\ge f\exp(-o(K^{.49}))$. Let $\mathcal E_j$ be all products of at most $6^j$ conjugates of $a^{\pm1}$ by elements of $\mathcal V_{(j+2)\ell}$. For every nonempty list $\mathcal F\subseteq\mathcal V_{t_j}$ of at most $n_j$ elements, define

$$
 Y_j(\mathcal F)=\{y\in\mathcal E_j:
       \|D_{y^s}v_{2j a_R}\|\le r_j\text{ for all }s\in\mathcal F\}.
$$

We prove by induction that $h(\psi Y_j(\mathcal F))\ge b_j$ for every allowed list. At $j=0$ all conjugates used have displacement at most $r_0$ even after a further conjugation by a list element, by the word lengths and the letter displacement bound. By [tests](../29_support/2_models.md#29_support/2_models::lem::tests) and [source](../29_support/2_models.md#29_support/2_models::lem::source) at most $\ell$ conjugates of $\psi(a)$ by $\mathcal W_\ell$ detect every nontrivial element of $\mathcal W_2$. Recording how $\Omega$ conjugates them distinguishes its letters. Each result is in $\psi\mathcal E_0$, giving the initial bound.

**Induction.** Fix an allowed list $\mathcal F$ at step $j+1$. Starting at $\mathcal F'=\mathcal F$, add sets $\mathcal F g$ with $g\in\mathcal V_\ell$ whenever this strictly increases the common centralizer of $\psi Y_j(\mathcal F')$ within $\mathcal W_{X^{50}}$. The sets of tests decrease under inclusion, so reading this sequence backwards gives fewer than $\ell$ strict changes by [tests](../29_support/2_models.md#29_support/2_models::lem::tests). The radius never exceeds $t_j$ and even one additional trial uses at most $(\ell+2)|\mathcal F|\le n_j$ elements. The induction hypothesis applies throughout.

Write $Y_0'=Y_j(\mathcal F')$ at termination. Then the projected family

$$
 \psi\left(\bigcup_{g\in\mathcal V_\ell}
          Y_j(\mathcal F'\cup\mathcal Fg)^g\right)
$$

has trivial common centralizer within $\mathcal W_{X^{10}}$. Indeed a candidate conjugated by $\psi(g)^{-1}$ is still in the larger ball, and centralizes $\psi Y_j(\mathcal F'\cup\mathcal F g)$. By termination it centralizes $\psi Y_0'$. This holds for all $g$, so testing one nonidentity element of $\psi Y_0'$ using [tests](../29_support/2_models.md#29_support/2_models::lem::tests) suffices. Choose at most $\ell$ members of the union giving this trivial centralizer. Testing them by conjugation by inverses of elements of $\psi Y_0'$ separates all those elements, since pairwise differences are in $\mathcal W_{X^{10}}$.

Thus some $x$ in the union gives at least $\exp(b_j/\ell)$ values $\psi(y^{-1}xy)$, $y\in Y_0'$. Choose one $y$ per value. Each $x^s$ for $s\in\mathcal F$ satisfies the displacement bound at the start of this step since $(z^g)^s=z^{sg}$. The same is true for the selected $y^s$. All have the derivative estimates in the starting paragraph.

The $\lceil R^{30}\rceil$-fold products are in $\mathcal V_{R^{40}}$, whose log size is at most $fR$ by [center](../29_support/4_centers.md#29_support/4_centers::prop::center). Apply [contract](2_conjugates.md#30_models/2_conjugates::lem::contract) on the next two segments. Taking left differences from a fixed output retains distinct projected values and gives elements of $Y_{j+1}(\mathcal F)$. Each uses at most six old products, and conjugator lengths for the original atoms increase by at most $\ell$. The new log size is at least $b_j/\ell-f/R^2\ge b_{j+1}$, proving the induction.

**Descent in one soluble subgroup.** By [derivatives](1_smoothing.md#30_models/1_smoothing::lem::derivatives) the endpoint $v_M$ is within $R^{1003}$ of $v$. Since $r_m\le R^{1/3}X^{-C_{\rm tiny}}$, [center](../29_support/4_centers.md#29_support/4_centers::prop::center) gives a single soluble subgroup $J_0\le L_i$ of derived length at most $d_*$ and the indicated left coset cover for the projections of all tested conjugates at step $m$. Their lengths are less than $R^{1/2}$.

For $0\le i'\le d_*$ and a list $\mathcal F$ in $\mathcal W_{i'\ell}$ containing $1$, of size at most $(\ell+1)^{i'}$, set

$$
 B_{i'}(\mathcal F)=
   \{y\in\mathcal W_{X-2i'\ell}: y^s\in J_0\text{ for }s\in\mathcal F\},
 \qquad H_{i'}(\mathcal F)=\langle B_{i'}(\mathcal F)\rangle\le J_0 .
$$

Lift the list letter by letter to $\mathcal V_{t_m}$, lifting the identity to the identity. The projected output of the induction at this list has log size at least $b_m$. Record the left coset of every specified conjugate. The log cost $n_m f e^{-K^{.49}}$ is $o(b_m)$. A nontrivial left difference with equal records belongs to $B_{i'}(\mathcal F)$ since $2R^{1/3}<X-2i'\ell$. Thus all these groups are nontrivial.

Start with $i'=0,\ \mathcal F=\{1\}$. If $i'<d_*$ and the current group has derived length $j'\ge1$, choose a nonidentity word $z$ in its last nontrivial derived group of $\Omega$-length at most $X^{10}$. This is possible by [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words), since $X^2 4^{d_*}=X^{2+o(1)}$. Use [tests](../29_support/2_models.md#29_support/2_models::lem::tests) to take at most $\ell$ elements $g$ of $\mathcal W_\ell$ such that the $z^g$ jointly detect every nonidentity element of $\mathcal W_{X^{10}}$.

Enlarge the list to $\mathcal F''=\mathcal F\cup\bigcup_g\mathcal F g^{-1}$ and increment $i'$. The new group and each of its conjugates by $g^{-1}$ lie in the old group, by the list condition and the decrease of $2\ell$ in the radius.

If the derived length were unchanged, choose a nonidentity $w$ of the same length bound in the new last derived group. Every $w^{g^{-1}}$ belongs to the old last derived group, which is abelian. Hence $w$ commutes with every $z^g$, impossible. Each step therefore decreases the derived length strictly. Nontriviality through $d_*$ steps is a contradiction. $\blacksquare$
