---
namespace: 14_extremum/4_records
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../4_sections/6_simple.md
  - ../6_diameter/3_socle.md
  - ../7_local/4_balls.md
  - ../8_soluble/4_visible.md
  - ../12_coordinates/2_sections.md
  - ../12_coordinates/3_adjoint.md
  - 1_dimension.md
  - 2_budget.md
  - 3_models.md
---

# Counting fibers over slow coordinates

All sections in this module use the same $X,Q,D_*,v_*,D_1$<sup>[scales](3_models.md#14_extremum/3_models::def::scales)</sup>. In particular the length allowed to test a quotient is independent of the number of earlier restrictions.

---

<a id="14_extremum/4_records::def::action"></a>`def::action` << [14_extremum/2_budget::as::counterexample](2_budget.md#14_extremum/2_budget::as::counterexample), [14_extremum/3_models::def::scales](3_models.md#14_extremum/3_models::def::scales), [12_coordinates/2_sections::def::selected](../12_coordinates/2_sections.md#12_coordinates/2_sections::def::selected), [12_coordinates/3_adjoint::def::cost](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::def::cost), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Definition (A group with its current letters).**
Take a stable $\Gamma\le P$ and a symmetric generating set $Y$ of $\Gamma$ containing $1$, with $Y\subseteq V_X$. Write

$$
     \Sigma=\alpha Y,\qquad
     f=\log|\Sigma|,\qquad C_s=A_0\cap\Sigma^{\lfloor s\rfloor}.
$$

Use $N,\ell$ from [cost](../12_coordinates/3_adjoint.md#12_coordinates/3_adjoint::def::cost). A selected coordinate $i$ is slow if $\Delta(L_i,\alpha_iY)\ge D_*$. Let $\pi$ be projection from $A$ to the product of the slow coordinate actions. Make this choice again whenever the group or its letters change. For each selected coordinate let

$$
 J_i=T_i\cap(\alpha_iY)^{2[L_i:T_i]+1},
       \qquad B_{i,s}=J_i^{\lfloor s\rfloor}.
$$

Product sets of real length always use the floor. Write

$$
             E_0=h_\flat+(k+L_k)^4,\qquad
             d_0=\lceil K^c\rceil!,\qquad
             E_1=K^{1+c}.
$$

The stabilizing index is at most $d_0$ with $\log d_0=O(K^c\lambda)$, and the log index of $A_0$ in $A$ is $O(E_1)$ by [stabilize](../12_coordinates/2_sections.md#12_coordinates/2_sections::lem::stabilize) and [geometry](2_budget.md#14_extremum/2_budget::lem::geometry).

---

<a id="14_extremum/4_records::lem::slow"></a>`lem::slow` << [def::action](#14_extremum/4_records::def::action), [7_local/4_balls::def::word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data), [14_extremum/3_models::def::scales](3_models.md#14_extremum/3_models::def::scales)

**Lemma (The inner generating set).**
For every selected factor, $J_i$ generates $T_i$ and $T_i\cap(\alpha_iY)^{\lfloor s\rfloor}\subseteq B_{i,s}$ for all $s\ge0$. For a slow factor we also have $D_{J_i}\ge D_* X^{-4}$, so all conclusions of [models](3_models.md#14_extremum/3_models::lem::models) apply.

**Proof.**
Use representatives of $L_i/T_i$ of length at most $[L_i:T_i]-1$. In a word representing an element of $T_i$ insert the representatives of its successive prefixes and their inverses as in [schreier](../6_diameter/3_socle.md#6_diameter/3_socle::lem::schreier). The result is a product of at most the original number of letters from $J_i$. Conversely every element of $L_i$ has length at most

$$
       [L_i:T_i]+(2[L_i:T_i]+1)\Delta(T_i,J_i)
$$

in $\alpha_iY$. Since $[L_i:T_i]=O(X)$ by [Kohl](../references.md#references::ref::Kohl), slowness and [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) give the stated inverse displacement bound. A section of order $|P|$ is isomorphic to $P$, as required. $\blacksquare$

---

<a id="14_extremum/4_records::lem::record"></a>`lem::record` << [def::action](#14_extremum/4_records::def::action), [6_diameter/3_socle::def::coordinates](../6_diameter/3_socle.md#6_diameter/3_socle::def::coordinates), [14_extremum/3_models::def::scales](3_models.md#14_extremum/3_models::def::scales), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (A record for a short subset).**
Let $T=P$ with balls $\mathcal B_s=V_s$, or take a slow $T_i$ with $\mathcal B_s=B_{i,s}$. Suppose a symmetric set $Z\subseteq\mathcal B_{X^{12}}$ containing $1$ generates $H\le T$. Use the socle coordinates<sup>[coordinates](../6_diameter/3_socle.md#6_diameter/3_socle::def::coordinates)</sup> of $H$ with letters $Z$ and parameter $Q$. Write $U_i$ for these individual factors, $S_i$ for the conditional inner letters, $h_i=\log|S_i|$, and $q_H$ for the map modulo the soluble radical.

Let $\varnothing\ne W\subseteq Z^{\lfloor Q^{1/5}\rfloor}$. Either $\log |q_H W|\le C E_0$, or some word $x$ of $Z$-length at most $Q^{1/4}$ has $q_H(x)$ in the socle and the following support restrictions. Its support contains a large factor. Every large factor in its support satisfies $h_i/\log|U_i|\ge h_\flat/B$.

Its support omits every source factor for which all members of $W$ induce the same isomorphism to the same destination factor.

In the second alternative, if all factors in the support have diameter at most $D_*$ in their conditional letters for $T=P$, or at most $D_1$ for a slow factor with its word balls, this is impossible.

**Proof.**
Use [models](3_models.md#14_extremum/3_models::lem::models) and, in a slow factor, [slow](#14_extremum/4_records::lem::slow). In either case there is a separated model on $\mathcal B_{X^{312}Q}$ of log dimension $O(k+L_k)$. The visible product from [visible](../6_diameter/3_socle.md#6_diameter/3_socle::lem::visible) has lifts in $\mathcal B_{X^{12}Q}$ with soluble kernel. Apply [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size) there. Recording the permutation of these visible factors and the full isomorphisms on them takes $O((k+L_k)^4)$ in log size by [Kohl](../references.md#references::ref::Kohl).

For each large factor with $h_i/\log|U_i|<h_\flat/B$, also record the full action of every candidate. First record the destination and the isomorphism modulo inner automorphisms, at log cost $O(K)$. Quotients within a class have length at most $2Q^{1/5}$ and induce elements of $S_i$. Thus one more label of log cost $h_i$ suffices. Since $h_i\ge K$ and $\sum\log |U_i|\le B$, these additional records cost $O(h_\flat)$.

If the bound on $q_H W$ fails, choose $w_1,w_2$ with equal records but distinct images modulo the radical. Their quotient $z=w_1^{-1}w_2$ centralizes each recorded source factor as well as every source factor with common action. The centralizer of the whole socle in the radical quotient is trivial. By [base](../6_diameter/3_socle.md#6_diameter/3_socle::lem::base), some letter $y$ of $\mathcal C$ has $q_H([z,y])\ne1$. Take $x=[z,y]$. Its length is at most $4Q^{1/5}+2Q^{1/10}\le Q^{1/4}$. It omits all the factors just described. If it involved only small ones, they would have been visible, which proves both support assertions.

Finally, if the stated diameter bounds held throughout this support, [isolate](../6_diameter/3_socle.md#6_diameter/3_socle::lem::isolate) would give every element of one large factor a lift over a soluble kernel in $\mathcal B_s$ with $s=X^{12}Q^2 D_*$ or $X^{12}Q^2 D_1$ respectively. In the first case $sX^{300}\le D X^{-C_L}$. In the second $sX^{300}\le v_*$. The separated long models of [models](3_models.md#14_extremum/3_models::lem::models) allow [simple_section](../4_sections/6_simple.md#4_sections/6_simple::thm::simple_section) at these radii, contradicting largeness. $\blacksquare$

---

<a id="14_extremum/4_records::cor::fibers"></a>`cor::fibers` << [def::action](#14_extremum/4_records::def::action), [6_diameter/3_socle::def::coordinates](../6_diameter/3_socle.md#6_diameter/3_socle::def::coordinates)

**Corollary (Short fibers).**
In $Y^{\lfloor Q^{1/5}\rfloor}$ every fiber of $\pi\alpha$ contains at most $\exp(C E_0)$ distinct images under $q_\Gamma$. In $\Sigma^{\lfloor Q^{1/5}\rfloor}$ every fiber of $\pi$ has size at most $\exp(C E_0)$.

**Proof.**
Apply [record](#14_extremum/4_records::lem::record) with $T=P$, $Z=Y$ and $W$ a fiber. A possible support avoids all slow coordinates. Small factors have diameter at most $Q^{1/100}$ by [polynomial_sections](1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections). Each unselected large factor in the support has log order less than $\xi B$ and meets the density condition, so [compare](2_budget.md#14_extremum/2_budget::lem::compare) bounds its diameter by $D_1$.

For any remaining selected coordinate the action has diameter less than $D_*$ by definition. Its conditional letters contain $T_i\cap(\alpha_iY)^{2[L_i:T_i]+1}$ since $Q$ exceeds this length. Rewriting an inner word as in [slow](#14_extremum/4_records::lem::slow) thus bounds the conditional diameter by $D_*$. This contradicts the final assertion of the record lemma, leaving the first bound. The second follows because the action $\alpha$ factors through $q_\Gamma$. $\blacksquare$
