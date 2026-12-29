---
namespace: 26_ranks/4_history
imports:
  - 1_actions.md
  - ../25_comparison/5_perfect.md
---

# Combining ranks over an ordered sequence

The differences used at distinct stages lie in different matrix spaces. To bound the rank in their sum we evaluate one minor at a sequence of two-point choices. Each choice may depend on the entire suffix.

---

<a id="26_ranks/4_history::lem::multiplicity"></a>`lem::multiplicity`

**Lemma (Two choices after a suffix).**
Let $E_i$ be finite dimensional spaces over an infinite field, $v_i\in E_i$, $1\le i\le m$. For independent uniform bits $\epsilon_i$ let

$$
          Z_i=b_i(\epsilon_{i+1},\ldots,\epsilon_m)+\epsilon_i v_i
$$

for arbitrary functions $b_i$ into $E_i$. For a polynomial $P$ separately homogeneous of degrees $a_i$ with $P(v_1,\ldots,v_m)\ne0$ we have

$$
          \mathbb E\operatorname{mult}_{(Z_i)}P\le\tfrac12\sum_i a_i,
$$

where the multiplicity at $z$ is the least total degree in the nonzero expansion $P(z+u)$ in new variables $u$.

**Proof.**
Induct on $m$, starting with a nonzero constant. Write $Q(z)=P(v_1,z)$ on the tail and fix the tail bits with resulting point $z$. Let $l=\operatorname{mult}_z Q$ and choose a nonzero coefficient of a monomial $u^\beta$ of degree $l$ in $Q(z+u)$. The coefficient $R(x)$ of $u^\beta$ in $P(b_1+xv_1,z+u)$ has degree exactly $a_1$, with this nonzero leading coefficient by homogeneity. At $e=0,1$,

$$
    \operatorname{mult}_{(b_1+ev_1,z)}P\le l+\operatorname{mult}_e R .
$$

Indeed the substitution on the first space is linear in the perturbation from this point and cannot lower the least degree. The two multiplicities of $R$ sum to at most $a_1$, so conditional averaging gives at most $l+a_1/2$. Apply induction to $Q$. $\blacksquare$

---

<a id="26_ranks/4_history::cor::two_values"></a>`cor::two_values`

**Corollary (Rank at the differences).**
For matrices $Z_i,v_i$ of a common shape as in [multiplicity](#26_ranks/4_history::lem::multiplicity), suppose $\operatorname{rank}\sum_i c_i Z_i\le r$ for every bit string and all scalars $c_i$. Then $\operatorname{rank}\sum_i v_i\le2r$.

**Proof.**
If the latter rank is $l>0$, take an $l$-minor nonzero at $\sum_i v_i$. Evaluate this minor at $\sum_i c_i V_i$ in matrix variables $V_i$. A coefficient of a monomial $\prod_i c_i^{a_i}$ remains nonzero at the $v_i$. This coefficient is separately homogeneous of degrees $a_i$ with sum $l$. At each realization $Z_i$, for all $c_i$ the minor vanishes to order at least $l-r$ in the perturbation matrices by expansion in columns. Since the field is infinite the same holds for every coefficient. Apply [multiplicity](#26_ranks/4_history::lem::multiplicity) to get $l-r\le l/2$. $\blacksquare$

---

<a id="26_ranks/4_history::def::history"></a>`def::history` << [26_ranks/1_actions::def::entry](1_actions.md#26_ranks/1_actions::def::entry), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family), [25_comparison/5_perfect::def::perfect](../25_comparison/5_perfect.md#25_comparison/5_perfect::def::perfect)

**Definition (A sequence of restrictions).**
Start at a level with rank bound $\rho$. Fix the spaces $E$ throughout this sequence. Use $i$ to number the restrictions for which a charge will be made. Let $\Gamma_i$ be the subgroup before the $i$-th such restriction, and $\Delta_i\le\Gamma_i$ the resulting subgroup. We allow arbitrary further restrictions before $\Gamma_{i+1}\le\Delta_i$. Each $\Gamma_i$ is a subgroup of the original input group. Use $A_{i,E,s}$ for the two image algebras at $\Gamma_i$, with the actions restricted to $\widehat P_{\Gamma_i}$. Write $T_y$ for conjugation on the ambient endomorphism space.

At the $i$-th restriction there is $x_i\in\Gamma_i$ whose lifts centralize $\widehat P_{\Delta_i}$. This is the only centralization required. For arbitrary choices $y_i=x_i^{g_i}$ with $g_i\in\Delta_i$, put

$$
 D_{i,E,s}=(T_{y_i}-I)A_{i,E,s},\qquad
 B_{i,E,s}=\sum_{l<i}D_{l,E,s}.
$$

We also use $B_{m+1,E,s}$ after a sequence of $m$ charges, with $\Gamma_{m+1}=\Delta_m$ if there are no intervening restrictions. The conjugation by $y_i$ fixes the image algebras at $\Delta_i$ pointwise by [equality](1_actions.md#26_ranks/1_actions::lem::equality) and normality of $\widehat P_{\Delta_i}$.

---

<a id="26_ranks/4_history::lem::total"></a>`lem::total` << [def::history](#26_ranks/4_history::def::history), [26_ranks/1_actions::def::entry](1_actions.md#26_ranks/1_actions::def::entry), [26_ranks/1_actions::def::family](1_actions.md#26_ranks/1_actions::def::family)

**Lemma (The entire sum of difference spaces).**
At each prefix we have

$$
               \sum_{E,s}a_E\operatorname{urk} B_{i,E,s}\le 2\rho .
$$

Moreover all the earlier $B_{l,E,s}$, $l\le i$, are closed under independent left and right multiplication by $A_{i,E,s}$.

**Proof.**
For the bound take a prefix of $m$ charges. In each block $(E,s)$ choose $a_{l,E,s}'\in A_{l,E,s}$ for $1\le l\le m$ such that the sum of $v_{l,E,s}=(T_{y_l}-I)a_{l,E,s}'$ has maximum rank in $B_{m+1,E,s}$. For a bit string put

$$
       z=y_1^{\epsilon_1}\cdots y_m^{\epsilon_m},\qquad
       g_l'=y_{l+1}^{\epsilon_{l+1}}\cdots y_m^{\epsilon_m}.
$$

For a single block suppress $E,s$. Since $g_l'\in\Gamma_l$ the matrix $T_{g_l'}^{-1}a_l'$ belongs to $A_l$. All earlier $T_{y_h}$ fix $A_l$ pointwise. Hence

$$
      (T_z-I)T_{g_l'}^{-1}a_l'
               =a_l'-T_{g_l'}^{-1}a_l'+\epsilon_l v_l .
$$

The first two terms on the right depend only on the suffix. Clear the weights by a common denominator $N$ and use $Na_E$ copies of each block. For any linear combination over $l$ the block on the left is $T_z-I$ applied to a matrix in the input algebra. The rank on the direct sum is bounded by $N\rho$ by [entry](1_actions.md#26_ranks/1_actions::def::entry), since $z$ lies in the input group. Apply [two_values](#26_ranks/4_history::cor::two_values) and divide by $N$. This proves the estimate for arbitrary prefixes.

For $h<i$ every $b\in A_i$ belongs to $A_h$ and is fixed by $T_{y_h}$. Thus left or right multiplication by $b$ takes $D_h$ into $D_h$. This proves the remaining assertion. $\blacksquare$
