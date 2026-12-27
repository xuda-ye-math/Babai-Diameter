---
namespace: 30_exclusion/7_induction
imports:
  - ../29_selection/1_data.md
  - 1_data.md
  - 2_columns.md
  - 4_entropy.md
  - 5_orbits.md
  - 6_centralizers.md
---

# Induction on normal closures

Fix admissible data, the retained blocks, and $p_0$ as in the definition of a transition<sup>[transition](6_centralizers.md#30_exclusion/6_centralizers::def::transition)</sup>. At each enlargement we use the same $p_0$ to generate a normal subgroup. A failed centralizer test for the current element lets us choose one set of labels from $\mathscr Y$. A new test may use a different set.

---

<a id="30_exclusion/7_induction::def::invariant"></a>`def::invariant` << [30_exclusion/6_centralizers::def::transition](6_centralizers.md#30_exclusion/6_centralizers::def::transition), [30_exclusion/5_orbits::def::action](5_orbits.md#30_exclusion/5_orbits::def::action)

**Definition (A witness in a normal subgroup).**
At level $i$ take an abelian normal subgroup $A_1\triangleleft H_i$ contained in $N_i$. We call $u$ a witness for this choice if

$$
                     1\ne u\in A_1\cap(\{p_0\}\cup F_i).
$$

Use [action](5_orbits.md#30_exclusion/5_orbits::lem::action) for $A_1,H_i$ with its block action $\sigma_{H_i}$, and the subgroup $\Theta_0$ of [orbits](5_orbits.md#30_exclusion/5_orbits::lem::orbits). The blocks remain fixed while the witness varies at this level.

---

<a id="30_exclusion/7_induction::lem::activity"></a>`lem::activity` << [def::invariant](#30_exclusion/7_induction::def::invariant), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected), [30_exclusion/4_entropy::def::deletion](4_entropy.md#30_exclusion/4_entropy::def::deletion)

**Lemma (Commutators with elements fixing a prescribed orbit).**
Let $u$ be a witness outside $Z(N')$. Given any $\Theta_0$-orbit $O$, there is a set $\mathcal Z$ of elements $[u,y]$ with $y\in H_i\cap V_{k^3}$, $\sigma_{H_i}(y)\in\Theta_0$ and $\sigma_{H_i}(y)|_O=1$, such that

$$
          \mathcal Z\subseteq A_1\cap V_{v_0/4},\qquad
          h(\mathcal Z)\ge a/2,\qquad
          r_{J_{i+1}}(w)\le k^3s\quad(w\in\mathcal Z).
$$

**Proof.**

1. **Choosing labels.** Since $u\in N_i\le N'$ and $u\in V_2$, [truncate](6_centralizers.md#30_exclusion/6_centralizers::lem::truncate) gives $g\in\mathcal G$ with $[u,p_0^g]\ne1$. Then

   $$
           z=g^{-1}ug\in V_{2+4n_0}\subseteq V_\rho,\qquad [z,p_0]\ne1.
   $$

   This uses normality of $T$ also in the last enlargement. By [selected](../29_selection/1_data.md#29_selection/1_data::def::selected), choose $U\in\mathscr Y$ with $|U\cap w C_T(z)|<e^{-a}|U|$ for every $w\in T$. Take $U_g$ from [cosets](6_centralizers.md#30_exclusion/6_centralizers::lem::cosets).

2. **Prescribing an orbit.** Write $\sigma'=\sigma_{H_i}$. Fix $x_1\in U_g$ and record the cosets

   $$
                 \sigma'((x_1^{-1}x)^g)\Theta_0\qquad(x\in U_g).
   $$

   Keep a largest class. For an anchor $x_2$ in this class, $\sigma'((x_2^{-1}x)^g)$ now belongs to $\Theta_0$ by local multiplication. Record its restriction to $O$ and again keep a largest class $U'$. The two log losses total at most

   $$
              \log[\Theta:\Theta_0]+\log(R_b!)=o(m)
   $$

   by [orbits](5_orbits.md#30_exclusion/5_orbits::lem::orbits). All conjugated differences used here belong to $H_i\cap V_{k^3}$ by [cosets](6_centralizers.md#30_exclusion/6_centralizers::lem::cosets). Choose $x_3\in U'$ and put

   $$
        y_x=(x_3^{-1}x)^g,\qquad
        \mathcal Z=\{[u,y_x]:x\in U'\}.
   $$

   Exact multiplication of the permutations gives the required conditions on $\sigma'(y_x)$, applied also to the new differences. As $A_1\triangleleft H_i$, every such commutator lies in $A_1$. Its radius is at most $4+2k^3<v_0/4$. Equality of two commutators for $x,x'$ implies $y_{x'}^{-1}y_x\in C_T(u)$ by cancellation. Therefore $(x')^{-1}x\in C_T(z)$. Each fiber has size less than $e^{-a}|U|$, so

   $$
                h(\mathcal Z)\ge a-2m-o(m)\ge a/2
   $$

   by [sizes](1_data.md#30_exclusion/1_data::lem::sizes).

3. **Displacement.** If $i=n$, $J_{i+1}=0$. Otherwise use the chosen word of $g$ in the commutator and assign $x_3^{-1}x\in\partial U$ to $\mathcal D$. If $u\in F_i$, assign it to $F_{i+1}$, so erasing gives the identity. In the remaining case $u=p_0$ and the erased word gives

   $$
                   [p_0,(x_3^{-1}x)^{g^\circ}]=1
   $$

   because $p_0$ centralizes $\mathcal D$. The word has length $O(k)$ in each case. Thus [erase](6_centralizers.md#30_exclusion/6_centralizers::lem::erase) gives $O(ks)\le k^3s$, as claimed. $\blacksquare$

---

<a id="30_exclusion/7_induction::lem::next"></a>`lem::next` << [def::invariant](#30_exclusion/7_induction::def::invariant)

**Lemma (A central element after enlargement).**
If $A_1$ has a witness at level $i$, it has a witness at that level in $Z(N')$.

**Proof.**
Starting with the given $u$, maintain a list of processed $\Theta_0$-orbits, initially empty. On their union require $|\lambda_C(u)-1|\le\theta$. If $u\in Z(N')$ stop. Otherwise some orbit is unprocessed, since if all blocks satisfied this estimate we would have

$$
      \|\pi(u)-I\|\le\theta+P^{-75}<\sqrt{2\gamma}
$$

contrary to $u\ne1$ and the trace gap. Choose any unprocessed orbit $O$ and take $\mathcal Z$ from [activity](#30_exclusion/7_induction::lem::activity). For every $w=[u,y]\in\mathcal Z$,

$$
            \lambda_C(w)=
             \lambda_C(u)\overline{\lambda_{\sigma_{H_i}(y)^{-1}C}(u)}
                             +O(P^{-75})
$$

by [action](5_orbits.md#30_exclusion/5_orbits::lem::action). The permutation preserves the processed orbits and fixes each block in $O$. Thus on the union of all these orbits $|\lambda_C(w)-1|\le2\theta+O(P^{-75})\le3\theta$.

By [digits](5_orbits.md#30_exclusion/5_orbits::lem::digits) retain a subset $\mathcal Z'$ of log size at least $a/2-o(m)>m$ whose scalar diameter on those blocks is at most $\theta/3$. By [return](4_entropy.md#30_exclusion/4_entropy::lem::return) there are distinct $w,w'\in\mathcal Z'$ with $u'=w^{-1}w'\in F_i$. It lies in $A_1$, so it is another witness at the original level. On each of the indicated blocks [action](5_orbits.md#30_exclusion/5_orbits::lem::action) gives

$$
           |\lambda_C(u')-1|
              \le\theta/3+O(P^{-75})\le\theta .
$$

Replace $u$ by $u'$ and add $O$ to the list. The next use of [activity](#30_exclusion/7_induction::lem::activity) starts with a new witness of radius at most two and the full selected data. Thus the estimates are unchanged, while the number of processed orbits strictly increases. Finiteness forces a stop in $Z(N')$. $\blacksquare$

---

<a id="30_exclusion/7_induction::thm::exclusion"></a>`thm::exclusion` << [30_exclusion/1_data::as::environment](1_data.md#30_exclusion/1_data::as::environment), [30_exclusion/1_data::as::window](1_data.md#30_exclusion/1_data::as::window)

**Theorem (Exclusion of the soluble sample).**
There is no sequence with $P\to\infty$ satisfying [environment](1_data.md#30_exclusion/1_data::as::environment) and [window](1_data.md#30_exclusion/1_data::as::window) simultaneously.

**Proof.**
Suppose such a sequence exists. Take an admissible choice by [choose](1_data.md#30_exclusion/1_data::lem::choose), a suitable partition by [partition](2_columns.md#30_exclusion/2_columns::lem::partition) and $p_0$ by [retained](2_columns.md#30_exclusion/2_columns::lem::retained). Then $p_0$ centralizes $F_0$ and $\mathcal D$, and belongs to $\langle\mathcal D\rangle$. Thus $\langle p_0\rangle\triangleleft H_0$ is abelian, lies in $N_0$ and has the witness $p_0$.

Given an abelian normal subgroup with a witness at level $i<n$, [next](#30_exclusion/7_induction::lem::next) gives a witness in $Z(N')=Z(N_{i+1})$. The center is characteristic in $N_{i+1}\triangleleft H_{i+1}$ and is abelian. Since $F_i\subseteq F_{i+1}$, it supplies the next required subgroup with this witness.

At $i=n$ apply [next](#30_exclusion/7_induction::lem::next) once more. It gives a nonidentity element of $Z(\langle p_0^{L_{\rm ext}}\rangle)$. The latter normal closure is contained in $T$ by normality and is nontrivial. It is normal in $T$, so equals $T$ by simplicity. This contradicts $Z(T)=1$. $\blacksquare$
