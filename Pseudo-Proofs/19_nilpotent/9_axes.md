---
namespace: 19_nilpotent/9_axes
imports:
  - 1_filtrations.md
  - 6_corrections.md
  - 7_relative.md
  - ../17_shifts/8_tail.md
  - 8_nilpotent_tail.md
---

# From local modules to a bound for the derived length

An axis is one of the tables $D_i$. The hypotheses below concern the axes retained for a particular application. No additional bound on their number is required.

---

<a id="19_nilpotent/9_axes::as::local_modules"></a>`as::local_modules` << [19_nilpotent/1_filtrations::def::primary_parts](1_filtrations.md#19_nilpotent/1_filtrations::def::primary_parts), [19_nilpotent/6_corrections::def::correctable_tables](6_corrections.md#19_nilpotent/6_corrections::def::correctable_tables), [19_nilpotent/6_corrections::as::volume_bound](6_corrections.md#19_nilpotent/6_corrections::as::volume_bound), [19_nilpotent/7_relative::def::power_subgroups](7_relative.md#19_nilpotent/7_relative::def::power_subgroups)

**Assumption (The nilpotent power subgroup and its local actions).**
Use the permutation group $G$, tables with union $S$ and parameters of the support and volume assumption. Suppose there are an integer $L_*\ge1$ and a finite set $\mathcal Q$ of primes containing every prime divisor of $L_*$ such that

$$
                 \log L_*\ll K^{.5+310t},\qquad
                 |\mathcal Q|\le K^{C_2},\qquad
                 B=\langle(s^{L_*})^g:s\in S,\ g\in G\rangle
                 \ \text{is nilpotent}
$$

with $C_2$ fixed. For each $O$ and $p\notin\mathcal Q$ with $P=\operatorname{Syl}_p(B_O)\ne1$, require a faithful action of $P$ on a finite abelian $p$-group $V$ with $\log_p |V|\le R^{C_2}$. On this group, for every $s\in S$, $g\in G$, and the $p$-part $u$ of the restriction of $(s^{L_*})^g$ to $O$, require

$$
                       (u-1)^a V=0
$$

for one integer $a=a(O,p)\ge1$ with $4a<p$.

---

<a id="19_nilpotent/9_axes::thm::axis_depth"></a>`thm::axis_depth` << [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series), [19_nilpotent/6_corrections::def::correctable_tables](6_corrections.md#19_nilpotent/6_corrections::def::correctable_tables), [19_nilpotent/6_corrections::as::volume_bound](6_corrections.md#19_nilpotent/6_corrections::as::volume_bound), [as::local_modules](#19_nilpotent/9_axes::as::local_modules)

**Theorem (Derived length for correctable axes).**
Suppose the tables are correctable and the support, volume and local module assumptions hold. Assume also

$$
               |\Omega|\le X^5,\qquad \log|G|\le X^5 ,
$$

and for each $O$ assume $G\to G_O\times G_Q$ is onto except for $Q$ of total mass at most $\kappa/100$. Here $\mu(Q)$ is the sum of the point masses in $Q$. Then

$$
                       \operatorname{dl}G\ll\log(2K).
$$

**Proof.**
The trivial group needs no argument. In the other cases $S$ is symmetric, contains the identity and generates $G$. Let $B_*$ be the normal product of Sylow factors of $B$ outside $\mathcal Q$ in [power_subgroups](7_relative.md#19_nilpotent/7_relative::def::power_subgroups). The local actions in the hypothesis cover all of $\theta(\mathcal D)$ in [good_depth](7_relative.md#19_nilpotent/7_relative::prop::good_depth) because primary projection on a nilpotent group is the cyclic primary part by [nilpotent_images](1_filtrations.md#19_nilpotent/1_filtrations::lem::nilpotent_images). We obtain

$$
                     d_*=\operatorname{dl} B_*\ll\log(2K).
$$

If $p\notin\mathcal Q$, then $p\nmid L_*$. For each $s\in S$ the cyclic $p$-part of $s^{L_*}$ belongs to the Sylow $p$ factor of $B$. It generates the same cyclic subgroup as $s_p$, since it equals $s_p^{L_*}$. Therefore $s_p\in B_*$.

Apply [short_tail](../17_shifts/8_tail.md#17_shifts/8_tail::thm::short_tail) with $A=G$, $Z=S$, normal subgroup $B_*$ and $d=d_*$. The requirements on $X,K,W'$, the invariant probability and movement of words through length $X^{3000}$ are part of the hypotheses. With

$$
           J=\max\{d_*,\lceil\log_2(2+|\mathcal Q|)\rceil\}
                   =O(\log(2K))
$$

the theorem gives that $G^{(J)}$ is nilpotent and every one of its elements has $S$-length at most $X^{20}$. By [tail_depth](8_nilpotent_tail.md#19_nilpotent/8_nilpotent_tail::prop::tail_depth), this subgroup has derived length $O(\log(2K))$. Adding $J$ proves the result. $\blacksquare$
