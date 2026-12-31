---
namespace: 20_conjugates/5_contraction
imports:
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - ../12_states/2_fibres.md
  - ../19_paths/3_rank.md
  - ../19_paths/5_setting.md
  - 3_lists.md
  - 4_internal.md
---

# The transition when the path does not separate

The two assertions on lists allow us to follow the path without changing the quotient at each pair of segments. We pass to a new state once, using either a subgroup certificate or the final path center.

---

<a id="20_conjugates/5_contraction::prop::contraction"></a>`prop::contraction` << [19_paths/5_setting::as::active](../19_paths/5_setting.md#19_paths/5_setting::as::active), [19_paths/3_rank::def::separation](../19_paths/3_rank.md#19_paths/3_rank::def::separation), [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [12_states/2_fibres::def::certificate](../12_states/2_fibres.md#12_states/2_fibres::def::certificate), [11_residuals/2_quotients::def::limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit)

**Proposition (A subgroup certificate or a contraction).**
Under [active](../19_paths/5_setting.md#19_paths/5_setting::as::active), suppose the fixed path does not separate. There is a state obtained by one or two successive full inverse images, with $H'\le H$, $D'\le D$ and $N\le N'$, satisfying one of the following alternatives.

- There is a subgroup certificate for $H'$ at the layer immediately preceding it, and

  $$
           b'\ge f/(4M^3),\qquad r'=rR^{1201},\qquad \delta'\le\delta .
  $$

- There is just one passage and

  $$
           b'\ge f/(2M),\qquad r'=rR^{1/3-m},\qquad
           \delta'\le\delta+rR^{1155}.
  $$

In either case every passage uses generators of original length at most $2P^5$ in the preceding quotient. Each member of the final table has a lift in $H'$ of length at most $2P^5$ whose image in $Q$ belongs to $D_{R^{1201}}$.

**Proof.**

1. **Using a certificate.**
   If $\mathsf D$ of [passages](3_lists.md#20_conjugates/3_lists::def::passages) holds, take the full inverse images and the final table $A'$ given there. Its positive logarithmic size ensures the final quotient is nontrivial. Every specified lift $a\in H'$ satisfies $\ell_v(q(a))\le R^{1201}$. Apply [transfer](../12_states/1_state.md#12_states/1_state::lem::transfer) with $w=v=p/r$ and $t=R^{1201}$. This yields the first alternative with $p'=\mathcal R_{N,N'}p$. Even with two passages the displacement is measured at the initial center, so the same multiplier suffices.

2. **The final table.**
   Assume $\mathsf D$ fails. By [start](3_lists.md#20_conjugates/3_lists::lem::start), $\mathsf T_0$ holds. Given $\mathsf T_i$, [recover](3_lists.md#20_conjugates/3_lists::lem::recover) gives $\mathsf S_i$. When $i<m$, [advance](4_internal.md#20_conjugates/4_internal::lem::advance) then gives $\mathsf T_{i+1}$. This finite induction yields both assertions at $i=m$.

   Take $F=\{1\}$, belonging to both $\mathcal L_0$ and $\mathcal L_1$. The future projections form the empty set, so by [lists](3_lists.md#20_conjugates/3_lists::def::lists),

   $$
          T=E_m(F)=B_m(F)=\{x\in Q:\ell_{z_m}(x)\le R^{1/3-m}\}.
   $$

   Put $L=\langle T\rangle$. We have $h(T)\ge f/(2M)$ and
   $C_Q(\mathcal P(L))\cap q(\Omega_{P^6})=\{1\}$. By [bounds](3_lists.md#20_conjugates/3_lists::lem::bounds), $T$ is symmetric and contains $1$, and $T^{-1}T=T^2$ lies in $D_{R^{1200}}$ with original lengths at most $2P^5$. Since $\ker\rho_L=C_L(\mathcal P(L))$ by [projection](../12_states/1_state.md#12_states/1_state::lem::projection), this kernel meets $T^{-1}T$ only in $1$. Thus $\rho_L$ is injective on $T$.

3. **Changing the center.**
   Take $H'=H_L$ and $A'=\rho_L(T)$. This table generates $Q_L$ and $h(A')=h(T)>0$. For every $x\in T$ a shortest lift in $H$ belongs to $H'$ by [passage](../12_states/1_state.md#12_states/1_state::def::passage) and has length at most $2P^5$. By part 1 of [paths](../19_paths/3_rank.md#19_paths/3_rank::prop::paths), $\|z_m-v\|\le R^{1153}$. Applying [transfer](../12_states/1_state.md#12_states/1_state::lem::transfer) with $w=z_m$ and $t=R^{1/3-m}$ gives

   $$
      p'=\mathcal R_{N,N'}(rz_m),\qquad
      r'=rR^{1/3-m},\qquad
      \delta'\le\delta+r\|z_m-v\|\le\delta+rR^{1153}.
   $$

   This implies the second alternative. The subgroup and kernel inclusions in both cases follow from the same transfer lemma. $\blacksquare$
