---
namespace: 23_soluble/2_return
imports:
  - ../19_caps/1_windows.md
  - ../21_decoding/6_phases.md
  - ../22_return/1_columns.md
  - ../22_return/4_return.md
  - ../22_return/5_layers.md
  - ../22_return/6_reset.md
---

# Passing through all the retained blocks

---

<a id="23_soluble/2_return::thm::empty"></a>`thm::empty` << [19_caps/1_windows::def::activity](../19_caps/1_windows.md#19_caps/1_windows::def::activity), [22_return/5_layers::def::long](../22_return/5_layers.md#22_return/5_layers::def::long)

**Theorem (Exclusion by the short and second models).**
Let $T$ have trivial soluble radical, and take a symmetric set $\Omega$ of automorphisms containing $1$, generating a group containing $\operatorname{Inn}T$, with

$$
                    \omega(V_s)\subseteq V_{s+2}\quad(s\ge1,\ \omega\in\Omega).
$$

There cannot be a short model with centralizer activity and a second model at the return scale as specified.

**Proof.**
Assume the two models exist. Use [joint](../21_decoding/6_phases.md#21_decoding/6_phases::prop::joint), then take the sets and layers of [layers](../22_return/5_layers.md#22_return/5_layers::def::layers) with $R,m$ from [overlap](../22_return/4_return.md#22_return/4_return::lem::overlap). Write $U=U_{\rm test}$. We use

$$
      p_0\in\partial B\subseteq\mathcal D,\qquad
      \partial U\subseteq\mathcal D,\qquad [\mathcal D,\mathcal D]=1 .
$$

For $z\in V_{e(.47)}$ with $[z,p_0]\ne1$, every left coset of $C_T(z)$ contains less than an $e^{-a+h_*}$ fraction of $U$, by [inherit](../19_caps/1_windows.md#19_caps/1_windows::lem::inherit). Here $a-h_*\ge5m$.

By [initial](../22_return/1_columns.md#22_return/1_columns::lem::initial) the element $p_0$ centralizes $F_0$, as $s_c=o(\sqrt d)$ and $2R<L$. It centralizes $H_0$ and hence belongs to $\mathcal U_0$. We prove $\mathcal U_j\ne\varnothing$ for every $j$.

**One more block.**
Let $j<\ell$ with $\mathcal U_j\ne\varnothing$ and $\Sigma=\mathcal D\cup F_{j+1}$. Test $u\in\mathcal U_j$ for commutation with every $gp_0g^{-1}$ for $g\in\Sigma^{n_0}$. Conjugation by a letter increases the radius by at most $4R$. A passing element therefore centralizes $N_{j+1}$ by [truncate](../22_return/5_layers.md#22_return/5_layers::lem::truncate). It lies in $N_j\le N_{j+1}$ and in $\{p_0\}\cup F_{j+1}$, so belongs to $\mathcal U_{j+1}$.

For a failing $u$ fix a witnessing word $g$. Then $z=g^{-1}ug$ fails to commute with $p_0$ and has radius at most $(4n_0+2)R<e(.47)$ since $n_0=O_{\gamma_+}(K)$ and $R\le e(.4608)$. Fix $x_*\in U$. For each $x\in U$ put $c_x=x_*^{-1}x\in\mathcal D$. Designate each letter of $g$ as coming from one of the two sets in $\Sigma$ and remove those from $F_{j+1}$ to form $g^\circ$. Consider

$$
         w_x=(g c_x g^{-1})(g^\circ c_x(g^\circ)^{-1})^{-1}.
$$

The word consists of at most $4n_0+2$ letters in $V_{2R}$. Removing the designated letters and their inverses leaves the identity word in $\mathcal D$, in the sense that its product is $1$. By [delete](../22_return/4_return.md#22_return/4_return::lem::delete),

$$
                    r_{J_j^+}(w_x)\le v s_c,\qquad w_x\in V_{vR/4},
$$

since $n_0=o(v)$. We have $w_xH_j=g c_x g^{-1}H_j$. Taking one representative for each such coset, [overlap](../22_return/4_return.md#22_return/4_return::lem::overlap) gives fewer than $e^m$ representatives, since distinct cosets cannot have a left difference in $F_j\subseteq H_j$. Retain a fraction at least $e^{-m}$ of $U$ for which

$$
                     g(y^{-1}x)g^{-1}\in H_j
$$

for every retained pair. Among these elements $g c_x g^{-1}$ take one representative from each left coset of $C_T(u)$, obtaining $\mathcal X$. Two of the original elements give the same coset precisely when $y^{-1}x\in C_T(z)$. Thus $h(\mathcal X)\ge a-h_*-m\ge4m$. The representatives lie in $V_{v^{1/3}R}$ as $4n_0+1<v^{1/3}$.

For a left difference of representatives consider

$$
                    [u,g(y^{-1}x)g^{-1}].
$$

Delete the designated letters as before. If $u\in F_j$, also delete $u$ and its inverse, allowed since $F_j\subseteq F_{j+1}$. Otherwise $u=p_0$. The remaining word consists of letters in $\mathcal D$ and evaluates to $1$, since $y^{-1}x\in\partial U\subseteq\mathcal D$. At most $4n_0+4=o(v)$ letters are used, so [delete](../22_return/4_return.md#22_return/4_return::lem::delete) gives displacement on $J_j^+$ at most $v s_c$. This verifies all hypotheses of [reset](../22_return/6_reset.md#22_return/6_reset::lem::reset) for each failing $u$. A passing element exists, proving the induction.

**The final orbit.**
Now $J_\ell=J_\ell^+=0$ and $F_\ell=V_{2R}$. Test $u\in\mathcal U_\ell$ for commutation with all $\omega(p_0)$ for $\omega\in\Omega^{n_0}$. For a failure choose a witnessing $\omega$ and use $z=\omega^{-1}(u)$, of radius at most $2R+2n_0<e(.47)$. From the $\omega(c_x)$, $x\in U$, take representatives of distinct left cosets of $C_T(u)$.

As above their log number is at least $a-h_*$. All lie in $V_{R+2n_0}\subseteq F_\ell$, so their left differences lie in $H_\ell$. The displacement requirement is automatic on $J_\ell^+=0$. Apply [reset](../22_return/6_reset.md#22_return/6_reset::lem::reset) once more.

A passing element $u$ centralizes $N=\langle\omega(p_0):\omega\in\langle\Omega\rangle\rangle$ by [truncate](../22_return/5_layers.md#22_return/5_layers::lem::truncate). This subgroup is normal in $T$ because the action includes all inner automorphisms. In particular $N_\ell\le N$. Thus $1\ne u\in Z(N)$, a nontrivial abelian normal subgroup of $T$, a contradiction. This final argument also applies when $V_{2R}$ generates a proper subgroup. $\blacksquare$
