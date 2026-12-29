---
namespace: 33_coordinates/1_coordinate
imports:
  - ../6_diameter/2_socle.md
  - ../7_local/3_chains.md
  - ../13_moments/3_detection.md
  - ../25_comparison/8_tower.md
  - ../26_ranks/7_trials.md
  - ../29_support/1_classes.md
  - ../29_support/2_models.md
  - ../29_support/3_blocks.md
  - ../30_models/9_cosets.md
  - ../31_screen/1_obstruction.md
  - ../32_progress/2_high.md
  - ../32_progress/3_low.md
---

# Detecting every short nonidentity coordinate

The kernel of the action on all support classes can have long generators. To test one coordinate we use generators of the setwise stabilizer of its class. Conjugating by them keeps the tests inside the kernel and costs only $O(K)$ letters per conjugation.

---

<a id="33_coordinates/1_coordinate::def::records"></a>`def::records` << [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing), [29_support/1_classes::def::classes](../29_support/1_classes.md#29_support/1_classes::def::classes), [29_support/3_blocks::def::blocks](../29_support/3_blocks.md#29_support/3_blocks::def::blocks), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step)

**Definition (The joint record).**
Take a trial whose table passes the two volume tests. For the representative indices of all retained blocks, including any inactive ones, put

$$
 \begin{gathered}
  \Theta_i=\theta_i\pi:\Gamma^\circ\to L_i,\qquad
  \Theta=(\Theta_i)_i,\qquad \Lambda=\Theta(\Gamma^\circ),\\
  Y^\circ_s=\Gamma^\circ\cap Y^{\lfloor s\rfloor},\qquad
  \mathcal V_s=\Theta(Y^\circ_s),\qquad V'_{i,s}=\Theta_i(Y^\circ_s).
 \end{gathered}
$$

These are increasing balls in the corresponding groups. By [position](../25_comparison/8_tower.md#25_comparison/8_tower::def::position), $Y_N\subseteq Y$. As $N\le\operatorname{Rad}\Gamma$, each of its elements is in $\Gamma^\circ$ and is killed by both $\alpha_\Gamma$ and $\Theta$. By [classes](../29_support/1_classes.md#29_support/1_classes::lem::classes) we have $V'_{i,s}\subseteq\Omega_i^{\lfloor s\rfloor}$ and also $V'_{i,s}\subseteq\Omega_i$ for $s\le e(.51)$. Below, $E$ has the size given in [passing](../29_support/1_classes.md#29_support/1_classes::def::passing), in particular $E=o(fK^{-c})$ for each fixed $c>0$ by [cost](../29_support/1_classes.md#29_support/1_classes::lem::cost).

---

<a id="33_coordinates/1_coordinate::lem::isolate"></a>`lem::isolate` << [def::records](#33_coordinates/1_coordinate::def::records), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [29_support/2_models::def::active](../29_support/2_models.md#29_support/2_models::def::active)

**Lemma (An active coordinate carrying almost all the information).**
Suppose there is no step. Some active $i$ and integers $z\ge2$, $w=ze(.46)\le e(.48)$ satisfy, for some $f_*\asymp f$,

$$
       h(V'_{i,s})\sim f_* \qquad(z\le s\le w).
$$

Every nonempty fiber $B'$ of $\Theta_i$ on $Y^\circ_{w/4}$ satisfies

$$
             h(\alpha_\Gamma B')\le f/K^8+O(E).
$$

**Proof.**
By [classes](../29_support/1_classes.md#29_support/1_classes::lem::classes) there are $O(K)$ classes. Thus the index of $\Gamma^\circ$ in $\Gamma$ has log size $O(K\log(2K))$. Take a representative of each old label in $Y$ and retain a largest fiber of the class permutation. Left division by one member gives elements of $Y^\circ_2$ still distinct in their old labels. By [record](../29_support/3_blocks.md#29_support/3_blocks::lem::record) each joint record costs at most $O(K^3)$ in old log size, and one old label costs at most $O(E)$ in joint log size. Thus by the first volume test,

$$
 f-O(K^3)\le h(\mathcal V_2)\le h(\mathcal V_{e(.482)})\le2f+O(E).
$$

Starting at 2, multiply by $e(.46)$ until the next endpoint would exceed $e(.48)$. The number of intervals tends to infinity, while the product of the ratios of successive log sizes is bounded. We can therefore choose an adjacent pair $z,w$ with $h(\mathcal V_w)\sim f_*=h(\mathcal V_z)$.

Let $\mathcal N$ be the joint records of all low elements of $Y^\circ_w$. This set contains the identity and has log size at most $f/K^8+O(E)$ by [low](../32_progress/3_low.md#32_progress/3_low::lem::low) and [record](../29_support/3_blocks.md#29_support/3_blocks::lem::record). Take $y\in\mathcal V_{w/2}\setminus\mathcal N$ and lift it to $x\in Y^\circ_{w/2}$, necessarily high. Choose one lift $c\in Y^\circ_{2z}$ per member of $C_\Lambda(y)\cap\mathcal V_{2z}$. The conjugates $x^c$ have the same joint record and length at most $w/2+4z<w$. Thus their old labels have log size $O(K^3)$.

Take a largest fiber of these labels. For any two conjugators $c,c'$ in this fiber the old label of $(c')^{-1}c$ centralizes $\alpha_\Gamma(x)$. Take all such differences, of length at most $4z<L'$, and adjoin $Y_N$. On this symmetric table containing $1$, [high](../32_progress/2_high.md#32_progress/2_high::lem::high) and [cosets](../30_models/9_cosets.md#30_models/9_cosets::thm::cosets) on radical fibers give log size of the old labels at most $fK^{-20}+O(E)+f/K^{.119}$, since the conjugacy record is constant. By [record](../29_support/3_blocks.md#29_support/3_blocks::lem::record) the joint records of the differences therefore have log size $o(f)$. Left division by one fixed conjugator preserves distinct joint records in the fiber. Consequently

$$
              h(C_\Lambda(y)\cap\mathcal V_{2z})=o(f)
$$

uniformly in $y$. Now use [projection](../13_moments/3_detection.md#13_moments/3_detection::lem::projection) at $t=z$, $s=w/2$, $v=w$. We have $s\ge2t$, $v\ge s+3t$ and $h(\mathcal N)\le f_*/4$. It gives a coordinate $i$ whose kernel on $\mathcal V_{w/2}$ is contained in $\mathcal N$. A fiber of $\Theta_i$ on $Y^\circ_{w/4}$ has left differences with joint records in $\mathcal N$, so it has at most $|\mathcal N|$ joint records. By [record](../29_support/3_blocks.md#29_support/3_blocks::lem::record) this proves the bound on old labels.

We also have $h(V'_{i,z})\ge f_*-h(\mathcal N)$, so $h(\Omega_i)\ge f/2$ and $i$ is active. The upper bound $h(V'_{i,w})\le h(\mathcal V_w)$ and monotonicity give the uniform volume conclusion. $\blacksquare$

---

<a id="33_coordinates/1_coordinate::lem::detect"></a>`lem::detect` << [def::records](#33_coordinates/1_coordinate::def::records), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [29_support/1_classes::def::classes](../29_support/1_classes.md#29_support/1_classes::def::classes), [29_support/2_models::def::active](../29_support/2_models.md#29_support/2_models::def::active)

**Lemma (Short tests for a whole support class).**
Suppose there is no step. For $i,z,w$ as in [isolate](#33_coordinates/1_coordinate::lem::isolate), put $q=\lfloor w/100\rfloor$. Every $x\in Y^\circ_q$ with $\Theta_i(x)\ne1$ is high.

**Proof.**
Let $H_i$ stabilize the support class $C_i$. By [classes](../29_support/1_classes.md#29_support/1_classes::lem::classes) its index is $O(K)$. Take a symmetric generating set $B_i$ of $H_i$ including $1$ in $Y^{O(K)}$. Indeed the right cosets have representatives of length less than the index, and inserting the corresponding representative and its inverse between consecutive letters of a word in $H_i$ gives such generators. Write $\Theta_i^+$ for the action of $H_i$ on all sources of $C_i$. On $\Gamma^\circ$ it restricts on the orbit $O_i$ to $\Theta_i$.

Fix $x$ as in the assertion. Take $m=\lceil10^4\gamma_+^{-2}\log(2d_+)\rceil=O(K)$ with the long model data of [orbit](../29_support/2_models.md#29_support/2_models::lem::orbit). On the candidate set $Y^\circ_{X^2}$ test commutation with $x^{B_i^j}$ for $0\le j\le m$ in the action $\Theta_i^+$. The test elements remain in $\Gamma^\circ$ by normality and have length at most $q+O(K^2)<X$. Every commutator used has length at most $2X^2+2X<Q^{.15}$. Thus by [classes](../29_support/1_classes.md#29_support/1_classes::lem::classes) it is trivial in $\Theta_i^+$ exactly when trivial in $\Theta_i$.

By [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) fewer than $m$ individual tests can cause strict drops in the common centralizer on this candidate set. Indeed in $L_i$ the candidate images lie in $\Omega_i^{\lfloor X^2\rfloor}$, the tests in $\Omega_i^X$, and $10(X+m X^2)<X^4$ is within the long model. Its multiplication error is less than $\gamma_+/100$. The commutation tests on candidates factor through their $\Theta_i$ images.

Apply [orbit_tests](../7_local/3_chains.md#7_local/3_chains::lem::orbit_tests) in $\Theta_i^+(H_i)$ to the images of $B_i$, $\{x\}$ and the candidate set, with $L=\lceil2X\rceil$. For $y\in Y^\circ_{2z}$ the conjugates by $B_i^L$ remain in $\Gamma^\circ$ and have length at most $2z+O(KX)<X^2$. The image group has log order at most $X$.

We obtain fewer than $m$ tests $x^{g_l}$, $g_l\in B_i^m$. If $y$ passes them in $\Theta_i^+$ then the normal closure of $\Theta_i^+(y)$ in $\Theta_i^+(H_i)$ centralizes $\Theta_i^+(x)$ by moving the conjugators across the commutator.

The group $\Theta_i^+(H_i)$ contains the direct product of the inner factors on $C_i$, since the socle lifts to $H_i$. This product has trivial centralizer in the action group, as conjugation of inner automorphisms recovers each source and isomorphism. A nontrivial normal subgroup therefore meets the product nontrivially by commutation, and the intersection is normal in the product, so contains a full simple factor. But $\Theta_i^+(x)$ acts nontrivially at every source by [classes](../29_support/1_classes.md#29_support/1_classes::lem::classes). Hence $\Theta_i^+(y)=1$.

Choose one lift $c\in Y^\circ_z$ per element of $V'_{i,z}$. The records

$$
                     \big(\Theta_i(x^{c g_l})\big)_l
$$

distinguish the chosen lifts. Indeed equal records for $c,c'$ say that $(c')^{-1}c$ passes every retained test in $\Theta_i$, hence also in $\Theta_i^+$. The preceding implication gives $\Theta_i(c')=\Theta_i(c)$. Here the $g_l$ may lie outside $\Gamma^\circ$, while the full conjugates belong to it.

If $x$ were low, all these conjugates would be low by invariance of the ranks. Each has length at most $q+O(K^2)+2z<w$. Their joint records would therefore belong to the exceptional set in the proof of [isolate](#33_coordinates/1_coordinate::lem::isolate). The log number of tuples would be at most $O(K)(f/K^8+O(E))=o(f)$, contradicting $h(V'_{i,z})\ge f/2$. $\blacksquare$

---

<a id="33_coordinates/1_coordinate::prop::progress"></a>`prop::progress` << [def::records](#33_coordinates/1_coordinate::def::records), [26_ranks/7_trials::def::trial](../26_ranks/7_trials.md#26_ranks/7_trials::def::trial), [26_ranks/7_trials::def::step](../26_ranks/7_trials.md#26_ranks/7_trials::def::step), [29_support/1_classes::def::passing](../29_support/1_classes.md#29_support/1_classes::def::passing), [6_diameter/2_socle::def::socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle)

**Proposition (Progress after both volume tests pass).**
A trial whose table passes both volume tests admits a step.

**Proof.**
Suppose otherwise. Use $i,z,w$ from [isolate](#33_coordinates/1_coordinate::lem::isolate) and $q$ from [detect](#33_coordinates/1_coordinate::lem::detect). Put $q'=\lfloor q/K^{12}\rfloor$, so $ze(.4)\le q'\le e(.48)$. We show that $V'_s=V'_{i,s}$ satisfies both incompatible centralizer bounds in [obstruction](../31_screen/1_obstruction.md#31_screen/1_obstruction::lem::obstruction).

Take $1\ne y\in V'_{q'}$ and put $C=C_{L_i}(y)\cap V'_{q'}$. Lift $y$ to $x\in Y^\circ_{q'}$. Lift each member of $C$ in the same domain. Adjoin inverse lifts, $1$ and $Y_N$ to the latter lifts to obtain $A=A^{-1}\subseteq Y^\circ_{q'}$. The kernel letters are killed by $\Theta_i$, so $\Theta_i(A)=C$.

Here $x$ is high by [detect](#33_coordinates/1_coordinate::lem::detect). For the integer $m_H=O(K)$ in [high](../32_progress/2_high.md#32_progress/2_high::lem::high), every conjugate in $x^{A^{m_H+1}}$ maps to $y$ under $\Theta_i$ and has length at most $(2m_H+3)q'<w/4$. Hence the old labels of these conjugates have log size at most $f/K^8+O(E)$ by [isolate](#33_coordinates/1_coordinate::lem::isolate).

The map $\langle A\rangle\to\langle C\rangle$ takes the soluble radical into the soluble radical since it is onto. Thus [high](../32_progress/2_high.md#32_progress/2_high::lem::high) gives

$$
 h(q_{\langle C\rangle} C)
 \le h(q_{\langle A\rangle} A)
 \le m_H(f/K^8+O(E))+f/K^{20}+O(E)=o(f/K^2).
$$

Also $A\subseteq Y^{L'}$ and each radical fiber has old labels contained in a soluble coset. By [cosets](../30_models/9_cosets.md#30_models/9_cosets::thm::cosets) and [record](../29_support/3_blocks.md#29_support/3_blocks::lem::record),

$$
 h(C)\le h(\alpha_\Gamma A)+O(E)
      \le h(q_{\langle A\rangle} A)+ f/K^{.119}+O(E)
      < f/K^{.116}.
$$

Both bounds are uniform in $y$. All other hypotheses of [obstruction](../31_screen/1_obstruction.md#31_screen/1_obstruction::lem::obstruction) hold by [records](#33_coordinates/1_coordinate::def::records) and [isolate](#33_coordinates/1_coordinate::lem::isolate). This yields the contradiction. $\blacksquare$
