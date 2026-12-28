---
namespace: 30_models/5_normal
imports:
  - 4_parallel.md
  - ../1_foundations/1_notation.md
  - ../6_diameter/1_record.md
  - ../6_diameter/2_socle.md
  - ../7_local/2_trace.md
  - ../8_soluble/4_visible.md
  - ../17_extraction/1_commuting.md
  - ../25_comparison/9_classes.md
  - ../29_support/2_models.md
---

# Short elements of normal subgroups

For a distribution of conjugators we shall need intersections with centralizers that work uniformly in the target. We first study subgroups meeting relatively few cosets on a short ball.

---

<a id="30_models/5_normal::def::local"></a>`def::local` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [6_diameter/2_socle::as::range](../6_diameter/2_socle.md#6_diameter/2_socle::as::range)

**Definition (Local hypotheses for conjugation).**
Let $D_0$ be a group of log order at most $X$ with symmetric generating set $\mathcal S$ containing $1$. Put $K=\log X$, $e(c)=\lceil\exp K^c\rceil$, $\mathcal V_s=\mathcal S^{\lfloor s\rfloor}$, $h(A)=\log|A|$, $F=h(\mathcal S)$ and $k_0=\log F$. Assume $K^{.524}/3\le k_0=o(K)$.

With $C_{\rm soc}$ as in [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small), assume a local unitary model on $\mathcal V_{X^{20C_{\rm soc}+10^{11}}}$ with fixed trace gap $0<\gamma<1$, operator distance from identity at least $10^{-5}$ at nonidentity elements, error at most $X^{-10^{11}}$ and dimension $d$ satisfying

$$
                 \log(2+d/F)\le K^{.506}.
$$

For each fixed $m$ suppose that for sufficiently large $X$,

$$
     [D_0:H]\le m,\qquad 1\ne x\in\mathcal V_{X^2}
             \quad\Longrightarrow\quad C_{D_0}(\langle x^H\rangle)=1 .
$$

Here $x^s=sxs^{-1}$ and $H$ need not contain $x$. Define

$$
 \ell=\lceil10^6\gamma^{-2}(1+K)\rceil,\qquad
 b(H,r)=\log |\{xH:x\in\mathcal V_r\}|.
$$

In particular $\ell\le K^2$ for sufficiently large $K$. We use an interval $[l,M]$ and a bound $\epsilon$ in the range

$$
 K^{20}\le l,\qquad l e(.355)\le M\le e(.40),\qquad
                  0\le\epsilon\le F\exp(-K^{.37}).
$$

Write $\mu(l,M,\epsilon)$ for the maximum number of subgroups $P_i\triangleleft H$ commuting elementwise across indices, each containing a nonidentity element of $\mathcal V_l$, for some $H$ satisfying $b(H,M)\le\epsilon$. We take distinct subgroups. We will see that repetitions are impossible even if allowed.

---

<a id="30_models/5_normal::lem::intersect"></a>`lem::intersect` << [def::local](#30_models/5_normal::def::local)

**Lemma (Keeping short elements through intersections).**
For $1\ne x\in\mathcal V_{X^2}$ and $b(J,K^3)\le F/(2\ell)$,

$$
                     h(x^{J\cap\mathcal V_{2K^3}})\ge F/(2\ell).
$$

If also $P\triangleleft H$, $1\ne x\in P\cap\mathcal V_a$ with $K^{10}\le a\le X^{1/2}$, and

$$
             b(H,K^3)+2\sum_i b(H_i,K^3+a)\le F/(2\ell),
$$

then $h(P\cap\bigcap_i H_i\cap\mathcal V_{3a})\ge F/(2\ell)$.

**Proof.**
By [tests](../29_support/2_models.md#29_support/2_models::lem::tests) with the full group there are at most $\ell$ members of $x^{\mathcal S^\ell}$ detecting every nonidentity element of $\mathcal V_2$ by noncommutation. The images of these tests under conjugation by a letter determine the letter by taking left differences. Each image belongs to $x^{\mathcal V_{K^3}}$, so this orbit has log size at least $F/\ell$. Use representatives inside $\mathcal V_{K^3}$ for the left cosets of $J$ it meets. Every point of the ball is a representative times a point of $J\cap\mathcal V_{2K^3}$, proving the first bound.

For the second take $J=H\cap\bigcap_i(H_i\cap H_i^{x^{-1}})$. The log coset counts add as upper bounds under intersection, and $b(H_i^s,r)\le b(H_i,r+|s|_{\mathcal S})$ by using the cosets of $g s$ for $g\in\mathcal V_r$. Now $[g,x]=x^g x^{-1}$ for $g\in J\cap\mathcal V_{2K^3}$ belongs to every required subgroup and has length at most $4K^3+2a\le3a$. $\blacksquare$

---

<a id="30_models/5_normal::lem::triangular"></a>`lem::triangular` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Lemma (Tests from a commutator tree).**
In a group $J_0$ take a binary tree whose leaves $u$ belong to specified abelian normal subgroups $A_u$ of $J_0$ and whose internal values are the commutators of their two children. Subgroups may repeat. If the root is nonidentity and the tree has height $d_1$ and $m_1$ leaves, there are $m_1-1$ pairs $(w_i,u_i)$ with $u_i$ leaves and

$$
                 [w_i,u_i]\ne1,\qquad w_i\in A_{u_j}\quad(j<i).
$$

All lengths in any ambient word metric are at most $10\cdot8^{d_1}$ times the maximum leaf length.

**Proof.**
A subtree value belongs to every specified subgroup below it, by normality. Thus for two child values $u,v$, their commutator belongs to the subgroups on both sides and commutes with $u,v$. If $w$ is in some abelian normal subgroup and $[w,[u,v]]\ne1$, then at least one of $[[w,u],v]$ and $[[w,v],u]$ is nonidentity.

Indeed, on that abelian normal subgroup let $U,V$ act by conjugation by $u,v$. Triviality of both would give $(I-V)(I-U)w=(I-U)(I-V)w=0$, whence $UVw=VUw$. As $[u,v]$ commutes with $vu$, the relation $uv=[u,v]vu$ would imply that $[u,v]$ fixes $w$.

Given such a $w$ and any subtree of value $t$ with $[w,t]\ne1$, we produce a pair for every leaf in it. All the first entries remain in every abelian normal subgroup containing $w$. For a leaf pair it directly with $w$. Otherwise order the children so that $[[w,u],v]\ne1$. Use $w$ recursively on the first child and $[w,u]$ on the second child. The second input already belongs to all the subgroups of the first child. This gives the asserted membership for earlier leaves.

For the full tree with more than one leaf, first obtain all but one of the pairs in the left subtree by induction. Then run the preceding procedure on the right subtree starting with the left value. A single leaf needs no pairs. Every subtree value has length at most $4^{d_1}$ times the maximum leaf length. Each recursive step in forming a first entry at most doubles its length and adds twice that bound, for at most $d_1$ steps. $\blacksquare$

---

<a id="30_models/5_normal::lem::abelian"></a>`lem::abelian` << [def::local](#30_models/5_normal::def::local)

**Lemma (Abelian normal subgroups).**
Suppose $K^{10}\le a\le X^{1/4}$, $b(H,K^8a)\le F\exp(-100(\log K)^2)$ and $A\triangleleft H$ is abelian. Then $A\cap\mathcal V_{10a}=\{1\}$.

**Proof.**
Assume a nonidentity element in that intersection and set

$$
 d_1=\lceil\log_2(2\ell+2)\rceil,\qquad
 m_i=(10\ell)^{d_1-i+2}\quad(0\le i\le d_1).
$$

At level $i$ we construct a full commutator tree of height $i$ with fixed labels $p\in\mathcal V_{i\ell}$ on its leaves. For every intersection $J'$ of at most $m_i$ groups $H^s$ with $|s|_{\mathcal S}\le K^4-i\ell$, it will be possible to choose leaf values with nonidentity root and each leaf of label $p$ in

$$
            A^p\cap J'\cap\bigcap_{\text{all labels }q}H^q
                         \cap\mathcal V_{30a+2i\ell}.
$$

For $i=0$ take label $1$ and use [intersect](#30_models/5_normal::lem::intersect) at length $10a$. Indeed $K^3+10a+K^4\le K^8a$ and $(1+2m_0)\exp(-100(\log K)^2)<1/(2\ell)$ since $\ell\le K^2$.

Given the level $i<d_1$ tree, let $U(J_1)$ be the set of its possible root values under an extra intersection $J_1$, initially unrestricted. Add a batch of at most $2m_{i+1}$ permissible level $i$ constraints whenever doing so strictly increases the centralizer of $U(J_1)$ on $\mathcal V_{X^3}$. This happens fewer than $\ell$ times by [tests](../29_support/2_models.md#29_support/2_models::lem::tests), reading the nested sets in reverse. All values and conjugates needed here have length at most $4^{d_1}(30a+2d_1\ell)+2\ell<X^2$. There is room for another batch since $2(\ell+1)m_{i+1}<m_i$.

At termination choose $1\ne u\in U(J_1)$. Choose $s\in\mathcal S^\ell$ with $[u,u^s]\ne1$ by [tests](../29_support/2_models.md#29_support/2_models::lem::tests) and [local](#30_models/5_normal::def::local). For level $i+1$ join the old tree on the left to a copy with labels $s p$ on the right. For any required new $J'$, impose on the left, in addition to $J_1$, the intersection $J'$ and the groups $H^{s p}$ from the right. On the right before conjugation impose in addition to $J_1$ the intersection $(J')^{s^{-1}}$ and the groups $H^{s^{-1}p}$ from the left.

Each batch costs at most $m_{i+1}+2^i\le2m_{i+1}$ constraints within the level $i$ length limit. By the stopping rule some left root $v$ fails to commute with $u^s$. Now $v^{s^{-1}}$ fails to commute with $u$, so some right root $v'$ before conjugation gives $[v,(v')^s]\ne1$ by the same stopping rule. Conjugate the right tree by $s$. The two sets of constraints give the required leaf conditions, proving the induction.

At height $d_1$ use $J_0=\bigcap_q H^q$. The leaf subgroups $A^p\cap J_0$ are abelian and normal there. Apply [triangular](#30_models/5_normal::lem::triangular) to get $2^{d_1}-1>\ell$ strict drops from the successive tests $u_i$, with witnesses $w_i$ centralizing all earlier tests. Their lengths are at most $10\cdot8^{d_1}(30a+2d_1\ell)<X^2$, contradicting [tests](../29_support/2_models.md#29_support/2_models::lem::tests). $\blacksquare$

---

<a id="30_models/5_normal::lem::radical"></a>`lem::radical` << [def::local](#30_models/5_normal::def::local)

**Lemma (Excluding the radical).**
Suppose $b(H,M)\le\epsilon$ in the stated range and put $Y=H\cap\mathcal V_M$, $H_0=\langle Y\rangle$. Then

$$
   \operatorname{Rad}H_0\cap\mathcal V_{20l}
     =\operatorname{Rad}H\cap\mathcal V_{20l}=\{1\}.
$$

**Proof.**
For $2r\le M$, left differences in a common $H$-coset in $\mathcal V_r$ belong to $Y$, so $b(H_0,r)\le b(H,r)$. Also $\operatorname{Rad}H\cap H_0\le\operatorname{Rad}H_0$. If $1\ne x\in\operatorname{Rad}H_0\cap\mathcal V_{20l}$, then

$$
            B=x^{H_0\cap\mathcal V_{2K^3}}\subseteq Y\cap\operatorname{Rad}H_0,
                   \qquad h(B)\ge F/(2\ell)
$$

by [intersect](#30_models/5_normal::lem::intersect). Apply [cover](../17_extraction/1_commuting.md#17_extraction/1_commuting::thm::cover) to $H_0$ with letters $Y$, radical as soluble subgroup and $W=K^{.51}$. The model in [local](#30_models/5_normal::def::local) suffices since $M=X^{o(1)}$. We obtain a normal subgroup $D$ of $H_0$ in the radical of derived length at most $K^{.35}$, and $B$ meets left cosets of $D$ of log count at most

$$
          O_\gamma\big(d e^{-W}(1+W)^2+ e^{3W}(1+W)^3\big)
                         =o(F/\ell)
$$

by the bounds on $d$ and $k_0$. A left difference now gives $1\ne v_0\in D\cap\mathcal V_{50l}$.

Set $a_i=50l K^{16i}$. Up to the derived length of $D$ we have $K^{12}a_i<M$, since $K^{.35}\log K=o(K^{.355})$. Given $1\ne v_i\in D^{(i)}\cap\mathcal V_{a_i}$ take

$$
      Z_i=H\cap\mathcal V_{K^{10}a_i},\qquad J_i=\langle Z_i\rangle\le H_0.
$$

We have $v_i\in J_i$ and $b(J_i,K^8a_i)\le b(H,K^8a_i)$ by taking differences as above. If $v_i$ centralizes all its $J_i$-conjugates, its normal closure there is abelian, contradicting [abelian](#30_models/5_normal::lem::abelian). By [tests](../29_support/2_models.md#29_support/2_models::lem::tests) there is $g\in Z_i^\ell$ with $1\ne v_{i+1}=[v_i,v_i^g]$. This is in $D^{(i+1)}$ by normality in the fixed $H_0$, with length at most $4a_i+4\ell K^{10}a_i\le a_{i+1}$. At the derived length this is impossible. $\blacksquare$

---

<a id="30_models/5_normal::lem::number"></a>`lem::number` << [def::local](#30_models/5_normal::def::local), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates)

**Lemma (A constant bound on commuting normal subgroups).**
Throughout the range of [local](#30_models/5_normal::def::local),

$$
                     1\le\mu(l,M,\epsilon)\ll_\gamma1 .
$$

**Proof.**
Use the full group for the lower bound. By [radical](#30_models/5_normal::lem::radical) no admissible subgroup is abelian, so a commuting family cannot have repetitions. Fix such a family $P_i\triangleleft H$, use $Y,H_0$ from that lemma, and take $1\ne x_i\in P_i\cap\mathcal V_l$. Then $N_i=\langle x_i^{H_0}\rangle\le P_i\cap H_0$ and $\operatorname{Rad}N_i\le\operatorname{Rad}H_0$ since the radical is characteristic in $N_i$. Take a symmetric generating set $Z_i$ for $N_i$ consisting of the identity and the $Y^{\lceil2X\rceil}$-conjugates of $x_i$ and its inverse by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation). Thus

$$
     B_i=x_i^{H_0\cap\mathcal V_{2K^3}}\subseteq Z_i\subseteq\mathcal V_{X^2},
                \qquad h(B_i)\ge F/(2\ell)
$$

by [intersect](#30_models/5_normal::lem::intersect). Differences in $B_i$ have length at most $3l$, hence $B_i$ injects under the radical quotient $q_i$ of $N_i$ by [radical](#30_models/5_normal::lem::radical).

Apply [classes](../25_comparison/9_classes.md#25_comparison/9_classes::lem::classes) in $N_i$ with letters $Z_i$ and $Q_s=X^{C_{\rm soc}}$. The model covers $Z_i^{Q_s^{10}}$ and $d=X^{o(1)}$. Retain one coordinate per maximal large class, $O_\gamma(K)$ in number. Record on $B_i$ the full action on the visible small factors at log cost $O_\gamma(K^3)$ by [visible](../6_diameter/2_socle.md#6_diameter/2_socle::lem::visible), [visible_size](../8_soluble/4_visible.md#8_soluble/4_visible::lem::visible_size) and [Kohl](../references.md#references::ref::Kohl). This uses the operator separation in [local](#30_models/5_normal::def::local) and a model on $Z_i^{Q_s X^{300}}$. At each retained coordinate $j$ record the destination and full isomorphism at log cost $O(K)+h(\chi_j\mathcal A_j)$ as in [records](../6_diameter/2_socle.md#6_diameter/2_socle::lem::records).

If two records agree, the commutator of the left difference with any generator of [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base) has $Z_i$-length at most $4+2Q_s^{1/10}<Q_s^{.21}$. Its socle image misses every retained coordinate, hence all large ones. Now its small support must be visible, so is also empty. The left difference centralizes the socle modulo the radical and thus has trivial $q_i$-image. Consequently

$$
       F/(2\ell)\le h(q_i B_i)\le O_\gamma(K^3)+
                         O_\gamma(K)\max_j h(\chi_j\mathcal A_j),
$$

using zero for an empty maximum. Choose a maximizing $j$ for each $i$. The table $\mathcal A_j$ lies in $N_i\cap\mathcal V_{X^2 Q_s}$, its generated subgroup maps onto the corresponding nonabelian simple factor, and its image has log size $\ge\exp(k_0-o(k_0))$. These tables commute across indices. Apply [parallel](4_parallel.md#30_models/4_parallel::prop::parallel) with $s=X^2Q_s$, using $d\le\exp(k_0+o(k_0))$ and $sX^{10^9}\le X^{20C_{\rm soc}+10^{11}}$. $\blacksquare$
