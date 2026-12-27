---
namespace: 17_shifts/8_tail
imports:
  - 1_soluble.md
  - 7_detection.md
---

# Short representatives for a nilpotent derived subgroup

We first prove a coprime action criterion for a soluble group with many independent pairs of quotient maps. A descending induction through the derived series will supply the support condition in that criterion for every element of a suitable derived subgroup.

---

<a id="17_shifts/8_tail::lem::coprime_support"></a>`lem::coprime_support`

**Lemma (Coprime actions under a support bound).**
Let $G$ be a finite soluble group with a family of quotients $G_Q$ on a finite probability space of indices. Suppose each nonidentity element is nontrivial in the quotients on mass at least $\kappa>0$. For each index $O$ suppose $G\to G_O\times G_Q$ is onto except for $Q$ of mass at most $\epsilon<\kappa$. Then $G$ is nilpotent.

**Proof.**

1. **Centralizing normal subgroups of coprime order.**
   Let $U$ be a Sylow $q$-subgroup and $M$ a normal $p$-subgroup of $G$, where $p\ne q$. We show $[U,M]=1$. Take $M_0=M$ and $M_{i+1}=M_i^p[M_i,M_i]$. This series terminates at one, since every nontrivial finite $p$-group has a quotient of order $p$. If the assertion fails, take the last $i$ with $[U,M_i]\ne1$ and put $V=M_{i+1}$.

   The group $U$ fixes $V$ pointwise. Its action on the elementary abelian group $M_i/V$ must be nontrivial. Otherwise for $y\in U$ and $x\in M_i$ the commutator $[y,x]$ lies in $V$ and $[y^k,x]=[y,x]^k$ for positive integers $k$, by pointwise fixation. Taking $k=|y|$ would give $[y,x]=1$ by coprimality.

   Over $\mathbb F_p$ a projection onto any $U$-invariant subspace can be averaged over $U$, so choose a simple submodule $D\le M_i/V$ with nontrivial action. Choose $y\in U$ and $x\in M_i$ such that $xV\in D$ is moved by $y$. Then $z=[y,x]\ne1$.

   If the natural map $D\to (M_i)_Q/V_Q$ is zero, we have $x_Q\in V_Q$, so $z_Q=1$. At every other index the map is injective by simplicity, and the action of $U$ on $D$ factors through $U_Q$.

   At least one such injection occurs, say at $O$, by support of $z$. For every $Q$ with $G\to G_O\times G_Q$ onto, $U$ surjects onto $U_O\times U_Q$, since Sylow images are Sylow and a Sylow subgroup of a direct product is the product of its two images. A nontrivial action cannot factor through both projections of this product. Thus $z$ has support at most $\epsilon$, a contradiction.

2. **Applying solubility.**
   Write $D_*=\prod_p O_p(G)$, where $O_p(G)$ is the largest normal $p$-subgroup. Distinct factors centralize each other since their commutators lie in the intersection. If $D_*<G$, take a nontrivial elementary abelian minimal normal subgroup $B/D_*$ of $G/D_*$, of characteristic $q$.

   For a Sylow $q$-subgroup $U_0$ of $B$, step 1 gives centralization of $\prod_{p\ne q} O_p(G)$ by $U_0$. This product is a normal Hall $q'$-subgroup of $B$, so $B$ is its direct product with $U_0$.

   Then $U_0$ is characteristic in $B$, hence normal in $G$, although it strictly contains $O_q(G)$. This contradiction gives $G=D_*$ and proves nilpotence. $\blacksquare$

---

<a id="17_shifts/8_tail::thm::short_tail"></a>`thm::short_tail` << [17_shifts/7_detection::def::primary_part](7_detection.md#17_shifts/7_detection::def::primary_part)

**Theorem (Short nilpotent tail).**
Let $X\to\infty$, $K=\log X$, $W'=\log R$, $\log K=o(W')$ and $(W')^2\log(2W')=o(K)$. Let $A=\langle Z\rangle$ be a faithful soluble permutation group on at most $X^5$ points, with $1\in Z=Z^{-1}$ and $\log |A|\le X^5$.

Give the points an invariant probability $\nu$ and a partition into $A$-invariant sets $O$ of size at most $R$. Use $A_O$ for the induced permutation group on $O$, and $\nu$ also for the probability induced on the partition.

Fix $0<\kappa\le1$. Suppose every $1\ne g\in A$ with $|g|_Z\le X^{3000}$ moves points of mass at least $\kappa$. For each $O$, suppose $A\to A_O\times A_Q$ is onto except for $Q$ of total mass at most $\kappa/100$.

Suppose $N\triangleleft A$ has derived length at most an integer $d\ge0$ and contains the cyclic $p$-part of each $z\in Z$ for every prime $p$ outside a finite set $\mathcal Q$. Put

$$
                 J=\max\{d,\lceil\log_2(2+|\mathcal Q|)\rceil\}.
$$

Then $A^{(J)}$ is nilpotent with exponent at most $R^{O_\kappa(1)}$, and every one of its elements has $Z$-length at most $X^{20}$.

**Proof.**

1. **An integer bounding the exponent of each subgroup with short representatives.**
   Refine the partition to actual $A$-orbits, using their point masses. For each refined $O$ the pair assertion holds except possibly over the original exceptional sets for its parent, so the same bound holds. A permutation moving point mass at least $\kappa$ acts nontrivially on orbits of total mass at least $\kappa$.

   Put $A_j=A^{(j)}$ and $s=\operatorname{dl}A$. By [orbit_exponent](1_soluble.md#17_shifts/1_soluble::lem::orbit_exponent), $\log\exp A_O\le C W'$ and $s\le C W'$ for an absolute $C$. The latter follows by embedding $A$ in the product. We may assume $s>J$. Define

   $$
           b_p=\max\{a\ge0:\nu\{O:p^a\mid\exp A_O\}\ge\kappa\},
                 \qquad D=\prod_p p^{b_p}.
   $$

   Then $\log D\le C W'/\kappa$ by summing the mean prime valuations. In particular $D=X^{o(1)}$.

   If every member of a subgroup $H\le A$ has a representative of length at most $X^{3000}$, then $\exp H\mid D$. Indeed, if $x\in H$ has order $p^a>1$, the support bound for $x^{p^{a-1}}$ shows $p^a\mid\exp A_O$ on mass at least $\kappa$. Apply this to each cyclic primary part in $H$.

2. **From a deeper group to a detectable quotient.**
   Set $X_*=X^{10}$ and prove downwards for $s\ge j\ge J$ that all members of $A_j$ have representatives of length at most $(s-j)X_*^{248}$. This is true at $s$. Assume it at $j+1$. Define

   $$
      \mathcal T_j=\{x\in A_j: |x|_Z\le X_*^{245},\ x^D=1\},
       \qquad L=A_{j+1}\langle x^a:x\in\mathcal T_j,\ a\in A\rangle .
   $$

   Then $L$ is normal in $A$ and $L/A_{j+1}$ is abelian of exponent dividing $D$. We may take just the $a$ with $|a|_Z\le l=\lceil2X^5\rceil$, since the generated subgroup doubles at every strict increase and the first equality makes it normal. At most $l$ of the resulting conjugates suffice to generate this quotient by the same order bound. Therefore representatives for $L/A_{j+1}$ have lengths at most

   $$
                           lD(X_*^{245}+2l)\le X_*^{247}.
   $$

   Combining with the induction hypothesis puts every element of $L$ within length $s X_*^{248}< X^{3000}$. Thus $\exp L\mid D$ by step 1.

   If $y\in A_j$ has length at most $X_*^{245}$ and $y_O\in L_O$ outside mass less than $\kappa/4$, then $y^D$ is supported on orbits of total mass less than $\kappa/4$. Its length is at most $DX_*^{245}<X^{3000}$. The support assumption implies $y^D=1$, hence $y\in\mathcal T_j\subset L$.

3. **Recovering all cosets.**
   Apply [detect_quotient](7_detection.md#17_shifts/7_detection::lem::detect_quotient) to $A$ with parameter $X_*$, $W=W'$ and $\eta=\kappa/4$. The scale hypotheses hold since $\log X_*=10K$. The group order and orbit count satisfy the required bounds. Pair exceptions have mass at most $\kappa/100<\eta/8$, and the previous paragraph gives the required support in $A_j/L$. The given normal subgroup $N$ is allowed since $d\le j$ and $|\mathcal Q|\le2^j$.

   We obtain representatives for $A_j/L$ of length at most $X_*^{240}$. Combining all three lengths gives the induction step, since

   $$
             X_*^{240}+X_*^{247}+(s-j-1)X_*^{248}
                              \le(s-j)X_*^{248}.
   $$

   Now every member of $A_J$ has length below $X^{3000}$, so $\exp A_J\mid D$ and every nonidentity member has the required support on orbits. Derived subgroups preserve joint surjectivity on the same pairs. Thus [coprime_support](#17_shifts/8_tail::lem::coprime_support) applied to the images of $A_J$ on the orbits gives nilpotence.

4. **Shortening the representatives.**
   For $j\le s$ each $A_j$ has a generating set of $Z$ length at most $X^7$. To see this, start with $Z$, and at each step take all pairwise commutators of the present generators and conjugate them by words of length at most $l$. Their normal closure is the next derived group, and the chosen length suffices by the doubling argument in step 2. The generator length is thus at most $O(4^s l)<X^7$ since $s=O(W')$ and $W'=o(K)$.

   For $J\le j<s$, choose at most $l$ generators of this kind whose images generate $A_j/A_{j+1}$. Each quotient is abelian of exponent dividing $D$. Successively representing the cosets and passing to the remainder in the next subgroup gives length at most $s l D X^7<X^{20}$ for every element of $A_J$. $\blacksquare$
