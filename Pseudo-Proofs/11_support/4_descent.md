---
namespace: 11_support/4_descent
imports:
  - ../7_local/3_chains.md
  - 2_minimum.md
  - 3_probes.md
---

# From a flag to a drop in order

The two ends of a flag may be fixed by a large subgroup while the middle is almost fixed by short words in a different alphabet. We first turn local vanishing of triple commutators into a group identity. We then count the images of the two subgroups after factoring out a soluble normal subgroup.

---

<a id="11_support/4_descent::lem::triple_chain"></a>`lem::triple_chain` << [11_support/2_minimum::as::window](2_minimum.md#11_support/2_minimum::as::window)

**Lemma (Propagation of triple commutators).**
Assume [window](2_minimum.md#11_support/2_minimum::as::window), $v\ge1$ and $R\ge X^{10}v$. Put

$$
   j_*=\lceil2X\rceil,\qquad
   l=\lceil10^6\gamma^{-2}\log(2d)\rceil,\qquad
   u=100Xv .
$$

Let $\mathcal D\subseteq B_v$ be symmetric and contain $1$, and let $D=\langle\mathcal D\rangle$. Given any $\mathcal F\subseteq B_{(2j_*+2)v}$, define

$$
     E_i=\{gfg^{-1}:g\in\mathcal D^i,\ f\in\mathcal F\},\qquad
     H=\langle gfg^{-1}:g\in D,\ f\in\mathcal F\rangle .
$$

If $[[a,b],c]=1$ for all $a,b,c\in E_l$, then $[H,H]\le Z(H)$. The set $\mathcal F$ need not be contained in $D$.

**Proof.**
The group $D$ normalizes $H$ and its center. The subgroups $\langle E_i\rangle$ increase, and equality of consecutive terms gives invariance under $\mathcal D$ and hence equality with $H$. Each strict increase at least doubles the order. Since $\log|T|\le X$, this proves $H=\langle E_{j_*}\rangle$.

As $l=O_\gamma(K)$, we have $l\le j_*$ for sufficiently large $X$. Thus $E_l\subseteq E_{j_*}\subseteq H\cap B_{(4j_*+2)v}\subseteq H\cap B_u$. In particular the short elements in $H\cap B_u$ generate $H$. We have $R\ge100lu$ for all sufficiently large $X$.

For $C=1$ or $C=Z(H)$ consider the nested sets

$$
      Z_i(C)=\{z\in H\cap B_u:[z,e]\in C
                                        \text{ for every } e\in E_i\}.
$$

For either choice of $C$ some $0\le i<l$ satisfies $Z_i(C)=Z_{i+1}(C)$. Indeed, start with the candidate set $H\cap B_u$, list the tests of $E_0$, and then append the new tests at each level. Strict descent at every transition from $E_i$ to $E_{i+1}$ would give at least $l$ strict drops. For $C=1$ this violates [short_chain](../7_local/3_chains.md#7_local/3_chains::lem::short_chain) with both tests and candidates at radius $u$. For $C=Z(H)$ it violates [central_chain](../7_local/3_chains.md#7_local/3_chains::lem::central_chain). We used $100X^{-1000}\le\gamma$ and the generation property just proved.

Fix one such $i$ for a given $C$. Suppose $z\in Z_l(C)\cap B_{u/2}$. If $z'\in Z_i(C)=Z_{i+1}(C)$ and $g\in\mathcal D$, then $gz'g^{-1}$ belongs to $Z_i(C)$ provided its length is at most $u$. Indeed $g^{-1}E_i g\subseteq E_{i+1}$ by symmetry, and $g$ normalizes $C$.

Starting at $z$, all successive conjugations by up to $j_*$ letters stay in $B_u$ since $u/2+2j_*v\le u$. Hence each such conjugate centralizes $\mathcal F$ modulo $C$. Equivalently, $z$ centralizes $E_{j_*}$ modulo $C$. Since the latter generates $H$, we have $[z,H]\le C$.

For $C=1$ apply this conclusion to $z=[a,b]$ with $a,b\in E_l$. The hypothesis puts $z$ in $Z_l(1)$, and

$$
      |z|_S\le 4(2j_*+2+2l)v<u/2
$$

for sufficiently large $X$. Thus all these commutators belong to $Z(H)$. For $C=Z(H)$ we can now take $z\in\mathcal F\subseteq E_l$, again in $B_{u/2}$. We obtain $[z,H]\le Z(H)$. Every $D$-conjugate of $z$ has the same property, and all these conjugates generate $H$. This proves $[H,H]\le Z(H)$. $\blacksquare$

---

<a id="11_support/4_descent::lem::repair"></a>`lem::repair` << [11_support/3_probes::def::rectangle](3_probes.md#11_support/3_probes::def::rectangle)

**Lemma (Adjusting a matrix on the middle quotient).**
For $W\le U\le V$ and $x\in\mathrm{GL}(V)$ let $e=r_{(W,U)}(x)$ as in [rectangle](3_probes.md#11_support/3_probes::def::rectangle). There is an invertible $x_0$ preserving $W,U$ and acting as the identity on $U/W$ with $\operatorname{rank}(x-x_0)\le3e$.

**Proof.**
Choose a direct sum decomposition adapted to the flag, with blocks $W$, a complement of $W$ in $U$, and a complement of $U$ in $V$. Replace the submatrix in the last two block rows and the first two block columns by the corresponding part of the identity. This changes $x$ by rank $e$. The resulting matrix is block upper triangular with identity middle block, and its rank deficiency is at most $e$.

The nullity of its first diagonal block is at most this deficiency, by restricting to $W$. The codimension of the image of the last diagonal block is also at most this deficiency, by projecting onto $V/U$. A square block of deficiency $a$ becomes invertible after a change of rank $a$, by mapping its kernel isomorphically onto a complement of its image while keeping a complement of the kernel unchanged. Fix both end blocks this way, at a further rank cost at most $2e$. $\blacksquare$

---

<a id="11_support/4_descent::lem::mixed_normal"></a>`lem::mixed_normal` << [11_support/2_minimum::as::window](2_minimum.md#11_support/2_minimum::as::window), [11_support/3_probes::def::rectangle](3_probes.md#11_support/3_probes::def::rectangle)

**Lemma (The normal closure of mixed commutators).**
Under [window](2_minimum.md#11_support/2_minimum::as::window), suppose $v\ge1$, $R\ge vX^{10}$ and

$$
                      p(z)\ge N K^{-1.01}\qquad(1\ne z\in B_{vX^6}).
$$

Let $\mathcal D,\mathcal Y\subseteq B_v$ be symmetric and contain $1$. Suppose a flag $W\le U\le V$ has the following properties for some fixed $C>0$.

- Every $x\in\mathcal D^{\lceil K^2\rceil}$ has a representative $X_x$ with $r_{(W,U)}(X_x)\le CN/K^2$.
- Every $y\in\mathcal Y$ has a representative $Y_y$ fixing $W$ pointwise such that the dual map $\phi\mapsto\phi Y_y$ fixes $U^\circ$ pointwise.

Write $\Gamma=\langle\mathcal D,\mathcal Y\rangle$ and let $H$ be the normal closure in $\Gamma$ of $\{[d_0,y]:d_0\in\mathcal D,\ y\in\mathcal Y\}$. For sufficiently large $X$ we have $[H,H]\le Z(H)$.

**Proof.**
Write $D=\langle\mathcal D\rangle$ and for $j\ge1$ put

$$
 \mathcal F_j=\{[d_0,y]:d_0\in\mathcal D,\ y\in\mathcal Y^j\},
 \qquad
 H_j=\langle gfg^{-1}:g\in D,\ f\in\mathcal F_j\rangle .
$$

The groups $H_j$ are increasing and lie in $H$, since the two alphabets commute in $\Gamma/H$. Each $H_j$ is normalized by $D$. For $y_0\in\mathcal Y$ the identities

$$
 \begin{aligned}
    y_0[d_0,y]y_0^{-1}&=[d_0,y_0]^{-1}[d_0,y_0y],\\
    y_0d_0y_0^{-1}&=[d_0,y_0]^{-1}d_0
 \end{aligned}
$$

show that $y_0\mathcal F_j y_0^{-1}\subseteq H_{j+1}$ and $y_0Dy_0^{-1}\subseteq H_{j+1}D$. The latter subgroup normalizes $H_{j+1}$, so $y_0H_j y_0^{-1}\subseteq H_{j+1}$. Equality of consecutive terms therefore gives normality in $\Gamma$, and then equality with $H$. Since each strict increase at least doubles the order and $j_*-1>X/\log 2$ for large $X$, we have $H_{j_*}=H$, where $j_*=\lceil2X\rceil$.

Take $\mathcal F=\mathcal F_{j_*}$ in [triple_chain](#11_support/4_descent::lem::triple_chain). This is a subset of $B_{(2j_*+2)v}$. With $l=\lceil10^6\gamma^{-2}\log(2d)\rceil$ it suffices to show that every triple commutator $[[a,b],c]$ is trivial when each entry has the form

$$
           g[d_0,y]g^{-1},\qquad
               g\in\mathcal D^l,\quad d_0\in\mathcal D,\quad y\in\mathcal Y^{j_*}.
$$

For each entry choose representatives of $g$ and $d_0$ satisfying the first flag condition. This is possible since $l=O_\gamma(K)\le\lceil K^2\rceil$. Apply [repair](#11_support/4_descent::lem::repair) to each of these two matrices. Each change has rank at most $3CN/K^2$. In particular the change for the entire conjugator $g$ has this bound, independently of its word length. For $y$ multiply representatives of its letters from the second flag condition. The product fixes $W$ pointwise and induces the identity on $V/U$, as $\phi Y_y=\phi$ for each $\phi\in U^\circ$ forces $(Y_y-I)V\subseteq U$ at each letter.

All the adjusted matrices are now block upper triangular for the flag. On the three diagonal blocks, the adjusted $d_0$ acts trivially in the middle and $y$ acts trivially at both ends. Thus their commutator and its conjugate by the adjusted $g$ belong to the subgroup with all three diagonal blocks equal to the identity. The commutator of any two such matrices is supported off the identity only in the top right block, by block multiplication. These last matrices commute with the entire subgroup. The adjusted triple commutator is therefore the identity.

The rank distance between two invertible matrices is unchanged on passing to their inverses, since $A^{-1}-B^{-1}=A^{-1}(B-A)B^{-1}$. For products the rank distance is at most the sum of the individual distances, by telescoping. Each entry has two occurrences of $g$ or its inverse and two of $d_0$ or its inverse. A triple commutator uses ten entries counting inverses and repetitions. The original triple commutator has a representative at rank distance at most $120CN/K^2$ from the identity. Its word length is at most

$$
                     10(2l+2+2j_*)v\le X^6 v .
$$

As $120CN/K^2<NK^{-1.01}$ for sufficiently large $X$, the support hypothesis forces the triple commutator to be trivial in $T$. The propagation lemma now proves the claim. $\blacksquare$

---

<a id="11_support/4_descent::thm::order_drop"></a>`thm::order_drop` << [11_support/2_minimum::as::window](2_minimum.md#11_support/2_minimum::as::window), [11_support/3_probes::def::rectangle](3_probes.md#11_support/3_probes::def::rectangle)

**Theorem (Order drop from a section fixing the ends).**
Assume [window](2_minimum.md#11_support/2_minimum::as::window). Let $v\ge1$, $R\ge vX^{10}$ and $p(z)\ge N(\log X)^{-1.01}$ for every $1\ne z\in B_{vX^6}$. Let $\mathcal D,\mathcal Y\subseteq B_v$ be symmetric sets containing $1$. Suppose $W\le U\le V$ is a flag such that

- for every $x\in\mathcal D^{\lceil(\log X)^2\rceil}$ some representative $X_x$ satisfies $r_{(W,U)}(X_x)\ll N/(\log X)^2$ with uniform implied constant,
- for each $y\in\mathcal Y$ some representative $Y_y$ fixes $W$ pointwise and has $\phi Y_y=\phi$ for every $\phi\in U^\circ$.

Write $D=\langle\mathcal D\rangle$ and $A=\langle\mathcal Y\rangle$. Suppose a subgroup of $A$ maps onto a nonabelian simple group $J$. Then for sufficiently large $X$,

$$
                 |D/\operatorname{Rad}(D)|\le |T|/|J|,
$$

where $\operatorname{Rad}(D)$ is the largest soluble normal subgroup of $D$.

**Proof.**
By [mixed_normal](#11_support/4_descent::lem::mixed_normal), the normal closure $H$ of the mixed commutators in $\Gamma=\langle D,A\rangle$ has central derived subgroup. In particular $H$ is soluble. Write $\overline D,\overline A$ for the images of $D,A$ in $\Gamma/H$. The two images commute elementwise, and $C=\overline D\cap\overline A$ is central in each. Since $D\cap H$ is soluble and normal in $D$,

$$
                     |\overline D|\ge |D/\operatorname{Rad}(D)|.
$$

The map $A\to\overline A/C$ has soluble kernel, an extension of $A\cap H$ by the abelian group $C$. Restrict this map to a subgroup $A_0$ admitting an epimorphism to $J$. The image in $J$ of the restricted kernel is a soluble normal subgroup of $J$, hence trivial. The epimorphism factors through the image of $A_0$ in $\overline A/C$. This proves $|\overline A/C|\ge |J|$. Finally,

$$
           |T|\ge|\Gamma/H|=|\overline D\,\overline A|
                =|\overline D|\,|\overline A/C|
                \ge |D/\operatorname{Rad}(D)|\,|J|.
                 \qquad\blacksquare
$$
