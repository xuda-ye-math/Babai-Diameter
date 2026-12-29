---
namespace: 15_depth/2_detection
imports:
  - 1_projection.md
  - ../14_shifts/1_soluble.md
---

# Detecting a derived quotient by multilinear maps

We descend from one abelian quotient of a derived group to a function of many variables on the original generating set. There is just one scalar multiplier at the top. Invariance in each variable lets every commutator substitution descend to an abelian quotient.

---

<a id="15_depth/2_detection::lem::many_variables"></a>`lem::many_variables` << [15_depth/1_projection::as::target](1_projection.md#15_depth/1_projection::as::target), [15_depth/1_projection::as::variable](1_projection.md#15_depth/1_projection::as::variable)

**Lemma (Invariance in all variables).**
Take the target and the module, action, local images and translates of the single variable assumption. In place of its family $\mathcal L$ and last character bound, take a map $\tau:D^m\to M$, additive in each variable, with $m\ge1$. Suppose each $\pi_Q\tau$ factors through $D_Q^m$. Assume

$$
       0<\max_{\mathbf x\in\mathcal H^m,\ \psi\in\Psi}
                \|\psi(\tau(\mathbf x))\|_{\mathbb T}\le\sigma,
                \qquad \rho\le\sigma\le X^{-30}.
$$

Take $c=E$, or take $c=1$ if the values are already in $EM$. There are integral group ring elements $P_1,\ldots,P_m$ of support length at most $N$ such that

$$
         T(x_1,\ldots,x_m)=c\,\tau(x_1P_1,\ldots,x_m P_m)
$$

takes values in $EM$ and is $F$-invariant in each variable separately. Each $\pi_Q T$ still factors through $D_Q^m$. The same strict lower and weak upper bounds for the maximum hold for $T$, with $c\sigma$ replacing $\sigma$.

**Proof.**

1. **Applying the individual projections.**
   Process the variables one at a time. In the current map fix all the other variables to arbitrary members of $\mathcal H$, obtaining a family of additive maps in the selected variable. Their projected maps factor through $D_Q$. Apply [one_variable](1_projection.md#15_depth/1_projection::lem::one_variable) to this family and precompose that variable by the resulting operator. Both the positive lower bound and the upper bound $\sigma$ persist for the new map on $\mathcal H^m$. The operators on $D$ induce operators on each $D_Q$ by equivariance.

2. **Preserving previous invariance.**
   Changing the selected input from $x$ to $xg$ now changes the output by an element of $U$. This holds for the other inputs in $\mathcal H$, hence for all inputs by additivity since $\mathcal H$ generates $D$. Indeed the translates generate and the generated subgroups stabilize by $\lceil2X\rceil$ steps because $\log |D|\le X$. Thus later changes in other variables preserve the assertion for every processed variable.

3. **Removing the errors.**
   Finally multiply by $c$. In the case $c=E$ this kills the errors by $EU=0$ in [target_kernel](1_projection.md#15_depth/1_projection::lem::target_kernel). In the other case the errors belong to $EM\cap U=0$ by the same lemma. Since $\log E\le CW/\eta=o(K)$, one has $E\sigma<1/2$. Thus at least one tested character value remains nonzero after multiplication, with all values bounded in distance by $c\sigma$. $\blacksquare$

---

<a id="15_depth/2_detection::def::primary_part"></a>`def::primary_part`

**Definition (Cyclic primary part).**
For an element $x$ of a finite group and a prime $p$, write $x_p$ for the component of $x$ in the Sylow $p$-subgroup of $\langle x\rangle$ in its direct product decomposition. Thus $x_p$ is a power of $x$ and maps to the corresponding part under any homomorphism.

---

<a id="15_depth/2_detection::lem::prime_tree"></a>`lem::prime_tree` << [def::primary_part](#15_depth/2_detection::def::primary_part)

**Lemma (Trees of elements of prime power order).**
In a soluble transitive permutation group $P$ of degree $r$, put $p$-elements at the leaves of a complete binary tree of depth $j$. At each internal vertex conjugate each child value arbitrarily in $P$, take the commutator, then take its cyclic $p$-part. If the root is nonidentity then $j\log p\le C_1\log r$ for an absolute constant $C_1$.

**Proof.**
Use the maximal chain of partitions in [orbit_exponent](../14_shifts/1_soluble.md#14_shifts/1_soluble::lem::orbit_exponent). Write $r_i$ for the number of children of a parent at stage $i$ and $D_i$ for the corresponding primitive group. In each $D_i$ choose a normal series with elementary abelian factors, by repeatedly taking a minimal normal subgroup in the residual soluble quotient. Transport it to every parent. All choices of transport differ by a parent stabilizer, so the series is well defined there.

The successive action kernels of $P$ have sections in the products of these copies of $D_i$. Intersect each section with the products of corresponding terms of the series and pull back. The resulting series is normal in $P$ since conjugation permutes parents by the transport just described. The number of layers of characteristic $p$ is at most

$$
        \sum_i v_p(|D_i|)\le C_1\log r/\log p
$$

by [primitive_order](../14_shifts/1_soluble.md#14_shifts/1_soluble::lem::primitive_order) and $\prod_i r_i=r$. At any height all values are $p$-elements. They pass through a layer of different characteristic automatically. One further height passes through any abelian layer by normality, with the resulting $p$-parts still in the next subgroup. This proves the bound. $\blacksquare$

---

<a id="15_depth/2_detection::lem::detect_quotient"></a>`lem::detect_quotient` << [def::primary_part](#15_depth/2_detection::def::primary_part)

**Lemma (A short representative in a supported derived quotient).**
Let $X$ tend to infinity and put $K=\log X$, $W>0$, $R=e^W$, $\log K=o(W)$ and $W=o(K)$. Let $F=\langle S\rangle$ be a finite soluble permutation group with $1\in S=S^{-1}$ and $\log|F|\le X$, acting faithfully on a union of at most $X^6$ orbits of size at most $R$.

The orbits have a probability $\nu$. Use $F_Q$ for the action image on $Q$, with the same notation for subgroups. For a fixed $0<\eta\le1$, suppose for each $O$ that $F\to F_O\times F_Q$ is onto except for $Q$ of mass at most $\eta/8$.

Write $F_i=F^{(i)}$. Let $C_1$ be the absolute constant of [prime_tree](#15_depth/2_detection::lem::prime_tree), and take an integer $j<\operatorname{dl}F$ with $j^2\log 2>C_1 W$. Suppose $L_0\triangleleft F$ with $F_{j+1}\le L_0\le F_j$ satisfies

$$
         x\in F_j\setminus L_0,\quad |x|_S\le X^{245}
         \quad\Longrightarrow\quad
         \nu\{Q:x_Q\notin (L_0)_Q\}\ge\eta .
$$

Then every element of $F_j/L_0$ has a representative of $S$ length at most $X^{240}$.

**Proof.**

1. **Local groups and seed sets.**
   By [orbit_exponent](../14_shifts/1_soluble.md#14_shifts/1_soluble::lem::orbit_exponent) one has $\operatorname{dl}F\le CW$ and $\exp F_Q\le R^C$ with an absolute $C$, since $F$ embeds in the product of its orbit images. Increase $C$ to ensure $\log |F_Q|\le R\log R\le R^C$. Set

   $$
     D_i=F_i/F_{i+1},\qquad D_{i,Q}=(F_i)_Q/(F_{i+1})_Q,
     \qquad M=F_j/L_0,\qquad M_Q=(F_j)_Q/(L_0)_Q.
   $$

   The right action on the $D_i$ sends $x$ to $a^{-1}xa$ under $a\in F$, hence is conjugation by $a^{-1}$ in the convention $x^a=axa^{-1}$. Each $D_i\to D_{i,Q}$ is equivariant. The exponent and order assumptions of [variable](1_projection.md#15_depth/1_projection::as::variable) hold by passage to sections, and joint surjectivity passes to the local action images.

   For $q\le R$ prime set $a_q=\lfloor\log R/\log q\rfloor$. Take $N=\lfloor X^{80}\rfloor$ and form sets in the actual group by

   $$
    \begin{aligned}
      Z_0&=S\cup\{s^{q^{a_q}}:s\in S,\ q\le R\text{ prime}\},\\
      Z_i^*&=\{a^{-1}xa:x\in Z_i,\ |a|_S\le N\},\\
      Z_{i+1}&=\{[x,y]:x,y\in Z_i^*\}.
    \end{aligned}
   $$

   Each $Z_i^*$ generates $F_i$. Indeed $Z_0$ generates $F$, and if $Z_i^*$ generates $F_i$, the normal closure of $Z_{i+1}$ in $F$ equals $F_{i+1}$. Length $N$ suffices for the conjugating elements by the successive doubling argument, since $N>\log_2 |F|$.

   If the length bound for $Z_i^*$ is $l_i$, we may use $l_0=R+2N$ and $l_{i+1}=4l_i+2N$. Thus all these lengths are at most $X^{81}$ for $i\le j$.

   Denote the respective images of $Z_i,Z_i^*$ on $D_i$ by $\mathcal X_i,\mathcal H_i$. For the target $M$ take $\mathcal B$ to be the image of $Z_j^*$. It generates $M$. A signed sum of length $\le X^{160}$ from it lifts to an element of $F_j$ of length at most $X^{241}$, so the hypothesis on $L_0$ gives [target](1_projection.md#15_depth/1_projection::as::target). Use the resulting $\Psi,U,E,\rho$.

2. **Replacing one variable by a commutator.**
   If $\Psi$ has only the trivial character, each element of $M$ is a signed sum from $\mathcal B$ of length at most $X^{85}$ by [target_kernel](1_projection.md#15_depth/1_projection::lem::target_kernel). This gives a representative of length at most $X^{166}$, which suffices. Suppose instead a nontrivial character occurs in $\Psi$. Then the natural quotient $\tau_j:D_j\to M$ satisfies the hypothesis of [many_variables](#15_depth/2_detection::lem::many_variables) with one variable and $\sigma=\rho$, because $\mathcal B$ generates $M$. Apply it with $c=E$ to obtain $T_j$.

   Descend from $i=j$ to $i=0$. At stage $i$ we have

   $$
          T_i:D_i^{m_i}\to EM,\qquad m_i=2^{j-i},
   $$

   additive and $F$-invariant in each slot, factoring locally through $D_{i,Q}^{m_i}$ upon projection to $M_Q$. Its maximum tested distance on $\mathcal H_i^{m_i}$ is positive and at most $E\rho\le X^{-30}$. For $i>0$, substitute into each slot the operation

   $$
                 (x,y)\mapsto [x,y]F_{i+1},\qquad x,y\in F_{i-1}.
   $$

   This defines a map $\tau_{i-1}$ on $D_{i-1}^{2m_i}$, additive in each variable. Indeed invariance means $T_i$ factors in that slot through $F_i/[F_i,F]$. Modulo $[F_i,F]$ the group $F_i$ is central, so the commutator of two members of $F_{i-1}$ is multiplicative in each argument and unchanged by multiplying either argument by a member of $F_i$.

   The same reasoning is valid after projection to $M_Q$. The induced map on $D_{i,Q}^{m_i}$ is separately invariant under $F_Q$, since the input maps and $F\to F_Q$ are surjective. Thus $\pi_Q\tau_{i-1}$ factors through the required local variables. On $\mathcal H_{i-1}^{2m_i}$ the commutators range independently through $\mathcal X_i$. Invariance gives exactly the same set of outputs on $\mathcal X_i^{m_i}$ as on $\mathcal H_i^{m_i}$. Hence the positive maximum and the bound $E\rho$ persist. Apply [many_variables](#15_depth/2_detection::lem::many_variables) with $\sigma=E\rho$ and $c=1$ to obtain $T_{i-1}$. This completes the descent.

3. **A large prime in a character value.**
   Compose $T_0$ with the quotient maps from $F$ and a character $\psi\in\Psi$ giving a nonzero value on the tested inputs. This gives $\beta:F^{2^j}\to\mathbb T$ a homomorphism in each slot. On inputs from $Z_0$ all distances to zero are bounded by $E\rho<1/R$. By generation there is a tuple from $S$ with value $v\ne0$.

   For every prime $q$, the $q$-part of any element order in $F$ is at most $R$, since each cycle has length at most $R$ on every orbit and the action is faithful. This also holds for the order of $v$, a homomorphic image with the other inputs fixed.

   If all its prime divisors were at most $2^j$, keep one of them, say $p$. Assign a distinct slot to each other prime divisor $q$. There are enough slots since there are at most $2^j$ such primes. Replace each assigned input by its $q^{a_q}$th power. The resulting tuple belongs to $Z_0^{2^j}$. Its value is $v$ multiplied by the product of these powers, so has nontrivial $p$-power order at most $R$. Its distance to zero is at least $1/R$, a contradiction.

   Thus some prime $p>2^j$ divides the order of $v$. Replacing each original input by its cyclic $p$-part preserves the nonzero $p$-component of $v$, since the map in each variable is a homomorphism.

4. **Recovering a tree in the group.**
   Suppose $T_i$ on inputs represented by $p$-elements of $F_i$ has character value with nonzero $p$-component. If $i<j$, expand the integral operators used to form $T_i$ from $\tau_i$. By additivity in each variable, the value is an integer combination of values of $T_{i+1}$ whose inputs are represented by commutators of pairs of conjugates of these elements. At least one summand still has a nonzero $p$-component after applying the character. Taking the cyclic $p$-part of each such commutator preserves this property.

   Starting at $i=0$ gives $j$ successive heights and a single nonidentity $p$-element of $F_j$ at the root. Choose an orbit on which this element acts nontrivially. Restriction to the orbit respects commutators, conjugations and cyclic primary parts. By [prime_tree](#15_depth/2_detection::lem::prime_tree) we obtain $j\log p\le C_1 W$, contradicting $j\log p>j^2\log 2$. $\blacksquare$
