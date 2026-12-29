---
namespace: 25_comparison/8_tower
imports:
  - 1_weight.md
  - 2_windows.md
  - 3_records.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
---

# A displacement on successive quotients

A restriction may introduce new short elements of the soluble radical. We absorb them in the kernel before comparing volumes. The resulting displacement must give short representatives and increase by at most a constant factor when the kernel grows.

---

<a id="25_comparison/8_tower::def::quotient"></a>`def::quotient` << [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Averaged squares).**
Let $(U,\zeta)$ be the parent representation and vector defining $\ell_P$. There is a second unitary representation $L$ with a unit vector $\xi$ such that

$$
   \langle L_a\xi,L_b\xi\rangle
           =\exp(-\ell_P(a^{-1}b)^2/X^{32})\qquad(a,b\in P).
$$

Indeed $\ell_P(a^{-1}b)=\|U_a\zeta-U_b\zeta\|$. After factoring out a positive constant the kernel is the exponential of $2\langle U_a\zeta,U_b\zeta\rangle/X^{32}$ on the real representation. Each term of the exponential series is positive semidefinite by tensor powers. Its Gram space on the finite set $P$ carries the left translation action, with $\xi$ the vector indexed by $1$.

For $N\le P$ and either pair $(T,z)$ put

$$
 A_N(T,z)=
 \left(\mathbb E_{a\in N}(T_a z)(T_a z)^*\right)^{1/2},
 \qquad w_N=A_N(U,\zeta)\oplus X^4 A_N(L,\xi).
$$

In each summand take the space of matrices commuting with $T(N)$ with the unnormalized Hilbert–Schmidt norm. The square root belongs to it by change of variable in $N$ and uniqueness of positive square roots. The normalizer of $N$ acts by conjugation and $N$ acts trivially. Write $d_N(g)$ for the displacement at $w_N$, also viewed on the quotient by $N$, and $B_N(s)$ for its balls in the current quotient.

---

<a id="25_comparison/8_tower::lem::comparison"></a>`lem::comparison` << [def::quotient](#25_comparison/8_tower::def::quotient), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal)

**Lemma (Changing the kernel).**
Let $N\le M\le P$ and let $g$ normalize both. Then

1. $d_1(g)\le2\ell_P(g)$ and $d_M(g)\le\sqrt2\,d_N(g)$.
2. If $d_N(g)\le X^2$, then $gN$ meets $V_{X^{18}}$.
3. For $y\in C_P(N)$ one has $\ell_P(gyg^{-1})\le\ell_P(y)+2d_N(g)$.

**Proof.**

1. **Square roots.** For rectangular matrices $B,C$ of the same size,

   $$
       \big\|(BB^*)^{1/2}-(CC^*)^{1/2}\big\|_2\le\sqrt2\|B-C\|_2.
   $$

   For self-adjoint matrices, taking the absolute value contracts this distance. In a pair of eigenbases this follows termwise from $\big||s|-|t|\big|\le|s-t|$, with weights given by squares of overlaps. Apply this to the self-adjoint matrices with off-diagonal blocks $B,B^*$ and $C,C^*$ and zero diagonal blocks, then keep just the first diagonal block of their absolute values. For $N=1$ take columns $z,T_gz$ and use $\|L_g\xi-\xi\|\le\sqrt2 X^{-16}\ell_P(g)$. The squared bound is $(2+4X^{-24})\ell_P(g)^2$.

   For the inclusion put $A=A_N(T,z)$ and form the block rows

   $$
      B=|M|^{-1/2}(T_b A)_{b\in M},\qquad
      C=|M|^{-1/2}(T_b T_g A T_g^*)_{b\in M}.
   $$

   Then $BB^*=A_M(T,z)^2$ by $MN=M$, and $CC^*=T_gBB^*T_g^*$ since $g$ normalizes $M$. Also $\|B-C\|_2=\|A-T_gAT_g^*\|_2$. Combine the two summands.

2. **Short lift.** Put $A=A_N(L,\xi)$ and $A'=L_g A L_g^*$. These matrices have Hilbert–Schmidt norm one and $\|A-A'\|_2\le X^{-2}$. Thus $\operatorname{tr}(AA')\ge1-X^{-4}/2$. Since $AA'$ has rank at most $|N|$,

   $$
    \tfrac14\le |N|\|AA'\|_2^2
     =|N|\operatorname{tr}(A^2(A')^2)
     =|N|\mathbb E_{a,b\in N}
            \exp(-2\ell_P(a^{-1}gb)^2/X^{32}).
   $$

   If the coset missed $V_{X^{18}}$ the right side would be at most $\exp(X-2X^4)$.

3. **Conjugation.** Put $A=A_N(U,\zeta)$. For $y\in C_P(N)$,

   $$
      \|(U_y-I)A\|_2^2=\mathbb E_{b\in N}\|(U_y-I)U_b\zeta\|^2=\ell_P(y)^2.
   $$

   Apply this to $gyg^{-1}$ too. Replacing $U_g^*AU_g$ by $A$ after conjugation costs at most $2d_N(g)$. $\blacksquare$

---

<a id="25_comparison/8_tower::def::position"></a>`def::position` << [def::quotient](#25_comparison/8_tower::def::quotient), [25_comparison/1_weight::as::extremal](1_weight.md#25_comparison/1_weight::as::extremal), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action)

**Definition (Position and standard generating set).**
In the range $\log n>20a$ let $\Gamma\le P$ have a soluble normal subgroup $A$ generated in $V_{X^{25}}$. Suppose $\Gamma=\langle Y_0\rangle A$ for some $Y_0\subseteq V_{X^{21}}\cap\Gamma$. Form

$$
   J_0=\operatorname{Rad}\Gamma\cap V_{X^{22}},\qquad
   N=\langle A,J_0^\Gamma\rangle,\qquad
   \pi:\Gamma\longrightarrow\Gamma/N .
$$

Here $J_0^\Gamma$ is the union of conjugates. The pair $(\Gamma,N)$ stays fixed when only the radius changes. With $Y_N$ the symmetric generating set of $N$ constructed below, containing $1$, write

$$
 B_N(r)=\{\pi(g):g\in\Gamma,\ d_N(g)\le r\},\qquad
 Y(r)=\mathcal Y_N(B_N(r)).
$$

For any symmetric $C\subseteq B_N(X^2)$ containing $1$, $\mathcal Y_N(C)$ consists of one representative in $\Gamma\cap V_{X^{18}}$ for each point of $C$, the inverses of the representatives, and $Y_N$. Take $1$ for the identity and use the same representatives on nested sets. The initial position is $\Gamma=P$, $A=N=1$, $Y_0=S$. Representatives exist by part 2 of [comparison](#25_comparison/8_tower::lem::comparison).

---

<a id="25_comparison/8_tower::lem::representatives"></a>`lem::representatives` << [def::position](#25_comparison/8_tower::def::position), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action)

**Lemma (Representatives at a restriction).**

1. The new kernel is normal and soluble with generators $Y_N\subseteq V_{X^{25}}$. The map $\Gamma/N\to q_\Gamma\Gamma$ is injective on $B_N(X^2)$. We have

   $$
       \pi Y(r)=B_N(r),\qquad |q_\Gamma Y(r)|=|B_N(r)|
                          \qquad(1\le r\le X^2).
   $$

   The table $Y(r)$ generates $\Gamma$ whenever its quotient image generates. At the initial position $Y(2)$ contains $S$.
2. Suppose $Y_N\subseteq Z'=Z'^{-1}\subseteq Y(r)^c$, $1\le c\le X$, and put $H=\langle Z'\rangle$. Using $A'=N$ gives a new position $(H,N_H)$. For $2cr\le r_H\le X^2$ the table $Y_H(r_H)$ generates $H$ and

   $$
                      \alpha_H Z'\subseteq\alpha_H Y_H(r_H).
   $$

**Proof.**

1. **Generation and uniqueness.** Both $A$ and $J_0$ lie in the radical. In $\Gamma/A$ take conjugates of $J_0$ by words of length at most $\lceil2X\rceil$ in the images of $Y_0$ and their inverses, using [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation). Lift those words literally and include generators of $A$. The added elements have displacement at most $X^{22}+2\lceil2X\rceil X^{21}<X^{25}$. Symmetrize and add $1$ to obtain $Y_N$. Two representatives with the same radical image have left difference in $J_0$, so represent the same coset. This proves injectivity and both equalities. Including $Y_N$ proves generation. Use $d_1(g)\le2\ell_P(g)$ at the start.
2. **Covering the old labels.** Since $N\le H$, we can erase kernel letters in a chosen expression for each $z\in Z'$. The remaining words are in $H$, have displacement at most $cX^{18}\le X^{19}$ and generate $H$ modulo $N$. They supply $Y'_0$ for the new position. For $z\in Z'$ we have $d_N(z)\le cr$, so $d_{N_H}(z)\le\sqrt2 cr$ by [comparison](#25_comparison/8_tower::lem::comparison). The new ball contains the images of all generators even before any volume estimate. Since $N_H\le\operatorname{Rad}H$, the old generators and their new representatives have the same $\alpha_H$ labels. $\blacksquare$

---

<a id="25_comparison/8_tower::lem::volume"></a>`lem::volume` << [def::position](#25_comparison/8_tower::def::position), [25_comparison/2_windows::def::action](2_windows.md#25_comparison/2_windows::def::action), [25_comparison/3_records::def::cost](3_records.md#25_comparison/3_records::def::cost)

**Lemma (Counting an enlarged ball).**
Suppose $1\le r\le r'\le X^2$ and $Y=Y(r)$ generates $\Gamma$. For $1\le m\le r'/r$,

$$
   (\alpha_\Gamma Y)^m\subseteq\alpha_\Gamma Y(r'),\qquad
   h(B_N(r'))\le h(\alpha_\Gamma Y(r'))+O(E).
$$

**Proof.**
Products project into the larger ball by subadditivity, and $\alpha_\Gamma$ factors through $\pi$. The larger ball generates in the quotient, hence $Y(r')$ generates by [representatives](#25_comparison/8_tower::lem::representatives). Its radical image has exactly the size of the ball. Apply [fibers](3_records.md#25_comparison/3_records::cor::fibers) with the enlarged generating set itself. $\blacksquare$
