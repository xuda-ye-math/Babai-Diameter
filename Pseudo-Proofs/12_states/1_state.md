---
namespace: 12_states/1_state
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../10_scales/1_parameters.md
  - ../10_scales/2_mother.md
  - ../11_residuals/1_generation.md
  - ../11_residuals/2_quotients.md
---

# The state and the change of quotient

We carry a vector on a coset space. A second vector on the same space, obtained from the original cutoff, recovers short words after changes of quotient.

---

<a id="12_states/1_state::def::state"></a>`def::state` << [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Definition (Iteration data).**
Use an admissible quotient with $U=\langle H\cap B_{2P^5}\rangle$. On the space of real functions on right cosets $Ng$ use the orthogonal action of $Q$ on $\ell^2(N\backslash G;\mathbb R)$ induced by

$$
                 h\cdot(Ng)=Nhg\qquad(h\in H).
$$

This action is well defined since $N\triangleleft H$. Denote its operators by $U_x$ for $x\in Q$. For $N\le N'$ write

$$
 (\mathcal R_{N,N'}w)(N'g)=
   \left(\sum_{Nu\subseteq N'g}|w(Nu)|^2\right)^{1/2},\qquad
 v_N=\mathcal R_{1,N}v_* .
$$

The sum counts distinct cosets. The remaining data of a state are a real vector $p$ on $N\backslash G$, a radius $r>0$ and a table $A=A^{-1}\ni1$ generating $Q$. Put

$$
 \begin{gathered}
 v=p/r,\qquad \ell_w(x)=\|(U_x-I)w\|,\qquad
 D_t=\{x\in Q:\ell_v(x)\le t\},\qquad
 \delta=\|p-v_N\|,\\
 A\subseteq D_1,\qquad b=h(A)\ge\log 2,\qquad f=h(D_1).
 \end{gathered}
$$

The last line includes requirements on the table. The unsubscripted $D=\mathcal P(H)$ is the residual in the original group. The subscripted $D_t$ for real $t$ are balls in the quotient.

---

<a id="12_states/1_state::as::ready"></a>`as::ready` << [def::state](#12_states/1_state::def::state), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Assumption (Permission to query a whole range).**
For a step out of the current state assume

$$
                         r U_*+2\delta\le P^2 .
$$

The definition of the output state will require a separate check of this inequality before the next step.

---

<a id="12_states/1_state::def::slow"></a>`def::slow` << [def::state](#12_states/1_state::def::state), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Definition (Growth test).**
Set $L_g=10^8\log R$. A state has slow growth if

$$
       L_g\log\frac{h(D_t)}{b}<1+\log t
                         \qquad(1\le t\le U_*).
$$

All the logarithms are defined since $h(D_t)\ge b\ge\log 2$. The test includes $t=1$.

---

<a id="12_states/1_state::lem::volume_bounds"></a>`lem::volume_bounds` << [def::slow](#12_states/1_state::def::slow), [def::state](#12_states/1_state::def::state), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Lemma (Volume bounds from slow growth).**
In a state with slow growth we have, for all sufficiently large indices,

$$
 \begin{aligned}
    h(A^R)&\le2b, &
    h(D_t)&\le b\,t^{1/\ell} &&(R\le t\le U_*),\\
    h(D_{R^{1200}})&\le1.001f, &
    h(A^{W^{300}})&\le h(D_{W^{300}})\le(1+1/j)b .
 \end{aligned}
$$

**Proof.**
By subadditivity of displacement<sup>[displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)</sup> and $A\subseteq D_1$,

$$
     h(A^t)\le h(D_t)<b\exp\big((1+\log t)/L_g\big)
                      \qquad(1\le t\le U_*).
$$

The radii $W^{300}$ and $R^{1200}$ are in range by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). For $t\ge R$ the exponent is at most $2\log t/L_g\le(\log t)/\ell$. For $t\le R^{1200}$ it is at most $1201/10^8$, giving the two fixed bounds since $b\le f$. At $W^{300}$ it is at most $301/(10^8j)$ because $\log R\ge j\ell$. Use $e^x\le1+2x$ for $0\le x\le1$. $\blacksquare$

---

<a id="12_states/1_state::lem::representatives"></a>`lem::representatives` << [def::state](#12_states/1_state::def::state), [as::ready](#12_states/1_state::as::ready), [10_scales/2_mother::def::mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother)

**Lemma (Recovery in the correct subgroup).**
For $x\in Q$, if $\ell_p(x)+2\delta\le P^2$ then $|x|\le 2P^5$. In particular this holds throughout $D_{U_*}$ under the stated permission.

**Proof.**
We have $\ell_{v_N}(x)\le P^2$ and $\|v_N\|=\|v_*\|\ge P^3$ by the [mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother) bounds and the sum over fibres. The supports of $v_N$ and $U_xv_N$ must meet. For any lift $h\in H$ of $x$, there are $a,b_1\in B_{P^5}$ with $Nha=Nb_1$. Thus $b_1a^{-1}\in Nh\subseteq H$ is a lift of length at most $2P^5$. For the last assertion use $\ell_p(x)\le r U_*$ and [ready](#12_states/1_state::as::ready). $\blacksquare$

---

<a id="12_states/1_state::def::passage"></a>`def::passage` << [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [11_residuals/1_generation::def::residual](../11_residuals/1_generation.md#11_residuals/1_generation::def::residual)

**Definition (Full inverse images).**
For a subgroup $L\le Q$ put

$$
 H_L=q^{-1}(L),\qquad D_L=\mathcal P(H_L),\qquad
 N_L=C_{H_L}(D_L),\qquad Q_L=H_L/N_L .
$$

We have $D_L\le D$, hence $N\le N_L$, by [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality). Write $\rho_L:L\twoheadrightarrow Q_L$ for the induced map and $q_L:H_L\twoheadrightarrow Q_L$ for the quotient. These data are defined even for $D_L=1$.

---

<a id="12_states/1_state::lem::projection"></a>`lem::projection` << [def::passage](#12_states/1_state::def::passage), [11_residuals/1_generation::def::residual](../11_residuals/1_generation.md#11_residuals/1_generation::def::residual), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient)

**Lemma (The new kernel and short generators).**
For any $L\le Q$ we have

$$
 q(D_L)=\mathcal P(L),\qquad
 \ker\rho_L=C_L(\mathcal P(L))=N_L/N\in\mathcal C .
$$

If $z\in Q$ centralizes $\mathcal P(L)$ then every lift of $z$ in $H$ centralizes $D_L$. If $L$ has generators of original length at most $2P^5$ then

$$
 U_L=\langle H_L\cap B_{2P^5}\rangle,\qquad
 H_L=U_LN=U_LN_L,\qquad D_L=\mathcal P(U_L).
$$

Thus whenever $\rho_L(L)\ne1$ these last data give an admissible quotient.

**Proof.**
The image assertion follows by [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality). Since $D_L\le D$ is perfect, [centralizers](../11_residuals/1_generation.md#11_residuals/1_generation::lem::centralizers) applies to every lift in $H$, including lifts outside $H_L$. On $H_L$ this proves the formula for the kernel. The same lemma for $H_L$ gives $N_L\in\mathcal C$.

The short representatives of the given generators lie in $H_L$ by the full inverse image property. Thus $U_L$ maps onto $L$, giving the asserted products. By [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality), $\mathcal P(U_L)\le D_L$ and it is normalized by $U_L$. It is centralized by $N$, hence normal in $H_L$.

The quotient of $H_L$ by $\mathcal P(U_L)$ is an extension of a quotient of $N\in\mathcal C$ by a quotient of $U_L/\mathcal P(U_L)\in\mathcal C$, using the image of $N$ as normal subgroup. This proves the reverse inclusion. If $D_L=1$ then $N_L=H_L$, so a nontrivial image suffices. $\blacksquare$

---

<a id="12_states/1_state::lem::transfer"></a>`lem::transfer` << [def::state](#12_states/1_state::def::state), [def::passage](#12_states/1_state::def::passage), [11_residuals/2_quotients::def::quotient](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::quotient), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)

**Lemma (Moving the centre and forming the next table).**
Start with a state, take one or more successive full inverse images, and use primes for the final group and kernel. At each passage assume that the subgroup used is generated by elements with representatives of length at most $2P^5$ in the preceding group. Suppose the final quotient $Q'$ is nontrivial. We have

$$
                 H'\le H,\qquad D'\le D,\qquad N\le N'.
$$

Let $w$ be any vector on $N\backslash G$ and $t>0$. Suppose $A'=(A')^{-1}\ni1$ generates $Q'$ and for each $x'\in A'$ some $h\in H'$ mapping to $x'$ satisfies $\ell_w(q(h))\le t$. Then there is a state with

$$
     p'=\mathcal R_{N,N'}(rw),\qquad r'=rt,\qquad
     \delta'\le\delta+r\|w-v\|
$$

and table $A'$. When $w=v$ this costs only the indicated multiplier $t$, even over several passages.

**Proof.**
Apply [projection](#12_states/1_state::lem::projection) successively. Each intermediate residual contains the last residual, which is nontrivial. The kernel inclusions follow at each passage by [passage](#12_states/1_state::def::passage). In particular the quotient data at the end satisfy all the group requirements in [state](#12_states/1_state::def::state).

Each $\mathcal R_{N,N'}$ preserves the norm and contracts distances, by the reverse triangle inequality on each fibre followed by summation of squares. For nested kernels the maps compose by summing the squares over the finer partition first. They intertwine translations by $H'$ because elements of $H'$ normalize both $N$ and $N'$, permuting the fibres with their contents. In particular

$$
 \begin{aligned}
     \|p'-v_{N'}\|&\le\|rw-v_N\|\le r\|w-v\|+\delta,\\
     \|(U_{x'}-I)p'\|&\le r\ell_w(q(h))\le rt
                       \qquad(x'\in A').
 \end{aligned}
$$

As $A'$ generates a nontrivial quotient and contains $1$, it has at least two elements. These are the required state conditions. $\blacksquare$
