---
namespace: 20_rectangles/4_axes
imports:
  - 1_spectral.md
  - 3_potential.md
---

# Permutations observed from a rectangle

Keep the product matrices<sup>[matrix_data](3_potential.md#20_rectangles/3_potential::as::matrix_data)</sup> fixed while restricting rectangles<sup>[rectangle](3_potential.md#20_rectangles/3_potential::def::rectangle)</sup>. A measurement may use an orthogonal decomposition unrelated to the fixed diagonal basis. The input probability of a summand is proportional to its dimension.

---

<a id="20_rectangles/4_axes::def::axis"></a>`def::axis` << [20_rectangles/3_potential::as::matrix_data](3_potential.md#20_rectangles/3_potential::as::matrix_data), [20_rectangles/3_potential::def::rectangle](3_potential.md#20_rectangles/3_potential::def::rectangle)

**Definition (Axis).**
Fix an orthogonal decomposition $\mathbb C^d=\bigoplus_{y\in\Omega}E_y$ into nonzero spaces and put $\nu(y)=\dim E_y/d$. A permutation is allowed if it preserves these weights. An axis on $\mathbf V$ is given by allowed permutations $t_{i,x}$ for $x\in V_i$, with some $t_{i,x}=1$ in each coordinate, generating an abelian group $A_\ell$. Its table and its product are

$$
   S_\ell=\bigcup_i\{t_{i,x}^{-1}t_{i,x'}:x,x'\in V_i\},\qquad
   T_\ell(\mathbf x)=\prod_i t_{i,x_i}.
$$

In particular $A_\ell=\langle S_\ell\rangle$. It is measurable if there are fixed unitaries $D_1,D_2$ and, for each $\mathbf x\in\mathbf V$, a unitary $U_{\mathbf x}$ with

$$
   \|D_1 U(\mathbf x)D_2-U_{\mathbf x}\|\le X^{-50},\qquad
   U_{\mathbf x} E_y=E_{T_\ell(\mathbf x)y}.
$$

The index $\ell$ distinguishes different axes. When conditioning on labels we take $T_\ell=T_\ell(\mathbf X)$ with $\mathbf X$ distributed by the optimal law.

---

<a id="20_rectangles/4_axes::lem::axes_restrict"></a>`lem::axes_restrict` << [def::axis](#20_rectangles/4_axes::def::axis)

**Lemma (Changes of base points and conjugation).**
On any subrectangle $\mathbf V'$ an axis can be restricted by choosing $a_i\in V'_i$ and replacing $t_{i,x}$ by $t_{i,a_i}^{-1}t_{i,x}$ there. Its group decreases by inclusion and its table is independent of the choices. Measurability is preserved under this operation and under simultaneous conjugation of the axis by an allowed permutation.

**Proof.**
Each difference of new entries is the corresponding old difference, and all new entries belong to the old group. By commutativity the product permutation changes by a fixed left factor. Every allowed permutation is realized by a unitary permuting the summands since matched dimensions agree. For a left factor multiply $D_1$ and all $U_{\mathbf x}$ on the left by such a unitary. For conjugation multiply $D_1$ on the left and $D_2$ on the right by mutually inverse such unitaries and conjugate every $U_{\mathbf x}$. $\blacksquare$

---

<a id="20_rectangles/4_axes::lem::readout"></a>`lem::readout` << [def::axis](#20_rectangles/4_axes::def::axis), [20_rectangles/3_potential::def::labels](3_potential.md#20_rectangles/3_potential::def::labels), [20_rectangles/1_spectral::def::information](1_spectral.md#20_rectangles/1_spectral::def::information)

**Lemma (Reading a point).**
Fix a measurable axis, an optimal law and coordinate labels $\mathbf Z$. For each $y$ let $R_y$ be a deterministic function of $T_\ell y$, with the function allowed to depend on $y$. The labels must be fixed before taking the mean over $y$. Then

$$
 \begin{aligned}
  \mathbb E_{y\sim\nu}\mathsf I(\mathbf Z;R_y)
    &\le c(\mathbf Z)/(2\lambda)+O(X^{-90}),\\
  \mathbb E_{y\sim\nu}\mathbb E_z
  \operatorname{TV}\big(\mathcal L(R_y\mid\mathbf Z=z),\mathcal L(R_y)\big)
    &\le\sqrt{108c(\mathbf Z)/\Lambda_{\rm m}+64e\,qL/A}
                  +2X^{-50}+4qX^{-340}.
 \end{aligned}
$$

Here $\mathcal L$ denotes probability law. The second bound is $O(K^{-15t})$ if $c(\mathbf Z)\le\xi_{\rm m}$.

**Proof.**

1. **Information.** In matrix space first apply $M\mapsto D_1 M D_2$, then measure the pair of input and output indices by the projections $M\mapsto P_{y'}MP_y$ where $P_y$ projects onto $E_y$. This is a projective measurement in a rotated basis. On $v^\circ$ the input index $Y$ has law $\nu$ independently of $\mathbf X$ by unitarity. Given $\mathbf X$ and $Y=y$, the probability of $Y'\ne T_\ell y$ is at most $X^{-100}$, since

   $$
     \|(I-P_{T_\ell y})D_1U(\mathbf X)D_2 P_y\|_2^2
           \le X^{-100}\dim E_y .
   $$

   Outside that error event $T_\ell Y$ is determined by $Y,Y'$. Recording the error indicator and on error one of at most $d$ values gives $\mathsf H(T_\ell Y\mid Y,Y')\le h_2(X^{-100})+X^{-100}\log d$. The chain rule and [partition](3_potential.md#20_rectangles/3_potential::lem::partition) give

   $$
      \mathbb E_y\mathsf I(\mathbf Z;R_y)
      \le\mathsf I(\mathbf Z;Y,T_\ell Y)
      \le\mathsf I(\mathbf Z;Y,Y')+\mathsf H(T_\ell Y\mid Y,Y')
      \le c(\mathbf Z)/(2\lambda)+O(X^{-90}).
   $$

2. **Variation.** Measuring $d^{-1/2}U_{\mathbf X}$ directly by the block projections gives the exact pair $(Y,T_\ell Y)$. The rotated vector $D_1vD_2$ is within $X^{-50}+2qX^{-340}$ of it. By [measurement](1_spectral.md#20_rectangles/1_spectral::lem::measurement) this bounds the variation error for the pair, conditionally on each input and hence also conditionally on any label and unconditionally. The exact conditional and unconditional laws have the same first marginal $\nu$. Their variation is therefore the mean of the variations of their second coordinates given $Y$. Passing to the function $R_y$ cannot increase that distance.

   Apply the measurement bound to $\rho_z,\rho$, extending both by zero to the full matrix space. Averaging over $z$, the required distance is at most

   $$
      \tfrac12\mathbb E_z\|\rho_z-\rho\|_1+2X^{-50}+4qX^{-340}.
   $$

   Cauchy–Schwarz and [trace_distance](3_potential.md#20_rectangles/3_potential::lem::trace_distance) prove the second inequality. The last assertion uses $\xi_{\rm m}/\Lambda_{\rm m}=K^{-30t}$ and $qL/A\le2 e^{-170W_+}$. $\blacksquare$

---

<a id="20_rectangles/4_axes::def::pair_condition"></a>`def::pair_condition` << [def::axis](#20_rectangles/4_axes::def::axis)

**Definition (Pairs of invariant sets).**
Let $\Omega$ be partitioned into sets $O$ preserved individually by a permutation group $A_\ell$. Write $(A_\ell)_O$ for its image on $O$ and $\nu(O)=\sum_{y\in O}\nu(y)$. The pair condition with exception $\eta$ means that for each $O$ the total mass of $Q$ for which

$$
        A_\ell\longrightarrow (A_\ell)_O\times (A_\ell)_Q
$$

is not onto is at most $\eta$. We use the same definition for a group generated by several axes.

---

<a id="20_rectangles/4_axes::lem::restrict_axes"></a>`lem::restrict_axes` << [def::pair_condition](#20_rectangles/4_axes::def::pair_condition), [20_rectangles/3_potential::def::labels](3_potential.md#20_rectangles/3_potential::def::labels)

**Lemma (Restriction for pairs and characters).**
Take $l$ axes on one rectangle $\mathbf V_0$ with one partition into sets of size at most $R\ge2$, invariant under each axis. Fix $0<\kappa<1$. There is a subrectangle $\mathbf V$ with

$$
 \mathcal F(\mathbf V_0)-\mathcal F(\mathbf V)
   \ll_\kappa l\left(R^7\log^2(2R)
           + d\log(2d)\log(2qd)/q\right)
$$

such that the restricted axes all satisfy the pair condition with exception $\kappa R^{-5}/100$. For one common optimal law on $\mathbf V$, each nontrivial character $\chi$ of any restricted $A_\ell$ has

$$
            \max_z\Pr\big(\chi(T_\ell)=z\big)\le\sqrt{0.95}.
$$

Both conclusions persist for all conjugates by allowed permutations permuting the partition.

**Proof.**

1. **Recording a permutation.** At each stage take an optimal law, and restrict axes by [axes_restrict](#20_rectangles/4_axes::lem::axes_restrict). If the pair condition fails at $O$ for one axis, label each coordinate by $t_{i,X_i}|_O$. By [partition](3_potential.md#20_rectangles/3_potential::lem::partition) a rectangle class loses at most $\log(\lfloor R\rfloor!)\le R\log R$. The new group of this axis is contained in the kernel of the old action on $O$. At each offending $Q$ this kernel has proper image in the old image on $Q$. Otherwise the joint image contains $1\times(A_\ell)_Q$ and projects onto $(A_\ell)_O$, giving the full product.

   Hence $\sum_Q\nu(Q)\log|(A_\ell)_Q|$ drops by at least $\kappa R^{-5}(\log2)/100$. Initially it is at most $R\log R$, and no restriction ever increases it. This bounds the cost of such steps per axis by $O_\kappa(R^7\log^2(2R))$.

2. **Recording a character.** If for a nontrivial prime order character the collision probability of $\chi(T_\ell)$ exceeds $0.95$, record the separate values $\chi(t_{i,X_i})$. To bound the cost, let $u_i$ be the probability that two independent copies of this coordinate value differ. Convolving with a probability averages translates and cannot increase the Euclidean norm. Collision probability is its square, so every subproduct has collision probability exceeding $0.95$. In particular each $u_i<0.05$.

   If $\sum_i u_i\ge0.2$, choose a subfamily with sum in $[0.2,0.25]$. The probability of exactly one unequal coordinate in it is at least $0.2(1-0.25)>0.05$ by independence. Such an outcome has unequal products, a contradiction. Thus $\sum_i u_i<0.2$. Each coordinate has a most probable value of mass at least $1-u_i$, since collision probability is bounded by the largest mass. The prime order of $\chi$ divides $|A_\ell|$, hence divides $|\Omega|!$ and is at most $d$. Encoding whether the value differs from this mode and then recording it in that event gives, by concavity of binary entropy,

   $$
        c(\mathbf Z)\le h_2(0.2/q)+(0.2/q)\log d\ll\log(2qd)/q .
   $$

   Use [partition](3_potential.md#20_rectangles/3_potential::lem::partition) to take a rectangle class at that cost. Its group lies in the proper kernel of $\chi$. There are at most $\log_2(|\Omega|!)$ such strict decreases per axis.

3. **Termination.** Perform either kind of available restriction until neither applies. Every step strictly decreases at least one group and enlarges none, so this stops. The two costs sum to the asserted bound. For the final law, collision probability at most $0.95$ bounds each atom by $\sqrt{0.95}$. Every nontrivial character has a nontrivial power of prime order, and taking a power can only combine atoms. A change of base points merely translates the product law. Conjugating the axes transports both the pairs and the characters, with unchanged masses. $\blacksquare$

---

<a id="20_rectangles/4_axes::lem::union_pairs"></a>`lem::union_pairs` << [def::pair_condition](#20_rectangles/4_axes::def::pair_condition)

**Lemma (Pairs for a union).**
Suppose each of any number of axes preserves a common partition into sets of size at most $R\ge2$ and satisfies the pair condition with exception $\kappa R^{-5}/100$. The group $P$ they generate satisfies the pair condition with exception $\kappa/100$.

**Proof.**
For fixed $O$ select axes generating $P_O$ by repeatedly adding one increasing the image. It takes at most $\log_2|P_O|\le R\log_2 R\le R^5$ axes. Outside the union of their exceptional sets each of these axes gives its full $O$-image times the identity on $Q$. Thus the joint image of $P$ contains $P_O\times1$ and projects onto $P_Q$, giving the assertion. $\blacksquare$
