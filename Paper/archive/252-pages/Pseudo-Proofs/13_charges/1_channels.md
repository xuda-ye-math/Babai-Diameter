---
namespace: 13_charges/1_channels
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../10_scales/1_parameters.md
  - ../10_scales/2_mother.md
  - ../11_residuals/2_quotients.md
---

# Information in two random products

We first work in finite dimensions with finite probability laws. Two products of unitary matrices record independent choices. Both products have decreasing indices from left to right, with new factors adjoined at opposite ends. At any position, knowledge of specified choices removes the corresponding factors and leaves two independent ensembles.

---

<a id="13_charges/1_channels::def::channel"></a>`def::channel` << [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Channels and information).**
For positive semidefinite matrices on the same space set

$$
 D(A\Vert B)=\operatorname{tr}A\log A-\operatorname{tr}A\log B
       \quad\text{if }\operatorname{supp}A\subseteq\operatorname{supp}B ,
$$

where the support is the orthogonal complement of the kernel and logarithms are evaluated on the respective supports. Otherwise put $D(A\Vert B)=+\infty$. Probability vectors act as diagonal matrices.

A pure state is the projection onto the span of a unit vector. A register is a tensor factor. The partial trace over $F$ is characterized by

$$
  \operatorname{tr}\big(T\operatorname{Tr}_F A\big)
   =\operatorname{tr}\big((T\otimes I_F)A\big)
$$

for all $T$ on the remaining registers. This sums the diagonal blocks in any orthonormal basis of $F$, so it preserves positivity and trace. A partial trace of a state is its marginal on the remaining registers. Here a channel is a composition of maps $A\mapsto VAV^*$ for isometries $V$ and partial traces. Reordering tensor factors is allowed by unitary identification. A measurement with effects $E_j\succeq0$, $\sum_jE_j=I$, returns a classical register with diagonal probabilities $\operatorname{tr}(E_j A)$.

For a classical label $z$ and states $\theta_z$ let

$$
 \theta=\mathbb E_z\theta_z,\qquad
 \chi(z\mapsto\theta_z)=S(\theta)-\mathbb E_z S(\theta_z).
$$

This is the Holevo information in the quantum register about $z$. Given a second classical label, the conditional information is the average of this quantity under each conditional law of positive probability, with the corresponding conditional states. In particular one may use a different channel for each value of the given label, keeping it fixed over the unknown choices in that law.

---

<a id="13_charges/1_channels::lem::processing"></a>`lem::processing` << [def::channel](#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Data processing).**
Measurements are channels. For a channel $\Phi$ and states $A,B$,

$$
 \|\Phi(A)-\Phi(B)\|_1\le\|A-B\|_1,\qquad
 0\le D(\Phi(A)\Vert\Phi(B))\le D(A\Vert B).
$$

For an ensemble on an $n$-dimensional space and a fixed channel,

$$
 0\le\chi(z\mapsto\Phi(\theta_z))
     \le\chi(z\mapsto\theta_z)
     =\mathbb E_z D(\theta_z\Vert\theta)
     \le\log n .
$$

The same comparison holds conditionally when the channel may depend on the given label and is fixed on each conditional ensemble.

**Proof.**

1. **Measurements and trace norm.** In two copies of the outcome space with orthonormal bases $e_j$ use the isometry

   $$
        v\longmapsto\sum_j e_j\otimes e_j\otimes E_j^{1/2}v .
   $$

   Indeed the squared norm is $\sum_j\langle v,E_jv\rangle=\|v\|^2$. Tracing out the second and third registers gives the stated outcome law. An isometric embedding preserves nonzero singular values. Under partial trace, a test by an operator $T$ of norm at most one becomes a test by $T\otimes I_F$ of the same norm. Trace norm duality as in [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement) gives the first inequality.

2. **Joint convexity.** First let $A_j,B_j$ be positive definite, with sums $A,B$. On the Hilbert space of matrices put $\mathcal T_{A,B}X=BXA^{-1}$ and define an isometry into a direct sum by

   $$
    VX=(XA^{-1/2}A_j^{1/2})_j,\qquad
    V^*(Y_j)_j=\sum_jY_j A_j^{1/2}A^{-1/2}.
   $$

   Indeed $V^*VX=X$, and with $\mathcal T=\bigoplus_j\mathcal T_{A_j,B_j}$ one has

   $$
    V^*\mathcal T V X
      =\sum_j B_j X A^{-1/2} A_j^{-1/2} A_j^{1/2} A^{-1/2}
      =BXA^{-1}.
   $$

   Left multiplication by $B$ and right multiplication by $A^{-1}$ are commuting positive definite operators. Thus $\mathcal T_{A,B}$ is positive definite and its logarithm sends $X$ to $(\log B)X-X\log A$. The same holds for each summand. In particular

   $$
       \langle\sqrt A,(-\log\mathcal T_{A,B})\sqrt A\rangle
          =D(A\Vert B).
   $$

   To compare logarithms, write $\mathcal T+tI$ for $t\ge0$ in blocks along the range of $V$ and its orthogonal complement, identifying the first block with the domain of $V$. For blocks $C,D,D^*,F$ in row order the first block of the inverse is $(C-DF^{-1}D^*)^{-1}\succeq C^{-1}$. This follows by eliminating the second variable and using reversal of the positive definite order by inversion, seen by conjugating the smaller matrix to the identity. Hence

   $$
      (V^*\mathcal T V+tI)^{-1}\preceq V^*(\mathcal T+tI)^{-1}V .
   $$

   Subtract $(1+t)^{-1}I$ and integrate on $[0,\infty)$. The scalar integral for a spectral value $x>0$ is $-\log x$. Evaluate the resulting inequality on $\sqrt A$. Since $V\sqrt A=(\sqrt{A_j})_j$, this gives

   $$
                D\left(\sum_j A_j\ \Big\Vert\ \sum_j B_j\right)
                        \le\sum_j D(A_j\Vert B_j).
   $$

   For semidefinite inputs with finite right side add $\delta I$ to each matrix and let $\delta$ decrease to zero. The support inclusion also holds for the sums since the kernel of a positive sum is the intersection of the kernels.

   In an eigenbasis of each second argument the diagonal of the first vanishes on its kernel. The added terms there are $O(\delta|\log\delta|)$, and the remaining logarithms of the second argument converge on its support. The first trace term converges by continuity of $x\log x$ at zero. This proves the inequality, which is automatic for infinite right side. Scaling both arguments by the same positive number scales $D$ by that number, giving the assertion for weighted averages as well.

3. **Discarding a register.** On an $r$-dimensional register $F$ let $Ue_j=e_{j+1}$ with indices modulo $r$, and $Ve_j=e^{2\pi\mathrm i j/r}e_j$. Average conjugations by $I\otimes U^aV^b$ over $0\le a,b<r$. Averaging over $b$ removes the off-diagonal blocks. Averaging next over $a$ puts the sum of the diagonal blocks divided by $r$ in every diagonal position. The result on $A$ is $(\operatorname{Tr}_F A)\otimes I_F/r$.

   Relative entropy is unchanged by simultaneous isometric embeddings, by evaluating both logarithms on the embedded supports. Tensoring both arguments by $I_F/r$ also leaves it unchanged since the common logarithmic shift cancels and the traces sum over $r$ copies. Joint convexity now proves the partial trace inequality. Tracing out every register gives scalar arguments $1,1$, hence nonnegativity for states.

4. **Ensembles.** Each positive-weight $\theta_z$ has support in the support of $\theta$. Linearity of the second trace term gives the displayed identity for $\chi$, so averaging the channel inequality gives data processing. The spectral entropy of any state lies between zero and $\log n$, the upper bound following also from $D(\theta\Vert I/n)\ge0$. Applying the argument at each value of the given label and averaging proves the conditional assertion. $\blacksquare$

---

<a id="13_charges/1_channels::lem::binary"></a>`lem::binary` << [def::channel](#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Binary tests).**
Let $\theta=\mathbb E_z\theta_z$ and $\chi=\chi(z\mapsto\theta_z)$.

1. Every self-adjoint contraction $T$ satisfies

   $$
       \mathbb E_z\left|\operatorname{tr}\big(T(\theta_z-\theta)\big)\right|^2
                    \le 2\chi .
   $$

2. For a fair choice of states $\theta_C,\theta_D$ let $p_C,p_D$ be the probabilities of one fixed event in a common measurement. Then $p_D\le8\chi+4p_C$.

**Proof.**

1. **Quadratic bound.** For binary laws with first probabilities $p,q$ write their relative entropy as $D_2(p\Vert q)$. For $0<q<1$ it vanishes with its first derivative at $p=q$ and has second derivative $1/p+1/(1-p)\ge4$ in $0<p<1$. Thus $D_2(p\Vert q)\ge2(p-q)^2$, including endpoints by continuity or the support rule. Apply [processing](#13_charges/1_channels::lem::processing) to the effects $(I\pm T)/2$. The first probabilities differ by $\operatorname{tr}(T(\theta_z-\theta))/2$, giving the result on averaging.

2. **A rare event.** Set $q=(p_C+p_D)/2$. Combining the effects in the event gives a binary test. Apply the relative entropy estimate in the proof of [square_roots](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::square_roots) to the binary law with first probability $p_C$ and the mean law. Keeping the term for the event gives $D_2(p_C\Vert q)\ge(\sqrt{p_C}-\sqrt q)^2$. By [processing](#13_charges/1_channels::lem::processing) this relative entropy is at most $2\chi$. Hence $q\le2p_C+2(\sqrt q-\sqrt{p_C})^2\le2p_C+4\chi$, so $p_D\le2q$ has the asserted bound. $\blacksquare$

---

<a id="13_charges/1_channels::lem::continuity"></a>`lem::continuity` << [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), [def::channel](#13_charges/1_channels::def::channel)

**Lemma (Entropy continuity with a density bound).**
Let $A,B$ be states supported in a common space of dimension $n$, with $\|A\|,\|B\|\le M$ and $\|A-B\|_1\le\delta\le1$. Then

$$
     |S(A)-S(B)|\le\delta\log(enM/\delta).
$$

Use zero at $\delta=0$. In particular the bound $n\delta\log(e/\delta)$ always holds. For two ensembles with the same law, if corresponding states have trace norm difference at most $\delta$ and all are supported in one $n$-dimensional space, the difference of their information quantities is at most $2n\delta\log(e/\delta)$.

**Proof.**
For $0\le x,y\le M$ put $\phi(x)=-x\log(x/M)$ and $t=|x-y|$. We have

$$
                  |\phi(x)-\phi(y)|\le t\log(eM/t).
$$

Indeed the increase over an interval of length $t$ is at most $\phi(t)$ by concavity and $\phi(0)=0$. The decrease is at most $t$ since $\phi'\ge-1$ on $(0,M]$. This proves the estimate including $t=0$ by continuity.

Write $a_j,b_j$ for the diagonals of $A,B$ in an eigenbasis of $A$. The diagonal of $B$ is obtained from its eigenvalues by a doubly stochastic matrix of squared absolute overlaps with that basis. Concavity of $-x\log x$ gives $S(B)\le-\sum b_j\log b_j$. Also $\sum_j|a_j-b_j|\le\delta$ by [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement). Since both diagonals sum to one, the shifts by $\log M$ cancel. Thus, for $t_j=|a_j-b_j|$ and $u=\sum t_j$,

$$
 S(B)-S(A)
  \le\sum_j\big(\phi(b_j)-\phi(a_j)\big)
  \le\sum_j t_j\log(eM/t_j)
  \le u\log(enM/u)\le\delta\log(enM/\delta).
$$

The penultimate inequality uses concavity and the last uses $u\le\delta\le1\le nM$. Interchange the states to obtain the absolute bound. Taking $M=1$ gives the coarser estimate since $\log n\le n-1$. Mean states also differ by at most $\delta$ in trace norm by convexity. Apply the coarser estimate to them and to every corresponding pair, then use the definition of information<sup>[channel](#13_charges/1_channels::def::channel)</sup>. $\blacksquare$

---

<a id="13_charges/1_channels::def::products"></a>`def::products` << [def::channel](#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Matrix vectors and the two products).**
Fix an orthonormal basis of $A=\mathbb C^d$ and the conjugate basis of $B=\overline A$. Use $\operatorname{vec}(uv^*)=u\otimes\bar v$ to identify the matrix Hilbert space with $A\otimes B$. For a unitary $U$ put

$$
 |U\rangle=d^{-1/2}\operatorname{vec}(U),\qquad
 U^\#=U\otimes\bar U,\qquad
 J(U)=\mathbb E\,|U\rangle\langle U| ,
$$

where $J$ averages over the specified randomness of $U$. Then $U^\#$ acts by conjugation on matrices. Each marginal of $|U\rangle\langle U|$ is $I/d$ by orthonormality of the rows and columns of $U$. Matrix entries in the fixed bases allow the same convention on either of the two $d$-dimensional spaces. For an additional register $L$ put $\widehat U=I_L\otimes U$.

At $s$ ordered positions fix $d$-dimensional unitaries $X_{ia}$ and $G_i(g)$. At position $i$ the indices $a$ run from $1$ to $k_i$ and $g$ runs over a finite set with a specified probability law. Take all $\alpha_i,g_i$ independently, with $\alpha_i$ uniform on its indices and $g_i$ of the specified law. Abbreviate $G_i=G_i(g_i)$ in products. Form the actual matrix products

$$
 M_1=Z_{s+1}=I,\qquad
 M_{i+1}=X_{i,\alpha_i}M_i,\qquad
 Z_i=Z_{i+1}G_i
 \quad(1\le i\le s).
$$

Thus $M_i$ uses positions strictly before $i$ and $Z_{i+1}$ positions strictly after $i$, both in decreasing order from left to right. Put

$$
 \Delta_{N,i}=S(J(M_{i+1}))-S(J(M_i)),\qquad
 \Delta_{H,i}=S(J(Z_i))-S(J(Z_{i+1})).
$$

Either family of choices can be made trivial by using the identity matrix at every position.

---

<a id="13_charges/1_channels::lem::increments"></a>`lem::increments` << [def::products](#13_charges/1_channels::def::products), [def::channel](#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Information at a position).**
For the two products, the information quantities of the following ensembles are $\Delta_{N,i}$ and $\Delta_{H,i}$ respectively.

$$
     a\longmapsto J(\overline{X_{ia}M_i}),\qquad
     g\longmapsto J((Z_{i+1}G_i(g))^*).
$$

Both increments are nonnegative and

$$
                \sum_i\Delta_{N,i}\le2\log d,\qquad
                \sum_i\Delta_{H,i}\le2\log d .
$$

For a joint interpretation, give each choice of all classical labels the vector

$$
       |\overline{M_{s+1}}\rangle\otimes|Z_1^*\rangle .
$$

Given $\alpha_{i+1},\ldots,\alpha_s$ and $g_1,\ldots,g_{i-1}$, the information about $(\alpha_i,g_i)$ in the two registers together is $\Delta_{N,i}+\Delta_{H,i}$.

**Proof.**
The vectorization in [products](#13_charges/1_channels::def::products) gives

$$
     |XU\rangle=(X\otimes I)|U\rangle,\qquad
     |UX\rangle=(I\otimes X^{\mathsf T})|U\rangle .
$$

Independence implies that at fixed $\alpha_i=a$ the conditional state $J(X_{ia}M_i)$ is a unitary conjugate of $J(M_i)$, and at fixed $g_i=g$ the state $J(Z_{i+1}G_i(g))$ is a unitary conjugate of $J(Z_{i+1})$. Their averages are $J(M_{i+1})$ and $J(Z_i)$.

Conjugating a matrix entrywise conjugates its vector coordinates, and taking its adjoint also interchanges the two indices. These transformations preserve the spectra of the conditional states and of the averages. We use the transformed vectors as input states throughout. Thus the two information quantities are exactly the displayed entropy differences. By [processing](#13_charges/1_channels::lem::processing) they are nonnegative. The sums telescope from pure states to states on spaces of dimension $d^2$, giving the two bounds.

For the conditional assertion the known choices determine the left factors

$$
     \overline{X_{s,\alpha_s}\cdots X_{i+1,\alpha_{i+1}}}
        \quad\text{and}\quad G_1^*\cdots G_{i-1}^* .
$$

Their inverses act by known unitaries on the first factors of the matrix vectors. After removing these factors and fixing $(a,g)$, the remaining randomness in $M_i$ and $Z_{i+1}$ is independent, with the original laws. Thus the conditional state after this removal is

$$
       J(\overline{X_{ia}M_i})\otimes J((Z_{i+1}G_i(g))^*).
$$

The average over $a,g$ is also a tensor product, by their independence. Entropy adds on tensor products by multiplying eigenvalues. The conditional information is therefore the sum of the increments for every value of the given choices. The sums above use the two telescoping identities even though the given choices vary with $i$. $\blacksquare$

---

<a id="13_charges/1_channels::lem::marginal"></a>`lem::marginal` << [def::products](#13_charges/1_channels::def::products), [def::channel](#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (A channel for a fixed marginal).**
Let $\Xi$ be a state on $A\otimes F$ with marginal $I/d$ on $A$. There is one channel taking $|U\rangle\langle U|$ to

$$
           (U\otimes I_F)\Xi(U^*\otimes I_F)
$$

for every unitary $U$ on $A$. With the tensor factors reordered this holds on any designated $d$-dimensional register. The two complementary marginals of any pure state have the same nonzero eigenvalues with multiplicity.

**Proof.**
Diagonalize $\Xi=\sum_j p_j v_j v_j^*$ with orthonormal $v_j$. Adjoin a register $E$ with basis $f_j$ and form $\xi=\sum_j\sqrt{p_j}v_j\otimes f_j$, so $\operatorname{Tr}_E\xi\xi^*=\Xi$. Write $\xi=d^{-1/2}\sum_l e_l\otimes w_l$ along the chosen basis of $A$. Its marginal on $A$ has entries $\langle w_m,w_l\rangle/d$ in row $l$, column $m$. Thus the $w_l$ are orthonormal.

The map $\bar e_l\mapsto w_l$ is an isometry from $B$ to $F\otimes E$. Applying it on the second register of the vector $|U\rangle=d^{-1/2}\sum_l Ue_l\otimes\bar e_l$ gives $(U\otimes I_{F\otimes E})\xi$. Tracing out $E$ gives the required channel, independent of $U$.

For the last assertion, write the vector in product bases as a coefficient matrix $C$. The two marginals are $CC^*$ and the transpose of $C^*C$. Their nonzero eigenvalues are precisely the squares of the nonzero singular values of $C$. $\blacksquare$

---

<a id="13_charges/1_channels::lem::suffix"></a>`lem::suffix` << [def::products](#13_charges/1_channels::def::products), [def::channel](#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Effect of a suffix on a fixed state).**
At position $i$ let $\Omega$ be a fixed state on $L\otimes A$, with $\dim L=k$ and $\operatorname{Tr}_L\Omega=I/d$. Suppose that for every possible $Z_{i+1}$,

$$
       \|\widehat Z_{i+1}^*\Omega\widehat Z_{i+1}-\Omega\|_1\le\delta
                      \quad(0<\delta\le1).
$$

Then for $\bar\Omega=\mathbb E_{g_i}\widehat G_i^*\Omega\widehat G_i$,

$$
       0\le S(\bar\Omega)-S(\Omega)
          \le\Delta_{H,i}+2kd\delta\log(e/\delta).
$$

**Proof.**
The ensemble $g\mapsto\widehat{G_i(g)}^*\Omega\widehat{G_i(g)}$ has information $S(\bar\Omega)-S(\Omega)$ by unitary invariance, hence nonnegative information by [processing](#13_charges/1_channels::lem::processing). Use [marginal](#13_charges/1_channels::lem::marginal) after moving the $d$-dimensional register of $\Omega$ to the first position, then restoring the order. On the second ensemble of [increments](#13_charges/1_channels::lem::increments) this one channel gives the conditional states

$$
  \mathbb E_{Z_{i+1}}
        \widehat{G_i(g)}^*\,\widehat Z_{i+1}^*\Omega
                           \widehat Z_{i+1}\,\widehat{G_i(g)} .
$$

The order follows from $(Z_{i+1}G_i(g))^*=G_i(g)^* Z_{i+1}^*$. Each conditional state differs from the corresponding target by at most $\delta$ in trace norm. The processed ensemble has information at most $\Delta_{H,i}$ by [processing](#13_charges/1_channels::lem::processing). Apply [continuity](#13_charges/1_channels::lem::continuity) in dimension $kd$ to obtain the bound. $\blacksquare$

---

<a id="13_charges/1_channels::lem::translation"></a>`lem::translation` << [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (A common law for left translations).**
Under the original group assumptions, for all sufficiently large indices and every subgroup $J\le G$ there is an integer $P^{100}\le t\le P^{110}$ such that $g$ uniform on $J\cap B_t$ satisfies

$$
       \operatorname{TV}\big(\operatorname{law}(xg),\operatorname{law}(g)\big)
                 \le P^{-7} \qquad (x\in J\cap B_{P^{100}}).
$$

**Proof.**
Put $r=P^{100}$ and $C_a=J\cap B_{ar}$. Among $1\le a<P^{10}$ there is some $a$ with $|C_{a+1}|\le(1+P^{-7})|C_a|$. Otherwise $h(J)\ge (P^{10}-1)\log(1+P^{-7})\gg P^3$, contrary to $h(G)\le Y=P^{o(1)}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). For $t=ar$ the sets $C_a,xC_a$ have equal size and their union lies in $C_{a+1}$. Thus the mass lost from $C_a$ by left translation is at most $P^{-7}$. This is the total variation distance of the uniform laws. $\blacksquare$

---

<a id="13_charges/1_channels::lem::cut"></a>`lem::cut` << [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [10_scales/2_mother::def::mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [def::products](#13_charges/1_channels::def::products), [def::channel](#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (An averaged spectral projection).**
Use the original model $\pi_*$ at a sufficiently large index and a subgroup $J\le G$ with the law in [translation](#13_charges/1_channels::lem::translation). Let $\dim L=k\ge2$, $A=\mathbb C^d$ for the dimension of $\pi_*$, and let $\Omega\preceq I/d$ be a state on $L\otimes A$. With $G_g=\pi_*(g)$ put $\bar\Omega=\mathbb E_g\widehat G_g^*\Omega\widehat G_g$. If $S(\bar\Omega)-\log d\le\eta\log k$ for some $\eta\ge0$, the matrices

$$
    Q_0=\mathbf1_{[1/(d\sqrt k),1]}(\bar\Omega),\qquad
    Q'=\mathbb E_g\widehat G_g Q_0\widehat G_g^*
$$

satisfy

$$
 \begin{gathered}
     0\preceq Q'\preceq I,\qquad
     \operatorname{tr}Q'\le d\sqrt k,\qquad
     \operatorname{tr}(Q'\Omega)\ge1-2\eta,\\
     \|Q'\widehat{\pi_*(x)}-\widehat{\pi_*(x)}Q'\|\le P^{-5}
                        \quad(x\in J\cap B_{P^{100}}).
 \end{gathered}
$$

**Proof.**
Since $\bar\Omega\preceq I/d$, every positive eigenvalue $\lambda$ contributes $\lambda(-\log(d\lambda))\ge0$ to the entropy excess over $\log d$. Below the cut this is at least $\lambda(\log k)/2$, so the discarded mass is at most $2\eta$. The rank of $Q_0$ is at most $d\sqrt k$ by trace one. Conjugation and averaging preserve the trace and the positive contraction bounds, and $\operatorname{tr}(Q'\Omega)=\operatorname{tr}(Q_0\bar\Omega)$.

The projection $Q_0$ is determined by the law before averaging its conjugates. Conjugate $Q'$ by $\widehat{\pi_*(x)}$. Replacing $\pi_*(x)\pi_*(g)$ by $\pi_*(xg)$ on both sides of $Q_0$ costs at most $2\epsilon$ by the local product rule<sup>[model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)</sup> in the original domain<sup>[ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient)</sup>, since $|xg|\le P^{100}+P^{110}$. Replacing the translated law by the original one costs at most $2P^{-7}$ by [translation](#13_charges/1_channels::lem::translation), as each operator averaged has norm at most one. The sum is at most $P^{-5}$. Multiplication by a unitary converts the estimate to the stated commutator bound. $\blacksquare$
