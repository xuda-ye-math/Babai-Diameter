---
namespace: 1_foundations/4_spectral
imports:
  - 1_notation.md
---

# Measurements and binary tests

We work with finite probability spaces and finite dimensional complex Hilbert spaces. For a vector $v$, the operator $vv^*$ sends $w$ to $v\langle v,w\rangle$. We use the unnormalized matrix norms<sup>[norms](1_notation.md#1_foundations/1_notation::def::norms)</sup>.

---

<a id="1_foundations/4_spectral::def::information"></a>`def::information` << [1_foundations/1_notation::def::norms](1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::coefficient](1_notation.md#1_foundations/1_notation::def::coefficient)

**Definition (Entropy and measurements).**
For a finite random variable $Z$ with probabilities $p_z$ write $\mathsf H(Z)=-\sum_z p_z\log p_z$, using $0\log0=0$. Write $h_2(p)$ for the entropy of $(p,1-p)$. Conditional entropy is the mean of the conditional entropies over the conditioning variable. Mutual information is $\mathsf I(Z;D)=\mathsf H(D)-\mathsf H(D\mid Z)$. A state $A$ is positive semidefinite of trace one. Set

$$
 S(A)=-\operatorname{tr}(A\log A),\qquad
 \|T\|_1=\operatorname{tr}\sqrt{T^*T}.
$$

For a family of orthogonal projections $Q_i$ summing to the identity, measuring $A$ gives probabilities $\operatorname{tr}(Q_i A)$. If $A=\mathbb E vv^*$ for random unit vectors $v$, the probabilities are the averages of $\|Q_i v\|^2$. For two laws $p,q$ on a common finite set put $\operatorname{TV}(p,q)=\tfrac12\sum_i|p_i-q_i|$.

---

<a id="1_foundations/4_spectral::lem::measurement"></a>`lem::measurement` << [def::information](#1_foundations/4_spectral::def::information)

**Lemma (Information in a measurement).**
Let $A_z$ be states on a space of dimension $n$, $B=\mathbb E_Z A_Z$, and let $D$ be obtained by measuring $A_Z$ with one fixed family of projections. Then

$$
 0\le\mathsf I(Z;D)\le S(B)-\mathbb E_Z S(A_Z)\le\log n .
$$

The total variation distance between the measurements of any two states $A,B$ is at most $\tfrac12\|A-B\|_1$. For vectors $u,v$ of norm at most one,

$$
 \|uu^*-vv^*\|_1\le 2\|u-v\|.
$$

**Proof.**

1. **Compression.** First take positive definite $A,B$ and delete zero projections. Write $a_i=\operatorname{tr}(Q_i A)$, $b_i=\operatorname{tr}(Q_i B)$. On the Hilbert space of matrices let $\mathcal T(M)=BMA^{-1}$. Left and right multiplication commute, so $\mathcal T$ is positive definite. The map $V e_i=Q_i A^{1/2}/\sqrt{a_i}$ on the coordinate basis is an isometry, and cyclicity of trace gives

   $$
       V^*\mathcal T V=\operatorname{diag}(b_i/a_i),
       \qquad V(\sqrt{a_i})_i=A^{1/2}.
   $$

   For $t\ge0$ the upper left block of $(\mathcal T+tI)^{-1}$ in the decomposition by the image of $V$ is the inverse of a Schur complement. The complement subtracts a positive semidefinite term from the upper left block of $\mathcal T+tI$. Hence

   $$
       (V^*\mathcal T V+tI)^{-1}\le V^*(\mathcal T+tI)^{-1}V .
   $$

   Subtract $(1+t)^{-1}I$ from both sides and integrate from zero to infinity. By spectral decomposition this gives $-\log(V^*\mathcal T V)\le V^*(-\log\mathcal T)V$. Evaluation on $(\sqrt{a_i})_i$, using $(\log\mathcal T)M=(\log B)M-M\log A$, yields

   $$
       \sum_i a_i\log(a_i/b_i)\le\operatorname{tr}A(\log A-\log B).
   $$

2. **Averaging.** Apply this with $A=A_z$ and average over $z$. The two sides become $\mathsf I(Z;D)$ and the entropy difference. The lower bound follows from convexity of $s\log s$ applied to the ratios $a_i/b_i$ with weights $b_i$. For singular states first mix each $A_z$ with the same positive proportion of $I/n$, then let the proportion decrease to zero. Entropies are continuous on finite arrays of probabilities and on states. The entropy of a state is the entropy of its spectrum, between zero and $\log n$.

3. **Variation.** The trace norm is dual to the operator norm by singular value decomposition. Choose signs so that $F=\sum_i\pm Q_i$ gives $\operatorname{tr}F(A-B)=\sum_i|\operatorname{tr}Q_i(A-B)|$. Since $\|F\|\le1$, this proves the variation estimate. In particular, for vectors of norm at most one,

   $$
          \|uu^*-vv^*\|_1\le \|(u-v)u^*\|_1+\|v(u-v)^*\|_1
                 \le 2\|u-v\| . \qquad\blacksquare
   $$

---

<a id="1_foundations/4_spectral::lem::square_roots"></a>`lem::square_roots` << [def::information](#1_foundations/4_spectral::def::information)

**Lemma (Square roots of states).**
If $A,B$ are states and $M=(A+B)/2$, then

$$
  \|\sqrt A-\sqrt B\|_2^2\le 4\big(S(M)-(S(A)+S(B))/2\big).
$$

**Proof.**
Let $u_j,w_k$ be orthonormal eigenbases of $A,M$ with eigenvalues $b_j,c_k$. Since $\ker M\subseteq\ker A$, summands with $c_k=0$ can be omitted. The scalar inequality $-\log x\ge 2(1-\sqrt x)$ gives

$$
 \operatorname{tr}A(\log A-\log M)
 =\sum_{b_j c_k>0} b_j|\langle u_j,w_k\rangle|^2\log(b_j/c_k)
 \ge 2-2\operatorname{tr}(\sqrt A\sqrt M)
 =\|\sqrt A-\sqrt M\|_2^2 .
$$

Add the bound with $B$ in place of $A$ and apply the squared triangle inequality through $\sqrt M$. $\blacksquare$

---

<a id="1_foundations/4_spectral::lem::binary"></a>`lem::binary` << [def::information](#1_foundations/4_spectral::def::information)

**Lemma (Two estimates for a binary test).**
For a finite ensemble of states $A_z$ set $B=\mathbb E_z A_z$ and $\chi=S(B)-\mathbb E_z S(A_z)$.

1. For every self-adjoint contraction $T$,

   $$
      \mathbb E_z|\operatorname{tr}(T(A_z-B))|^2\le 2\chi .
   $$

2. For two equally likely states $A_C,A_D$ let $p_C,p_D$ be the probabilities of a fixed event, given by the same operator $0\preceq E\preceq I$ via $p_i=\operatorname{tr}(EA_i)$. Then $p_D\le 8\chi+4p_C$.

**Proof.**
For $0\preceq E\preceq I$ write $p_z=\operatorname{tr}(EA_z)$ and $p=\mathbb E_z p_z$. Measure the spectral projections of $E$. Given the eigenvalue $e$, output 1 with probability $e$ and 0 otherwise. For the relative entropy of the two-point laws we have

$$
 \mathbb E_z D_2(p_z\Vert p)\le\chi,\qquad
 D_2(a\Vert b)=a\log(a/b)+(1-a)\log((1-a)/(1-b)).
$$

Indeed, for each label of positive probability, split the mass at $e$ under its law and the mean law in proportions $e,1-e$. This preserves their relative entropy. Summing the split masses for each output can only decrease it by convexity of $x\log x$ applied to likelihood ratios with the mean law as weights. Before the split the average is the mutual information in [measurement](#1_foundations/4_spectral::lem::measurement). Terms of zero mass contribute zero. If $p=0$ or $1$, all positive-weight labels have $p_z=p$.

1. **Quadratic estimate.** Take $E=(I+T)/2$. For $0<p<1$, the function $D_2(a\Vert p)$ vanishes with its first derivative at $a=p$ and has second derivative $1/a+1/(1-a)\ge4$. Thus $D_2(a\Vert p)\ge2(a-p)^2$, including the endpoints by continuity. Since $2(p_z-p)=\operatorname{tr}(T(A_z-B))$, averaging proves the bound.

2. **A rare event.** Now $p=(p_C+p_D)/2$. The scalar inequality used in [square_roots](#1_foundations/4_spectral::lem::square_roots) gives
   $D_2(p_C\Vert p)\ge(\sqrt{p_C}-\sqrt p)^2$ by keeping just one of the two squared differences. The other label has nonnegative relative entropy, so

   $$
     p_D\le 2p\le4p_C+4(\sqrt p-\sqrt{p_C})^2
          \le4p_C+4D_2(p_C\Vert p)\le4p_C+8\chi .
     \qquad\blacksquare
   $$
