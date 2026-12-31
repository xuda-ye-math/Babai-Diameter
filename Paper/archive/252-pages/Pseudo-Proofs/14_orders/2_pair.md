---
namespace: 14_orders/2_pair
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - 1_Gaussian.md
---

# Two positions on a cycle of group elements

In this section $X,H,Y$ denote group-valued random variables. We use the relation $Y=HX^{-1}$ to build two Gaussian reference laws, one determined by each endpoint $H,Y$. A lower bound for the mutual information of the endpoints will apply to different laws of $(X,H)$.

---

<a id="14_orders/2_pair::as::lists"></a>`as::lists` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Assumption (Powers and two positions).**
Consider a sequence of finite groups $Q$ with integer parameters $K\to\infty$ and positive reals $F\gg K^{12}$. Let $2\le t\le K$ be an integer. Take a random pair $\Lambda=(X,H)$ in $Q^2$ with law $\Pi$ satisfying $\Pr(\operatorname{ord} X=t)=1$. Put $Y=HX^{-1}$.

A label is a pair $\lambda=(x,h)$ in the support of $\Pi$. For each label form a list by taking each of the following entries and its inverse.

$$
 x^i,\quad hx^i h^{-1}\quad(1\le i<t),\qquad
 hx^i\quad(0\le i<t).
$$

Assume that each position under $\Pi$ has maximum point probability at most $e^{-F/4}$. Allow repetitions within a list, and allow the third family to include the identity. Write $\mathcal Z$ for the union of all list values over labels with positive mass.

---

<a id="14_orders/2_pair::as::compression"></a>`as::compression` << [as::lists](#14_orders/2_pair::as::lists), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Assumption (An almost invariant projection and a dominating state).**
In the setting of [lists](#14_orders/2_pair::as::lists), let $U$ be a finite-dimensional orthogonal or unitary representation of $Q$, with exact multiplication. Assume there are an orthogonal projection $P_0$ of rank $r\ge1$, a state $\rho$ and a parameter $\tau\in\{0,2\}$ such that

$$
 \begin{aligned}
    &r\log K=o(F),\qquad P_0\preceq C K^\tau r\rho,\\
    &\|P_0U_z-U_zP_0\|_2\ll K^{-30}\sqrt r
       &&(z\in\mathcal Z),\\
    &|\operatorname{tr}(\rho U_{z^{-1}z'})|\ll K^{-40-10\tau}
       &&(z,z'\in\mathcal Z,\ z\ne z').
 \end{aligned}
$$

The estimates are uniform with fixed constants. The state may have support beyond the range of $P_0$.

---

<a id="14_orders/2_pair::def::cycle"></a>`def::cycle` << [as::lists](#14_orders/2_pair::as::lists), [as::compression](#14_orders/2_pair::as::compression)

**Definition (The cycle matrix and its two edges).**
For real data in [compression](#14_orders/2_pair::as::compression), let $m=2t$, $u=1-m^{-2}$ and put

$$
   q_i=\frac{u^i+u^{m-i}}{1+u^m}\quad(0\le i<m),\qquad
   \alpha=q_1=q_{m-1}.
$$

For $\lambda=(x,h)$ and $z\in Q$ form the following matrices on two copies of the representation space.

$$
 \begin{aligned}
     A_\lambda&=\begin{pmatrix}0&U_xU_h^*\\ U_h&0\end{pmatrix},&
     J_z&=\begin{pmatrix}0&U_z^*\\ U_z&0\end{pmatrix},\\
     C_\lambda&=\sum_{i=0}^{m-1}q_i A_\lambda^i,&
     T_z&=I+\alpha J_z.
 \end{aligned}
$$

For a matrix $D$ on this space, $D^\circ$ denotes its compression to the image of $P_2=P_0\oplus P_0$, viewed as a $2r$-dimensional matrix. The two edge indices are $h$ and $y=hx^{-1}$. Call $\lambda$ regular if

$$
   |\operatorname{tr}(P_0U_z)|\le rK^{-10}
       \qquad(z=x^i\ \text{or}\ hx^i h^{-1},\ 1\le i<t).
$$

---

<a id="14_orders/2_pair::lem::spectrum"></a>`lem::spectrum` << [def::cycle](#14_orders/2_pair::def::cycle)

**Lemma (Spectra and the gain from two edges).**
All $C_\lambda,T_z$ and their compressions are positive definite with spectra contained in $[c_1m^{-3},C_1m]$ for absolute $c_1,C_1>0$. Define

$$
    l(\zeta)=\sum_{i=0}^{m-1}q_i\zeta^i,\qquad
    b=-\frac1m\sum_{\zeta^m=1}\log l(\zeta),\qquad
    b_1=-\tfrac12\log(1-\alpha^2).
$$

Then $0\le b,b_1\le C_2\log m$ for an absolute $C_2\ge1$, and

$$
    2b_1-b\ge\frac{2\log m}{m}.
$$

**Proof.**
The matrix $A_\lambda$ is orthogonal. By exact multiplication,

$$
    A_\lambda^2=\operatorname{diag}(U_x,U_{hxh^{-1}}),
    \qquad A_\lambda^m=I.
$$

For every $m$th root of unity $\zeta$, summing the two geometric progressions in [cycle](#14_orders/2_pair::def::cycle) gives

$$
 l(\zeta)
   =\frac{1-u^m}{1+u^m}
      \left(\frac1{1-u\zeta}+\frac{u\bar\zeta}{1-u\bar\zeta}\right)
   =\frac{(1-u^m)(1-u^2)}{(1+u^m)|1-u\zeta|^2}.
$$

This is positive. For $j=m-1,m$ one has $j(1-u)u^{j-1}\le1-u^j\le j(1-u)$, with $u^{j-1}\ge1-(j-1)m^{-2}\ge1/2$. Thus $1-u^j\asymp m^{-1}$ for these two exponents. Using $m^{-2}\le|1-u\zeta|\le2$ gives the claimed spectral bounds for $C_\lambda$ by diagonalizing $A_\lambda$ over the complex numbers. The matrix $J_z$ is a symmetric involution, and

$$
  1-\alpha=\frac{(1-u)(1-u^{m-1})}{1+u^m}\asymp m^{-3}.
$$

This proves the bounds for $T_z$ as well. Restrictions of the quadratic forms to a subspace retain the same bounds.

The average of $l$ over all $m$th roots is $q_0=1$. Thus $b\ge0$ by concavity of the logarithm. We have $0<\alpha<1$ and hence $b_1\ge0$. Both upper bounds follow from the spectral estimates above. Multiplying $1-u\zeta$ over all roots gives $1-u^m$, whence

$$
 \begin{aligned}
   b&=-\log\frac{(1-u^m)(1-u^2)}{1+u^m}+\frac2m\log(1-u^m),\\
   1-\alpha^2&=\frac{(1-u^2)(1-u^{2m-2})}{(1+u^m)^2},\\
   2b_1-b&=\log\frac{1-u^{2m}}{1-u^{2m-2}}-\frac2m\log(1-u^m)
       \ge\frac{2\log m}{m},
 \end{aligned}
$$

using $1-u^m\le1/m$ and the nonnegative first logarithm in the last line. These averages use all roots irrespective of their multiplicities in $A_\lambda$. $\blacksquare$

---

<a id="14_orders/2_pair::lem::costs"></a>`lem::costs` << [def::cycle](#14_orders/2_pair::def::cycle), [as::compression](#14_orders/2_pair::as::compression), [14_orders/1_Gaussian::def::observation](1_Gaussian.md#14_orders/1_Gaussian::def::observation)

**Lemma (Compressed Gaussian costs).**
For real data let $\gamma_\lambda=N(0,C_\lambda^\circ)$, $\xi_z=N(0,T_z^\circ)$ and $\gamma=N(0,I_{2r})$. With $b,b_1$ as in [spectrum](#14_orders/2_pair::lem::spectrum), a regular label $\lambda=(x,h)$ satisfies

$$
 \begin{aligned}
    D(\gamma_\lambda\Vert\gamma)&=rb+O(rK^{-6}),\\
    D(\gamma_\lambda\Vert\xi_z)&=r(b-b_1)+O(rK^{-6})
                      \qquad(z=h,hx^{-1}).
 \end{aligned}
$$

For every label the two costs are $O(rK^4)$.

**Proof.**

1. **Comparison with block diagonal matrices.**
   Fix a label and write $A=A_\lambda$, $C=C_\lambda$. For $0\le i<t$,

   $$
   \begin{aligned}
    A^{2i}&=\operatorname{diag}(U_{x^i},U_{hx^ih^{-1}}),\\
    A^{2i+1}&=\begin{pmatrix}0&U_{x^{i+1}h^{-1}}\\ U_{hx^i}&0\end{pmatrix}.
   \end{aligned}
   $$

   The upper right entry corresponds to the inverse of $hx^{t-i-1}$. Thus each nonzero block for a positive power less than $m$ is represented by a list value, and the two edge indices also occur on the list. Since $(1-u^j)(1-u^{m-j})\ge0$ gives $q_j\le1$, the commutator estimates of [compression](#14_orders/2_pair::as::compression) give, for $D=C,T_z$ and $z=h,hx^{-1}$,

   $$
   \begin{aligned}
    \widetilde D&=P_2DP_2+(I-P_2)D(I-P_2),\\
    \|D-\widetilde D\|_2&=\|P_2D-DP_2\|_2\ll mK^{-30}\sqrt r .
   \end{aligned}
   $$

   Both matrices have the lower bound $c_1m^{-3}I$ by [spectrum](#14_orders/2_pair::lem::spectrum). The identity

   $$
   (D+sI)^{-1}-(\widetilde D+sI)^{-1}
       =(D+sI)^{-1}(\widetilde D-D)(\widetilde D+sI)^{-1}
   $$

   bounds this difference in Hilbert–Schmidt norm by $(c_1m^{-3}+s)^{-2}\|D-\widetilde D\|_2$ for $s\ge0$. Take $s=0$ for the inverse. For the logarithm integrate, using the scalar identity

   $$
      \log v=\int_0^\infty\left(\frac1{1+s}-\frac1{v+s}\right)\,ds
      \qquad(v>0)
   $$

   on the eigenvalues. Since the integral of $(c_1m^{-3}+s)^{-2}$ is $m^3/c_1$, restricting the differences to $\operatorname{im}P_2$ gives

   $$
   \begin{aligned}
     \|(D^\circ)^{-1}-(D^{-1})^\circ\|_2&\ll m^7 K^{-30}\sqrt r,\\
     \|\log(D^\circ)-(\log D)^\circ\|_2&\ll m^4 K^{-30}\sqrt r.
   \end{aligned}
   $$

2. **Determinants for a regular label.**
   From now on assume regularity as in [cycle](#14_orders/2_pair::def::cycle). The finite Fourier coefficients

   $$
     c_i=\frac1m\sum_{\zeta^m=1}\zeta^{-i}\log l(\zeta)
           \qquad(0\le i<m)
   $$

   satisfy $c_0=-b$ and $|c_i|\ll\log m$ by the bounds for $l$ in [spectrum](#14_orders/2_pair::lem::spectrum). Summing over $i$ gives $\sum_i c_i\zeta^i=\log l(\zeta)$ at every root, so $\log C=\sum_i c_i A^i$. The odd powers have zero compressed trace. Every nonzero even exponent less than $m$ contributes a compressed trace of absolute value at most $2rK^{-10}$. Also $\log T_z$ is a linear combination of $I,J_z$ with constant coefficient

   $$
      \tfrac12(\log(1+\alpha)+\log(1-\alpha))=-b_1.
   $$

   The compressed trace of $J_z$ vanishes. The trace of a matrix in dimension $2r$ is bounded in absolute value by $\sqrt{2r}$ times its Hilbert–Schmidt norm. Thus the logarithm comparison and $\log\det D^\circ=\operatorname{tr}\log(D^\circ)$ give

   $$
    \begin{aligned}
     \log\det C^\circ&=-2rb+O(rm\log m\,K^{-10}+rm^4K^{-30}),\\
     \log\det T_z^\circ&=-2rb_1+O(rm^4K^{-30}).
    \end{aligned}
   $$

   The same power expansion with coefficients $q_i$ gives $\operatorname{tr} C^\circ=2r+O(rmK^{-10})$.

3. **Matching the edges.**
   The lower left block of $C$ is $\sum_{i=0}^{t-1}q_{2i+1}U_{hx^i}$. Its adjoint is the upper right block. For $z=hx^j$ with $j=0$ or $j=t-1$, the two diagonal blocks of $J_zC$ are therefore

   $$
     \sum_{i=0}^{t-1}q_{2i+1}U_{x^{i-j}},\qquad
     \sum_{i=0}^{t-1}q_{2i+1}U_{hx^{j-i}h^{-1}} .
   $$

   In each block the exponent is zero modulo $t$ exactly for $i=j$, with coefficient $\alpha$. The remaining powers reduce to exponents from $1$ to $t-1$ and have compressed trace bounded by $rK^{-10}$ in absolute value. Thus

   $$
     \operatorname{tr}((J_zC)^\circ)=2r\alpha+O(rmK^{-10}).
   $$

   This holds also for $t=2$ or $z=1$. It uses regularity only on nonzero powers and their conjugates. Inserting $T_z^{-1}=(I-\alpha J_z)/(1-\alpha^2)$ with $(1-\alpha^2)^{-1}\ll m^3$ yields

   $$
      \operatorname{tr}((T_z^{-1}C)^\circ)
          =2r+O(rm^4K^{-10}).
   $$

   The difference $(T_z^{-1}C)^\circ-(T_z^{-1})^\circ C^\circ$ is the compression of $T_z^{-1}(I-P_2)CP_2$. Its trace is bounded in absolute value by

   $$
    \sqrt{2r}\,\|T_z^{-1}\|\,\|(I-P_2)CP_2\|_2
        \ll rm^4K^{-30}.
   $$

   Finally, replacing $(T_z^{-1})^\circ$ by $(T_z^\circ)^{-1}$ inside the trace costs at most $O(m^7K^{-30}\sqrt r)\|C^\circ\|_2=O(rm^8K^{-30})$. Thus

   $$
    \operatorname{tr}((T_z^\circ)^{-1} C^\circ)=2r+O(rK^{-6})
   $$

   since $m\le2K$.

4. **Relative entropies.**
   The determinant and trace estimates give both assertions for regular labels by [normal](1_Gaussian.md#14_orders/1_Gaussian::lem::normal). Without regularity, [spectrum](#14_orders/2_pair::lem::spectrum) bounds the trace of the inverse product by $O(rm^4)$ and each absolute log determinant by $O(r\log m)$. With the identity as reference the trace is at most $O(rm)$. This proves the bound for all labels. $\blacksquare$

---

<a id="14_orders/2_pair::prop::rotation"></a>`prop::rotation` << [as::lists](#14_orders/2_pair::as::lists), [as::compression](#14_orders/2_pair::as::compression), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Proposition (Information forced by a prescribed order).**
Under [lists](#14_orders/2_pair::as::lists) and [compression](#14_orders/2_pair::as::compression), for all sufficiently large indices one has

$$
             \mathsf I(H;Y)\ge c_0 F/t
$$

for an absolute $c_0>0$, uniformly for $2\le t\le K$.

**Proof.**

1. **Real data and regularity.**
   For complex data regard the representation as real orthogonal on the same space over the reals. Realification of a matrix doubles the real part of its trace and doubles its squared Hilbert–Schmidt norm. It preserves products, adjoints and positive order. Use the realified projection, of rank $2r$, and half the realified state. The new coefficients are real parts of the old ones. Thus all the assumptions remain valid. Continue with real data and use $r$ for the resulting rank.

   Let $Z_0$ be one list position. For each possible value $z$ choose a sign $e_z$ making $e_z\operatorname{tr}(P_0U_z)$ nonnegative, and write $D=\mathbb E_\Pi(e_{Z_0}U_{Z_0})$. Cauchy–Schwarz and $P_0\preceq CK^\tau r\rho$ give

   $$
    \begin{aligned}
    \frac1r\mathbb E_\Pi|\operatorname{tr}(P_0U_{Z_0})|
       &=\frac1r\operatorname{tr}(P_0D)
         \le r^{-1/2}\|DP_0\|_2\\
       &\le C^{1/2}K^{\tau/2}
          \sqrt{\operatorname{tr}(\rho D^*D)}
        \ll K^{\tau/2}\sqrt{e^{-F/4}+K^{-40-10\tau}}.
    \end{aligned}
   $$

   Indeed, expand the last trace with two independent prior labels. Their values at this position coincide with probability at most $e^{-F/4}$ by [lists](#14_orders/2_pair::as::lists). For distinct values the coefficient bound in [compression](#14_orders/2_pair::as::compression) applies. The resulting expectation is $O(K^{-20-9\tau/2})$ because $F\gg K^{12}$. Markov's inequality at $K^{-10}$ and the union bound over the $2(t-1)$ tested positions in [cycle](#14_orders/2_pair::def::cycle) give

   $$
     \beta=\Pr_\Pi(\Lambda\ \text{is irregular})\ll K^{-9-9\tau/2}.
   $$

2. **Conditionally independent Gaussian samples.**
   With $C_2$ from [spectrum](#14_orders/2_pair::lem::spectrum) choose an absolute $c_3>0$ such that $c_3C_2\le1/64$. Put

   $$
      n=\left\lfloor\frac{c_3 F}{r\log m}\right\rfloor.
   $$

   Since $r\log K=o(F)$, we have $n\to\infty$ and $c_3F/(2\log m)\le nr\le c_3F/\log m$ uniformly. Given $\Lambda=\lambda$, draw $n$ independent samples with the law $\gamma_\lambda$ of [costs](#14_orders/2_pair::lem::costs) and let $Z$ be their concatenation. Use the product law $\gamma_\lambda^{\otimes n}$ as the component law in [observation](1_Gaussian.md#14_orders/1_Gaussian::def::observation). Its covariance and the reference law are

   $$
       \Sigma_\lambda=I+B_\lambda,\qquad
       B_\lambda=(C_\lambda^\circ-I_{2r})^{\oplus n},\qquad
       \nu=\gamma^{\otimes n}.
   $$

   Let $\mu$ denote the law of $Z$. By [spectrum](#14_orders/2_pair::lem::spectrum),

   $$
     \|B_\lambda\|_2^2\ll nr m^2\ll F K^2,\qquad
     \operatorname{tr}(B_\lambda^2\Sigma_\lambda^{-1})
          \ll nr m^5\ll F K^5.
   $$

   Relative entropy adds over these product laws by adding log density ratios. For a regular label, [costs](#14_orders/2_pair::lem::costs) gives

   $$
     D(\gamma_\lambda^{\otimes n}\Vert\nu)
       =nr(b+O(K^{-6}))
       \le c_3 C_2 F+O(FK^{-6})\le F/32
   $$

   eventually. Apply [overlap](1_Gaussian.md#14_orders/1_Gaussian::lem::overlap) with the list of length $2(3t-2)$. For two conditionally independent labels drawn from the posterior given $Z$, the probability $p$ of any common list value satisfies

   $$
    p\ll K^{-9-9\tau/2}+K^2/F+e^{-F/40}+K^2e^{-F/8}
      \ll
        \begin{cases}
          K^{-9}&(\tau=0),\\
          K^{-10}&(\tau=2).
        \end{cases}
   $$

3. **Conditional means of the covariance blocks.**
   Let $R_\lambda$ denote any fixed one of the four blocks of $C_\lambda-I$. The power formulas in [costs](#14_orders/2_pair::lem::costs) express each such block as a linear combination of $U_z$ for list values $z$. The sum of the absolute values of its coefficients is at most $m$. Write $\bar R=\mathbb E(R_\Lambda\mid Z)$. Then

   $$
    \begin{aligned}
      \mathbb E\|P_0\bar R P_0\|_2^2
         &\le\mathbb E\operatorname{tr}(P_0\bar R^*\bar R)
          \le CK^\tau r\,\mathbb E\operatorname{tr}(\rho\bar R^*\bar R)\\
         &\ll K^\tau r m^2\big(K^{-40-10\tau}+p\big).
    \end{aligned}
   $$

   For the last bound, expand using two labels independent given $Z$. On disjoint lists every term uses a coefficient at a nonidentity difference $z^{-1}z'$ by exact multiplication. On overlapping lists bound all coefficients by one. These two bounds are averaged with the original observation law. Summing over the four blocks and using the $n$ identical blocks of the direct sum gives

   $$
     \mathbb E\|\mathbb E(B_\Lambda\mid Z)\|_2^2
       \ll nr K^\tau m^2\big(K^{-40-10\tau}+p\big)
       \ll F K^{-6}.
   $$

   The direct sum remains block diagonal after conditioning, even though the samples share their label. For $\tau=0$ the power of $K$ above is at most $2-9=-7$, and for $\tau=2$ it is at most $2+2-10=-6$. By [flow](1_Gaussian.md#14_orders/1_Gaussian::lem::flow) with $u$ there equal to $K^{-10}$,

   $$
      D(\mu\Vert\nu)\ll K^{-10} F K^5+F K^{-6}\log(2K^{10})
         \ll F K^{-5}.
   $$

4. **Combining the two edges.**
   The pair $(H,Y)$ determines $X=Y^{-1}H$, so the two reference laws $\xi_H^{\otimes n},\xi_Y^{\otimes n}$ of [costs](#14_orders/2_pair::lem::costs) can be used in [references](1_Gaussian.md#14_orders/1_Gaussian::lem::references). For regular labels the joint cost minus the two edge costs equals $nr(2b_1-b)+O(nrK^{-6})$. For irregular labels its deviation from the same main term is $O(nr K^4)$ by [costs](#14_orders/2_pair::lem::costs) and [spectrum](#14_orders/2_pair::lem::spectrum). Since $\beta K^4\ll K^{-5}$ and $nr\ll F$, averaging and subtracting the mixture cost gives

   $$
      \mathsf I(H;Y)\ge nr(2b_1-b)-O(F K^{-5})
         \ge \frac{c_3 F}{m}-O(F K^{-5}).
   $$

   Here the last bound is the gain in [spectrum](#14_orders/2_pair::lem::spectrum). Since $m=2t\le2K$, the stated estimate follows with $c_0=c_3/4$. $\blacksquare$

---

<a id="14_orders/2_pair::lem::extraction"></a>`lem::extraction` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Lemma (A common projection for the difference law).**
Let $K\to\infty$ through integers, $\tau\in\{0,2\}$, and let $(V_z)$ be increasing balls in a finite group $Q$. Let $U$ be an exact finite-dimensional orthogonal or unitary representation of $Q$. Suppose $E$ is an orthogonal projection of rank $d\ge1$ and $\sigma=E\sigma E$ is a state with $\log(2d\|\sigma\|)\ll K^{\tau/2}$. Assume

$$
 \begin{aligned}
  \|(I-E)U_z\sqrt\sigma\|_2&\ll K^{-1000}
                       &&(z\in V_{K^{300}}),\\
  |\operatorname{tr}(\sigma U_z)|&\ll K^{-40-10\tau}
                       &&(1\ne z\in V_{K^{300}}).
 \end{aligned}
$$

There are a state $\rho=E\rho E$ and a projection $P_0\preceq E$ of rank $1\le r\le d$ such that

$$
 \begin{aligned}
   P_0&\preceq C K^{\tau/2}r\rho,\\
   \|P_0U_z-U_zP_0\|_2&\ll K^{-30}\sqrt r
                       &&(z\in V_{K^2}),\\
   |\operatorname{tr}(\rho U_z)|&\ll K^{-40-10\tau}
                       &&(1\ne z\in V_{K^2}).
 \end{aligned}
$$

Here $C$ and the implied constants may depend on the fixed constants in the hypotheses.

**Proof.**

1. **Smoothing.**
   Apply [plateau](1_Gaussian.md#14_orders/1_Gaussian::lem::plateau) with $L=d\|\sigma\|\ge1$, $a=K^2$, $J=K^{250}$ and $\epsilon=C'K^{-1000}$ for a suitable fixed $C'>0$. Indeed $(2J+1)a\le K^{300}$ eventually. The resulting state $\rho$ has the specified coefficient bound and satisfies

   $$
      d\|\rho\|\le 2L,\qquad
      \|\sqrt\rho U_z-U_z\sqrt\rho\|_2^2
          \ll K^{1-250}+K^{-1000}(K+\log K)
          \ll K^{-249}
         \qquad(z\in V_{K^2}).
   $$

2. **Choosing one threshold.**
   The eigenvalues of $\rho$ below $1/(2d)$ have total mass at most $1/2$, since at most $d$ are positive. Partition $[1/(2d),2L/d]$ into intervals with successive endpoints doubling, truncating the last one. There are $O(\log(2L))=O(K^{\tau/2})$ intervals. Some $[v,2v]$ therefore carries mass $\gg K^{-\tau/2}$.

   In $[v/2,v]$ choose $\theta$ so that at most $O(K^{-70}/v)$ eigenvalues, counted with multiplicity, lie within $vK^{-70}$ of $\theta$. This follows by averaging, as every possible such eigenvalue is at least $v/3$ for large $K$. There are at most $3/v$ candidates and each is within the band for a fraction at most $4K^{-70}$ of the interval.

   Put $P_0=\mathbf 1_{[\theta,\infty)}(\rho)$, of rank $r$. It is supported on $E$. Since it includes the chosen interval, $2vr\gg K^{-\tau/2}$ and $r\ge1$. The spectral bound $P_0\preceq(2/v)\rho$ proves the asserted domination.

3. **Crossing the threshold.**
   In an eigenbasis of $\rho$, with eigenvalues $\lambda_i$, the squared commutator norm for $P_0$ is the sum of $|(U_z)_{ij}|^2$ over pairs on different sides of $\theta$, including $\theta$ on the upper side. Terms with a row or column in the band cost $O(K^{-70}/v)$ in total, since every row and column of a unitary has squared norm one. For other crossing pairs,

   $$
       |\sqrt{\lambda_i}-\sqrt{\lambda_j}|
          \ge\sqrt{\theta+vK^{-70}}-\sqrt{\theta-vK^{-70}}
          \gg\sqrt v\,K^{-70}.
   $$

   Comparing with the commutator of $\sqrt\rho$ gives, simultaneously for all $z\in V_{K^2}$,

   $$
    \begin{aligned}
     \|P_0U_z-U_zP_0\|_2^2
       &\ll v^{-1}\big(K^{-70}+K^{140}\|\sqrt\rho U_z-U_z\sqrt\rho\|_2^2\big)\\
       &\ll r K^{\tau/2}\big(K^{-70}+K^{-109}\big)\ll rK^{-60}.
    \end{aligned}
   $$

   This proves the assertion. $\blacksquare$

---

<a id="14_orders/2_pair::prop::pair"></a>`prop::pair` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Proposition (Order of a difference of two independent samples).**
Let $K\to\infty$ through integers and $(V_z)$ be increasing balls in finite groups $Q$. Suppose

$$
  F=h(V_1)\gg K^{12},\qquad
  h(V_{K^{300}})=F+o(F),\qquad
  \max_{1\ne x\in V_{K^{300}}}h(C_Q(x)\cap V_{K^{300}})=o(F).
$$

Let $U$ be an exact finite-dimensional orthogonal or unitary representation, $E$ an orthogonal projection of rank $d\ge1$ with $d\log K=o(F)$ and $\sigma=E\sigma E$ a state. Require

$$
     \|(I-E)U_z\sqrt\sigma\|_2\ll K^{-1000}
                         \qquad(z\in V_{K^{300}}).
$$

For some $\tau\in\{0,2\}$ require

$$
  \log(2d\|\sigma\|)\ll K^{\tau/2},\qquad
  |\operatorname{tr}(\sigma U_z)|\ll K^{-40-10\tau}
                    \qquad(1\ne z\in V_{K^{300}}).
$$

The density condition for $\tau=0$ is $d\|\sigma\|=O(1)$. For $\tau=2$ it follows already from $\log(2d)=O(K)$.

For independent uniform $A,B$ on $V_1$ there is an absolute $c>0$ such that eventually

$$
   p_t=\Pr(\operatorname{ord}(A^{-1}B)=t)\le \exp(-cF/t)
                       \qquad(2\le t\le K).
$$

**Proof.**

1. **The law conditional on the order.**
   Fix an integer $2\le t\le K$. If $p_t\le e^{-F/100}$ the conclusion holds for $c\le1/100$. Otherwise condition the product law on this order event. Under the conditional law put

   $$
        X=A^{-1}B,\qquad H=B,\qquad Y=HX^{-1}=A.
   $$

   Write $\Pi$ for the resulting law of $(X,H)$, $\pi$ for that of $(H,Y)$ and $\omega$ for the uniform law on $V_1$. Then

   $$
     -\log p_t=D(\pi\Vert\omega\otimes\omega)
         =\mathsf I(H;Y)+D(\pi_H\Vert\omega)+D(\pi_Y\Vert\omega).
   $$

   Indeed the density on the event is $1/p_t$. Splitting its logarithm at the product of the two conditional marginals gives the second equality using [observation](1_Gaussian.md#14_orders/1_Gaussian::def::observation). Thus $\mathsf I(H;Y)\le-\log p_t$ under this law.

2. **The point probabilities.**
   Check [lists](#14_orders/2_pair::as::lists) by first counting in the original product law, intersecting each event with the order event. For $1\le i<t$, a specified value $z$ of $X^i$ must be nonidentity. At each fixed $A$ the solutions $X=A^{-1}B$ to $X^i=z$ are distinct as $B$ varies, lie in $V_2$ and commute with $z$. The same reasoning for $(HXH^{-1})^i$ uses $HXH^{-1}=BA^{-1}$, also injective in $B$ at fixed $A$.

   The values $z$ of either power lie in $V_{2i}\subseteq V_{K^{300}}$. Hence the number of admissible $B$ for each fixed $A,z$ is at most $|C_Q(z)\cap V_{K^{300}}|\le e^{o(F)}$. The event has probability at most $e^{-F+o(F)}$.

   A specified value $z=HX^i$ with $0\le i<t$, together with $X$, determines $H=zX^{-i}$ and then both samples. There are at most $|V_2|\le e^{F+o(F)}$ possible $X$, giving the same probability bound after division by $|V_1|^2$. Inversion preserves these bounds. Dividing by $p_t>e^{-F/100}$ proves the required maximum mass $e^{-F/4}$ under $\Pi$, uniformly in the list positions and the choice of $t$.

3. **Projection and conclusion.**
   Every list value belongs to $V_{2K+2}$ by [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), so every difference $z^{-1}z'$ of any two list values belongs to $V_{4K+4}\subseteq V_{K^2}$ eventually. Use [extraction](#14_orders/2_pair::lem::extraction). Its projection has $r\log K\le d\log K=o(F)$ and its domination implies the one in [compression](#14_orders/2_pair::as::compression), since $K^{\tau/2}\le K^\tau$. The commutators and nonidentity coefficients have precisely the needed domains. Therefore [rotation](#14_orders/2_pair::prop::rotation) gives $-\log p_t\ge c_0 F/t$. Taking $c=\min(c_0,1/100)$ proves the assertion for the original unconditional probabilities. All estimates were independent of the choice of $t$ in the indicated range. $\blacksquare$
