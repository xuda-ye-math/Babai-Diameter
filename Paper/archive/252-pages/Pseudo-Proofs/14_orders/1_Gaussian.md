---
namespace: 14_orders/1_Gaussian
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../13_charges/1_channels.md
---

# Gaussian observations and entropy of states

Two entropy estimates will be useful. For a Gaussian observation carrying a finite label, the conditional mean of its covariance controls the entropy of the mixture. For a state in an exact representation, averaging conjugates over an increasing sequence of balls gives almost invariance of the square root.

---

<a id="14_orders/1_Gaussian::def::observation"></a>`def::observation` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Definition (Labels and likelihoods).**
For probability measures $P,Q$ with $P$ absolutely continuous with respect to $Q$, write $p=dP/dQ$ and use

$$
    D(P\Vert Q)=\int p\log p\,dQ
$$

for relative entropy. It is nonnegative and convex in $P$ by convexity of $u\log u$ with the value zero at $u=0$.

Let $\Lambda$ be a finite label with prior $\Pi$. Only labels $\lambda$ of positive mass need be considered. Given $\Lambda=\lambda$, the observation $Z$ has law $\gamma_\lambda=N(0,\Sigma_\lambda)$ on a common real Euclidean space, with $\Sigma_\lambda$ positive definite. Its density with respect to Lebesgue measure in dimension $n$ is

$$
   (2\pi)^{-n/2}(\det\Sigma_\lambda)^{-1/2}\exp\left(-\tfrac12 z^\top\Sigma_\lambda^{-1}z\right).
$$

Put

$$
 \begin{aligned}
    B_\lambda&=\Sigma_\lambda-I,\qquad
    \nu=N(0,I),\qquad \mu=\sum_\lambda\Pi(\lambda)\gamma_\lambda,\\
    L_\lambda&=d\gamma_\lambda/d\nu,\qquad
    L=d\mu/d\nu,\qquad
    q_z(\lambda)=\Pi(\lambda)L_\lambda(z)/L(z).
 \end{aligned}
$$

Here $q_z$ is the posterior law of $\Lambda$ given $Z=z$. For finite variables $A,B$ determined by $\Lambda$, the conditional entropy $\mathsf H(A\mid Z)$ is the integral of the posterior entropies, in the notation of [information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information). Put $\mathsf I(A;Z)=\mathsf H(A)-\mathsf H(A\mid Z)$ and $\mathsf I(A;Z\mid B)=\mathsf H(A\mid B)-\mathsf H(A\mid B,Z)$. In $\mathsf I(A;B\mid Z)$ average the mutual information of the finite variables under the posterior law.

---

<a id="14_orders/1_Gaussian::lem::references"></a>`lem::references` << [def::observation](#14_orders/1_Gaussian::def::observation), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Two reference laws).**
Suppose the pair of finite variables $(H,Y)$ determines $\Lambda$ and is determined by it. Let $\xi_h,\zeta_y$ be any centered Gaussian laws with positive definite covariances on the observation space, depending on the indicated values only. Then

$$
 \mathsf I(H;Y)\ge
 \mathbb E\left[
    D(\gamma_\Lambda\Vert\nu)
    -D(\gamma_\Lambda\Vert\xi_H)
    -D(\gamma_\Lambda\Vert\zeta_Y)
 \right]-D(\mu\Vert\nu).
$$

**Proof.**
For any fixed Gaussian reference $\xi$ of this kind,

$$
 \mathbb E D(\gamma_\Lambda\Vert\xi)
    =\mathsf I(\Lambda;Z)+D(\mu\Vert\xi).
$$

In fact the logarithm of $d\gamma_\lambda/d\xi$ splits as the logarithm of $q_Z(\lambda)/\Pi(\lambda)$ and that of $d\mu/d\xi$. Their joint expectations give the two terms on the right by [observation](#14_orders/1_Gaussian::def::observation). The logarithms of the Gaussian and mixture densities are bounded in absolute value by a quadratic polynomial in $\|Z\|$ for each finite instance, by upper bounds for every component and a lower bound from any one positive component.

Use this identity with $\nu$ for the pair $(H,Y)$, with $\xi_h$ for $Y$ given $H=h$, and with $\zeta_y$ for $H$ given $Y=y$. Nonnegativity of the conditional mixture costs gives

$$
 \mathsf I(Y;Z\mid H)\le \mathbb E D(\gamma_\Lambda\Vert\xi_H),
 \qquad
 \mathsf I(H;Z\mid Y)\le \mathbb E D(\gamma_\Lambda\Vert\zeta_Y).
$$

The entropy chain rule, obtained by factoring the joint probabilities and also valid inside each posterior, gives

$$
 \mathsf I((H,Y);Z)-\mathsf I(Y;Z\mid H)-\mathsf I(H;Z\mid Y)
   =\mathsf I(H;Y)-\mathsf I(H;Y\mid Z).
$$

The last conditional information is nonnegative because for each observation it is the relative entropy of the joint posterior with respect to the product of its two marginals. Combining these formulas proves the bound. $\blacksquare$

---

<a id="14_orders/1_Gaussian::lem::normal"></a>`lem::normal` << [def::observation](#14_orders/1_Gaussian::def::observation), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Gaussian costs and fluctuations).**
For positive definite real symmetric matrices $S,T$ of size $n$,

$$
    2D(N(0,S)\Vert N(0,T))
      =\operatorname{tr}(T^{-1}S)-n+\log\det T-\log\det S.
$$

Under the law $\gamma_\lambda$ the variance of $\log L_\lambda(Z)$ is $\|B_\lambda\|_2^2/2$.

**Proof.**
The logarithm of the density ratio at $z$ is

$$
 \tfrac12\left(\log\det T-\log\det S
                 +z^\top(T^{-1}-S^{-1})z\right).
$$

With $z=S^{1/2}N$ for standard normal $N$, the quadratic form inside the parentheses has expectation $\operatorname{tr}(T^{-1}S)-n$. When $S=\Sigma_\lambda$ and $T=I$, this form is $N^\top B_\lambda N$. Diagonalizing $B_\lambda$ preserves the standard normal law. In the resulting coordinates the independent squares have variance two, since the fourth moment of each coordinate is three by integration by parts. Thus the variance after the factor $1/2$ is $\tfrac12\operatorname{tr}(B_\lambda^2)$. $\blacksquare$

---

<a id="14_orders/1_Gaussian::lem::overlap"></a>`lem::overlap` << [def::observation](#14_orders/1_Gaussian::def::observation), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Two lists drawn from the posterior).**
Attach to each label a list of $M$ values from a fixed finite set. Under $\Pi$ each position has maximum point probability at most $e^{-F/4}$, with $F>0$. Suppose $\|B_\lambda\|_2^2\le V$ for every label, and

$$
 D(\gamma_\lambda\Vert\nu)\le F/32
$$

outside a set of prior mass at most $\beta$. Draw $Z$ from $\mu$ and, given $Z$, draw two independent labels from $q_Z$. The unconditional probability that their lists share any value is at most

$$
    \beta+C V/F^2+e^{-F/40}+M^2 e^{-F/8}
$$

for an absolute constant $C$.

**Proof.**
For fixed $z$ let $\mathcal B_z$ consist of the exceptional labels and those with $\log L_\lambda(z)>F/12$. By [normal](#14_orders/1_Gaussian::lem::normal) and Chebyshev's inequality,

$$
 \mathbb E_\mu q_Z(\mathcal B_Z)
    =\Pr(\Lambda\in\mathcal B_Z)
    \le\beta+\frac{V/2}{(F/12-F/32)^2}.
$$

Also $\mu\{L<e^{-F/40}\}\le e^{-F/40}$ by integrating $L$ against $\nu$. For all remaining $z$ each label outside $\mathcal B_z$ has posterior probability at most $e^{F/12+F/40}\Pi(\lambda)\le e^{F/8}\Pi(\lambda)$.

For any fixed first label $\lambda_1$, the set $\mathcal I(\lambda_1)$ of labels sharing a list value with it has prior mass at most $M^2e^{-F/4}$ by the union bound. Hence, whenever $L(z)\ge e^{-F/40}$,

$$
 q_z(\mathcal I(\lambda_1))
   \le q_z(\mathcal B_z)+e^{F/8}\Pi(\mathcal I(\lambda_1))
   \le q_z(\mathcal B_z)+M^2e^{-F/8}.
$$

This leaves the original posterior normalized as in [observation](#14_orders/1_Gaussian::def::observation). Average first over $\lambda_1$ with that posterior and then over $z$ with law $\mu$, charging the small values of $L$ by their probability. $\blacksquare$

---

<a id="14_orders/1_Gaussian::lem::flow"></a>`lem::flow` << [def::observation](#14_orders/1_Gaussian::def::observation), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Entropy under Gaussian smoothing).**
In the setting of [observation](#14_orders/1_Gaussian::def::observation) put

$$
    \mathcal F=\mathbb E\operatorname{tr}(B_\Lambda^2\Sigma_\Lambda^{-1}),
    \qquad
    \mathcal S^2=\mathbb E\|\mathbb E(B_\Lambda\mid Z)\|_2^2.
$$

For $0<u<1$ one has

$$
 D(\mu\Vert\nu)\le u\mathcal F+C\mathcal S^2\log(2/u)
$$

with an absolute constant $C$, independent of the dimension.

**Proof.**

1. **Two integration identities.**
   Set $T(Z)=\mathbb E(\Sigma_\Lambda\mid Z)$ and $s_0(z)=\nabla\log L(z)$. Differentiating the finite sum defining $L$ gives

   $$
   s_0(Z)=\mathbb E\big((I-\Sigma_\Lambda^{-1})Z\mid Z\big).
   $$

   Since the mean squared norm of $(I-\Sigma_\lambda^{-1})Z$ under $\gamma_\lambda$ is $\operatorname{tr}(B_\lambda^2\Sigma_\lambda^{-1})$, Jensen gives $\mathbb E\|s_0(Z)\|^2\le\mathcal F$. For any smooth compactly supported vector field $\phi$, write $(\nabla\phi)_{ij}=\partial_j\phi_i$. Integration by parts in the mixture density and in its individual Gaussian densities gives, respectively,

   $$
   \begin{aligned}
    \mathbb E\langle s_0(Z),\phi(Z)\rangle
       &=\mathbb E\left[\langle Z,\phi(Z)\rangle-\operatorname{div}\phi(Z)\right],\\
    \mathbb E\langle Z,\phi(Z)\rangle
       &=\mathbb E\langle T(Z),\nabla\phi(Z)\rangle_2.
   \end{aligned}
   $$

   Indeed the Lebesgue density of the mixture has logarithmic gradient $s_0(z)-z$, and for each component that gradient is $-\Sigma_\lambda^{-1}z$.

2. **Bounds along the flow.**
   For $t>0$ let $a=e^{-t}$, $b=\sqrt{1-a^2}$ and $Z_t=aZ+bN$ with $N$ an independent standard normal. Denote its density relative to $\nu$ by $L_t$ and put $s_t=\nabla\log L_t$. Applying the first integration identity to $Z_t$ and integrating the $N$ term by parts gives

   $$
    \mathbb E\langle s_t(Z_t),\phi(Z_t)\rangle
      =a\mathbb E\langle Z,\phi(Z_t)\rangle-a^2\mathbb E\operatorname{div}\phi(Z_t).
   $$

   Apply the first identity to $Z$ with test field $z\mapsto\phi(az+bN)$ for fixed $N$. The right side becomes $a\mathbb E\langle s_0(Z),\phi(Z_t)\rangle$. Applying the second identity to $Z$ instead gives

   $$
       a^2\mathbb E\langle T(Z)-I,\nabla\phi(Z_t)\rangle_2
          =\frac{a^2}{b}\mathbb E\langle (T(Z)-I)N,\phi(Z_t)\rangle,
   $$

   by another integration by parts in $N$ with $Z$ fixed. Since this holds for all such fields, testing each coordinate identifies the conditional expectations

   $$
    s_t(Z_t)=a\mathbb E(s_0(Z)\mid Z_t)
       =\frac{a^2}{b}\mathbb E((T(Z)-I)N\mid Z_t).
   $$

   Independence gives $\mathbb E(\|(T(Z)-I)N\|^2\mid Z)=\|T(Z)-I\|_2^2$. Thus the relative Fisher information satisfies

   $$
     \mathcal F_t=\mathbb E\|s_t(Z_t)\|^2
       \le\min\{a^2\mathcal F,\ a^4\mathcal S^2/(1-a^2)\}.
   $$

3. **Entropy dissipation.**
   Each component at time $t$ has covariance $A=I+e^{-2t}B_\lambda$ and $A'=-2(A-I)$. Its density ratio is

   $$
        l(z)=(\det A)^{-1/2}\exp\left(\tfrac12 z^\top(I-A^{-1})z\right).
   $$

   With $G=I-A^{-1}$ we have $G'=A^{-1}A'A^{-1}=2(G^2-G)$. Since $A$ is diagonal in a fixed eigenbasis of $B_\lambda$, $(\log\det A)'=\operatorname{tr}(A^{-1}A')=-2\operatorname{tr}G$. Consequently

   $$
   \partial_t\log l
      =\operatorname{tr}G+z^\top(G^2-G)z,\qquad
   \nabla l=lGz,\qquad
   \Delta l=l(\operatorname{tr}G+z^\top G^2z).
   $$

   Summing over the components yields $\partial_t L_t=\Delta L_t-z\cdot\nabla L_t$. Integration by parts against $\nu$ now gives

   $$
    \frac{d}{dt}\int L_t\log L_t\,d\nu
       =\int (1+\log L_t)(\Delta L_t-z\cdot\nabla L_t)\,d\nu
       =-\int\frac{\|\nabla L_t\|^2}{L_t}\,d\nu
       =-\mathcal F_t.
   $$

   For each fixed finite mixture all covariance eigenvalues stay in a compact subinterval of $(0,\infty)$ for $t\ge0$. The absolute value of $\log L_t$ grows at most quadratically and the logarithmic gradient at most linearly, the latter by the posterior formula from the first step. Each density ratio and its derivatives used here, after multiplication by the standard Gaussian density, are bounded by a polynomial times a decaying Gaussian. These bounds justify differentiation under the integral and integration by parts by truncating to large balls. They also give continuity at $t=0$.

   As $t\to\infty$ each component entropy relative to $\nu$ tends to zero by [normal](#14_orders/1_Gaussian::lem::normal). Convexity gives the same conclusion for the mixture. Hence $D(\mu\Vert\nu)=\int_0^\infty\mathcal F_t\,dt$. Integrate the first bound up to $u$ and the second beyond $u$. On $[u,1]$ the factor $a^4/(1-a^2)$ is $O(1/t)$ and on $[1,\infty)$ it is $O(e^{-4t})$. This proves the stated inequality. $\blacksquare$

---

<a id="14_orders/1_Gaussian::lem::plateau"></a>`lem::plateau` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (A common state from an entropy plateau).**
Let $(V_z)$ be increasing balls in a finite group with an exact orthogonal or unitary representation $U$. Let $E$ be an orthogonal projection of rank $d\ge1$ and let $\sigma=E\sigma E$ be a state with $d\|\sigma\|\le L$. For $a>0$, an integer $J\ge1$, $0<\epsilon<1/16$ and $\delta\ge0$ assume

$$
 \begin{aligned}
   \|(I-E)U_g\sqrt\sigma\|_2&\le\epsilon
             &&(g\in V_{Ja}),\\
   |\operatorname{tr}(\sigma U_z)|&\le\delta
             &&(1\ne z\in V_{(2J+1)a}).
 \end{aligned}
$$

There exists a state $\rho=E\rho E$ with $d\|\rho\|\le2L$ satisfying

$$
 \begin{aligned}
  |\operatorname{tr}(\rho U_x)|&\le\delta+4\epsilon
                       &&(1\ne x\in V_a),\\
  \|\sqrt\rho U_x-U_x\sqrt\rho\|_2^2
     &\ll\frac{\log L}{J}+\epsilon\log(2L/\epsilon)
                       &&(x\in V_a).
 \end{aligned}
$$

**Proof.**

1. **Normalized compressions.**
   Real symmetric matrices may be treated on the complexified space, preserving their spectra and all matrix norms. For $g\in V_{Ja}$ put $A_g=U_g\sqrt\sigma$, $B_g=EA_g/\|EA_g\|_2$ and $\sigma_g=B_g B_g^*$. We have $\|EA_g\|_2^2\ge1-\epsilon^2$ and $\|B_g-A_g\|_2\le2\epsilon$ by projection and normalization.

   The trace norm bound $\|AB^*\|_1\le\|A\|_2\|B\|_2$ follows by testing against contractions and applying Cauchy–Schwarz, using the norm duality in [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement). Expanding the difference of the two products gives

   $$
    \|\sigma_g-U_g\sigma U_g^*\|_1
       \le(\|B_g\|_2+\|A_g\|_2)\|B_g-A_g\|_2\le4\epsilon,\qquad
    \|\sigma_g\|\le\|\sigma\|/(1-\epsilon^2)\le 2L/d .
   $$

   For $1\ne x\in V_a$ one has $1\ne g^{-1}xg\in V_{(2J+1)a}$ by [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls). As $U_g^*U_xU_g=U_{g^{-1}xg}$, trace norm duality gives

   $$
      |\operatorname{tr}(\sigma_g U_x)|
       \le |\operatorname{tr}(\sigma U_{g^{-1}xg})|+4\epsilon\le\delta+4\epsilon .
   $$

   The same bound holds for all convex combinations.

2. **Adjacent entropy maxima.**
   Let $\mathcal H_0=\{\sigma\}$ and for $1\le i\le J$ let $\mathcal H_i$ be the convex hull of the $\sigma_g$ with $g\in V_{ia}$. Since $\sigma_1=\sigma$, these are nested compact sets. Let $s_i$ be the maximum of the continuous spectral entropy on $\mathcal H_i$. Every state there is supported on $E$, so its entropy is at most $\log d$ by comparison of its spectrum with the uniform law. On the other hand

   $$
        s_0=S(\sigma)\ge-\log\|\sigma\|\ge\log d-\log L.
   $$

   Choose $0\le i<J$ with $s_{i+1}-s_i\le(\log L)/J$, and fix a maximizing state $\rho$ at index $i$ together with one convex representation. At index zero use the single term $g=1$.

3. **Common control of translations.**
   Given any $x\in V_a$, change $g$ to $xg$ in that representation with the same weights. This gives a state $\rho_x\in\mathcal H_{i+1}$. The two trace norm bounds for each pair $g,xg$ give $\|\rho_x-U_x\rho U_x^*\|_1\le8\epsilon$. Thus

   $$
      M_x=\tfrac12(\rho+U_x\rho U_x^*),\qquad
      M'_x=\tfrac12(\rho+\rho_x)\in\mathcal H_{i+1}
   $$

   have trace norm distance at most $4\epsilon$. Their combined support lies in $\operatorname{im}E+U_x\operatorname{im}E$ of dimension at most $2d$, and both norms are at most $2L/d$. The entropy estimate in [continuity](../13_charges/1_channels.md#13_charges/1_channels::lem::continuity) with these parameters gives

   $$
        S(M_x)\le S(M'_x)+O(\epsilon\log(2L/\epsilon))
                 \le s_{i+1}+O(\epsilon\log(2L/\epsilon)).
   $$

   Since $S(U_x\rho U_x^*)=s_i$ and $\sqrt{U_x\rho U_x^*}=U_x\sqrt\rho U_x^*$, the midpoint inequality in [square_roots](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::square_roots) yields

   $$
     \|\sqrt\rho U_x-U_x\sqrt\rho\|_2^2
       \le4(S(M_x)-s_i)
       \ll\frac{\log L}{J}+\epsilon\log(2L/\epsilon).
   $$

   The maximizing state and its convex representation are common to all $x$. $\blacksquare$
