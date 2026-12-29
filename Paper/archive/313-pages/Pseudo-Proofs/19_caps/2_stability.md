---
namespace: 19_caps/2_stability
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
---

# Stability of commutation on a large subset

---

<a id="19_caps/2_stability::lem::relative"></a>`lem::relative` << [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), [1_foundations/4_spectral::def::truncation](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::truncation), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Restriction for diagonal unitaries).**
On a space of dimension $n\ge1$ let $U_y$ be diagonal unitaries indexed by a nonempty finite set $Y_0$. Suppose $a>0$, $P>1$ and

$$
       W_g\to\infty,\qquad \log(2+n/a)\le 2W_g,\qquad
       \log\log(3+n)=o(W_g),\qquad W_g=o(\log P).
$$

Write

$$
       D(Y)=\{U_y^*U_{y'}:y,y'\in Y\},\qquad h(Y)=\log|Y|.
$$

Fix $\epsilon>0$. There is $Y\subseteq Y_0$ with $h(Y)\ge h(Y_0)-O_\epsilon(a W_g)$ such that the following implication holds. Let $Y'\subseteq Y$ have $h(Y')\ge h(Y)-a$. If a contraction $Z$ satisfies

$$
          \|Zu-uZ\|_2\le P^{-1}\sqrt n\qquad(u\in D(Y')),
$$

then $\|Zp-pZ\|_2\le\epsilon\sqrt n$ for every $p\in D(Y)^2$.

**Proof.**

Work in the Hilbert space of diagonal matrices, of dimension $r=n$. A distribution on diagonal unitaries $M$ gives a state $A=\mathbb E\widehat M\widehat M^*$ where $\widehat M=M/\sqrt n$ and the product is an outer product of vectors. Denote left and right multiplication by $x$ by $L_x,R_x$. For every such state and diagonal unitary $p$ the following quantity is independent of the distribution,

$$
       F_p=(R_p-I)^*(R_p-I),\qquad
       \operatorname{tr}(A F_p)=\|p-I\|_2^2/n .
$$

Indeed $\|M(p-I)\|_2=\|p-I\|_2$.

1. **Optimization over restrictions.** Write $\Phi_b$ for the truncated functional<sup>[truncation](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::truncation)</sup> with upper endpoint $b$ and lower endpoint $\min(b/4,1/r)$. If $B$ is a maximizer over a convex family of states and $A$ is feasible, the directional derivative at $B$ towards $A$ is nonpositive.

   Differentiating under the integral by the inverse matrix formula gives $\operatorname{tr}\phi'(B)(A-B)$ for this derivative. Thus by [truncation](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::truncation), for $Q=\mathbf1_{(b/2,\infty)}(B)$,

   $$
        \|A-QAQ-(B-QBQ)\|_1\le 2\sqrt{54(\Phi_b(B)-\Phi_b(A))}.
   $$

   Fix a small $\varepsilon>0$ in terms of $\epsilon$, and put

   $$
      \zeta=e^{-W_g},\qquad b=\zeta^{-8}/a,\qquad
      \theta=\zeta^{-4}/a,\qquad \alpha=\varepsilon^2/216.
   $$

   By the dimension hypothesis, $\Phi_b$ ranges from zero to at most $\log(4+br)\le C_1W_g$ for an absolute constant $C_1$. Let

   $$
         j_*=\lfloor C_1W_g/\alpha\rfloor+1,\qquad
         l_j=2^{j_*-j}\lceil\zeta^{-10}\rceil
                           \qquad(0\le j\le j_*).
   $$

   Maximize $\Phi_b$ over the states of words in $D(Y_j)^{l_j}$, which form a compact convex set. If there is a restriction $Y_{j+1}\subseteq Y_j$ of log loss at most $2a$ for which the maximum with length $l_{j+1}$ drops by more than $\alpha$, make that restriction. There are fewer than $j_*$ steps. At termination write $Y^\circ=Y_j$ and let $B$ be the final maximizer. Every feasible state $A$ within $\alpha$ of this maximum satisfies, with $B_0=B-QBQ$,

   $$
                      \|A-QAQ-B_0\|_1\le\varepsilon .
   $$

   In particular this holds for an optimizing state from any allowed restriction at the shorter length.

2. **Right averaging and one record.** Start with such a shorter optimizer for $Y^\circ$ itself. While there is $u\in D(Y^\circ)$ with $\|R_u A R_u^*-A\|_1>\zeta^4$, average $A$ with $R_u A R_u^*$. The functional $\Phi_b$ does not decrease by concavity. At upper endpoint $2$ the high projection in [truncation](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::truncation) is zero for every state.

   Applying that bound to the two states and their mean shows that $\Phi_2$ increases by at least a constant times $\zeta^8$. Its range is $O(\log(2r))$, so $O(\log(2r)\zeta^{-8})<l_{j+1}$ steps suffice. Each step adds at most one letter. Thus the resulting state $\rho$ is feasible at length $l_j$, satisfies the last trace norm estimate, and is within $\zeta^4$ of all its indicated right translates.

   Put $T_0=\psi(\rho)$ where $\psi(x)=\min(1,\sqrt{x/\theta})$. Then $\operatorname{tr}T_0^2\le1/\theta$ and

   $$
               \|(T_0R_u-R_uT_0)\sqrt\rho\|_2\le\zeta^2 .
   $$

   Indeed $\sqrt y|\psi(x)-\psi(y)|\le|\sqrt x-\sqrt y|$ for $x,y\ge0$. Squaring in the eigenbasis of $\rho$ and summing with weights $|(R_u)_{ij}|^2$ bounds the square by $\|\sqrt\rho-R_u\sqrt\rho R_u^*\|_2^2\le\|\rho-R_u\rho R_u^*\|_1$. For the last inequality, valid for all positive matrices $A,B$, put $H=\sqrt A-\sqrt B$ and use

   $$
          \|A-B\|_1\ge\operatorname{tr}(\operatorname{sign}(H)(A-B))
            =\operatorname{tr}|H|(\sqrt A+\sqrt B)\ge\operatorname{tr} H^2.
   $$

   The equality follows by expanding $A-B=\sqrt A H+H\sqrt B$ and the final inequality by evaluating diagonal entries in an eigenbasis of $H$.

   Take a distribution of $M$ realizing $\rho$. The contraction $J_0=\mathbb E L_M^*T_0^2 L_M$ is positive and $J_1=\mathbf1_{(\zeta^2,\infty)}(J_0)$ has rank at most $1/(\theta\zeta^2)=a\zeta^2$. Fix $y_*\in Y^\circ$ and write $u_y=U_{y_*}^*U_y$.

   Keep a largest class $Y$ in a $\zeta$-net record of $J_1u_y^*/\sqrt n$. Disjoint balls of radius $\zeta/2$ bound the log loss by $2a\zeta^2\log(1+2/\zeta)=o(a)$. This proves the size assertion, counting also the preceding restrictions. For $y,y'\in Y$ we have

   $$
          \mathbb E\|T_0(Mu_y^*-Mu_{y'}^*)\|_2^2/n\le 8\zeta^2
   $$

   by $J_0\le J_1+\zeta^2 I$. Move $T_0$ onto $M$ in each term using the commutator estimate and multiply on the right by $u_{y'}$. The root mean square of $\|(T_0M)(U_y^*U_{y'}-I)\|_2/\sqrt n$ is at most $\sqrt8\zeta+2\zeta^2$. Here $T_0M$ means the operator on matrix vectors applied to $M$. This bound doubles for products of two such differences by telescoping. Hence

   $$
                  \operatorname{tr}(T_0\rho T_0 F_p)=o(1)
                             \qquad(p\in D(Y)^2).
   $$

3. **Returning to the original truncation.** Put $H=Q\rho Q$. We have $\rho=H+B_0+E_0$ with $\|E_0\|_1\le\varepsilon$. Since $B_0\ge0$,

   $$
    \begin{aligned}
       \operatorname{tr}\big((I-T_0)H(I-T_0)\big)&\le 2\theta/b+\varepsilon,\\
       \operatorname{tr}(T_0HT_0 F_p)&\le o(1)+4\varepsilon .
    \end{aligned}
   $$

   For the first line compress to the image of $(I-T_0)Q$, of dimension at most $2/b$, and use $(I-T_0)\rho(I-T_0)\le\theta I$. For the second line use $\|F_p\|\le4$. Splitting $(R_p-I)\sqrt H$ through $T_0+(I-T_0)$ now gives $\operatorname{tr}HF_p=O(\varepsilon)+o(1)$ since $\theta/b=\zeta^4$.

   Let $A$ be any feasible state within $\alpha$ of the maximum at $Y^\circ,l_j$ and put $H_A=QAQ$. The distribution-independent identity for $\operatorname{tr}AF_p$ and the common approximation outside $Q$ give

   $$
           \operatorname{tr}(H_A F_p)=O(\varepsilon)+o(1),\qquad
           \|R_pH_A R_p^*-H_A\|_1=O(\sqrt\varepsilon)+o(1).
   $$

   The second estimate uses the two-factor Hilbert–Schmidt bound for the trace norm after subtracting the products through $\sqrt{H_A}$. When $A_p=R_pAR_p^*$ is feasible as well, it has the same entropy. Thus

   $$
           H_{A_p}=H_A+Q R_pB_0 R_p^*Q+E_1,\qquad
                   \|E_1\|_1=O(\sqrt\varepsilon)+o(1).
   $$

   The two $H$ terms have traces within $2\varepsilon$ by the common approximation. The middle term is positive, so its trace norm is $O(\sqrt\varepsilon)+o(1)$. Using the common approximation again gives $\|A_p-A\|_1=O(\sqrt\varepsilon)+o(1)$.

   For $Y'$ in the statement take $A$ maximizing at $Y',l_{j+1}$. This restriction from $Y^\circ$ costs at most $2a$, and $l_{j+1}+2\le l_j$, so both $A,A_p$ satisfy the required conditions. Fix a law on $D(Y')^{l_{j+1}}$ realizing $A$. Every $M$ in its support satisfies $\|ZM-MZ\|_2/\sqrt n\le l_{j+1}P^{-1}=o(1)$. The map $M\mapsto(ZM-MZ)/2$ from the matrix space to all matrices is a contraction. Applying its squared norm as a trace test on $A_p$ yields

   $$
    \|Zp-pZ\|_2^2/n
      =\mathbb E\|ZMp-MpZ\|_2^2/n+o(1)
      \le O(\sqrt\varepsilon)+o(1).
   $$

   Choosing $\varepsilon$ sufficiently small proves the implication. $\blacksquare$
