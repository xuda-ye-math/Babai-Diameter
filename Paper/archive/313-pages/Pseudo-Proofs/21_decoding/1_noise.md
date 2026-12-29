---
namespace: 21_decoding/1_noise
imports:
  - ../20_measurements/1_translates.md
  - ../20_measurements/2_design.md
  - ../20_measurements/5_phase_samples.md
---

# One step of the matrix product

Use the parameters, restrictions and omitted blocks in [parameters](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::parameters) and [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare). We first give an estimate for an arbitrary positive semidefinite operator on the matrix vector space. It will apply after conditioning on previous discrete records.

---

<a id="21_decoding/1_noise::def::step"></a>`def::step` << [20_measurements/5_phase_samples::def::parameters](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::parameters), [20_measurements/2_design::def::geometry](../20_measurements/2_design.md#20_measurements/2_design::def::geometry)

**Definition (One independent step).**
Let $D$ be any unitary label difference from $\mathcal A_1$, and let $\xi$ be the independent phase product. Take $G$ as in [sampling](../20_measurements/1_translates.md#20_measurements/1_translates::lem::sampling) for the final law. Let $Z$ have independent centered circular complex Gaussian entries of variance $\sigma_n^2=e^{4W}$ within each remaining square block $P_a\times P_a$ and be zero elsewhere. The real and imaginary parts have variance $\sigma_n^2/2$ each. Take $G,\xi,Z$ mutually independent. Define

$$
 \begin{aligned}
   A&=G D\xi G^*,\qquad M_G=G V'(V')^*G^*/B_*,\\
   H_1&=G V'D\xi(V')^* G^*/B_*,
       \qquad N_1=G V'Z(V')^*G^*/B_* .
 \end{aligned}
$$

The matrix $H_1$ is a contraction and $M_G$ is a positive contraction. The noisy observation consists of the retained diagonal blocks of $D\xi+Z$. Together with $G$ it determines $H_1+N_1$.

For any fixed matrix $L$ of norm at most $\tau^{-1}$ use the linear maps on $\mathscr H$

$$
     \mathscr D(Y)=H_1^* L Y A,\qquad
                      \mathscr N(Y)=N_1^* L Y A .
$$

---

<a id="21_decoding/1_noise::lem::means"></a>`lem::means` << [def::step](#21_decoding/1_noise::def::step)

**Lemma (The signal and its mean).**
We have

$$
 \|H_1^*-A^*M_G\|_2+\|[A,M_G]_{\rm add}\|_2
                         \le e^{-\mathcal L_{1.65}}\sqrt d .
$$

For $Q_M=\mathbb E M_G$ the decomposition of $M_G-Q_M$ from [stopping](../20_measurements/2_design.md#20_measurements/2_design::lem::stopping) holds with the enlarged remainder bound. For any fixed contraction $J$ the conditional covariance of $H_1^* J A$ for fixed $G,D$ has norm at most $e^{O(W)}$, uniformly in $J$, independently of $C_\alpha$.

**Proof.**
The first inequality follows by moving $D,\xi$ and their inverses across $V'$ and $(V')^*$, using [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare) and $\|V'\|\le D_*$. The cost of omission there is at most $\tau^8 d$ in rank, so [stopping](../20_measurements/2_design.md#20_measurements/2_design::lem::stopping) applies. For the covariance write

$$
   H_1^* J A
       =B_*^{-1}G V'\xi^*
          \big(D^*(V')^*G^*JGD\big)\xi G^* .
$$

The two factors with $V'$ can each be divided by $D_*$ to give contractions. Apply the covariance bound from [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare) to the middle conjugation and use that multiplication on either side by contractions contracts Hilbert–Schmidt norm. $\blacksquare$

---

<a id="21_decoding/1_noise::lem::rearrange"></a>`lem::rearrange` << [20_measurements/2_design::def::geometry](../20_measurements/2_design.md#20_measurements/2_design::def::geometry)

**Lemma (Rearranging the second moment).**
Let $T_0=\sum_j|Y_j\rangle\langle Y_j|\ge0$ on $\mathscr H$. Define

$$
                \Phi_{T_0}(Z_0)=\sum_jY_j^* Z_0Y_j .
$$

Then $\Phi_{T_0}$ is determined by $T_0$, with $\|\Phi_{T_0}\|_2=\|T_0\|_2$ and $\|\Phi_{T_0}\|\le\mathfrak b(T_0)$. Replacing $Y_j$ by $LY_j$ gives $\widetilde T_0$ with

$$
      \|\widetilde T_0\|_2\le\|L\|^2\|T_0\|_2,\qquad
          \mathfrak b(\widetilde T_0)\le\|L\|^2\mathfrak b(T_0).
$$

The same bounds hold for multiplication on the right.

**Proof.**
The entry of $\Phi_{T_0}$ from $(i,l)$ to $(u,v)$ is $\sum_j\overline{(Y_j)_{iu}}(Y_j)_{lv}$, the $(lv,iu)$ entry of $T_0$. This gives the Hilbert–Schmidt equality. The two partial traces are $\sum_jY_jY_j^*$ and the conjugate of $\sum_jY_j^*Y_j$. By Cauchy–Schwarz,

$$
       |\operatorname{tr}(X^*\Phi_{T_0}(Z_0))|
                  \le\Big(\sum_j\|Y_j X\|_2^2\Big)^{1/2}
                         \Big(\sum_j\|Z_0 Y_j\|_2^2\Big)^{1/2}
                  \le\mathfrak b(T_0)\|X\|_2\|Z_0\|_2.
$$

The last estimates follow from the same partial trace formulas and conjugation of $T_0$ by $L\otimes I$ or $I\otimes\bar L^*$. $\blacksquare$

---

<a id="21_decoding/1_noise::lem::propagation"></a>`lem::propagation` << [def::step](#21_decoding/1_noise::def::step)

**Lemma (Averaging the transported covariance).**
For any fixed $C_1>0$ one may take $C_\theta$ sufficiently large, then $C_\alpha$ sufficiently large, so that for every fixed $T_0\ge0$ and $L,D$ as in one step,

$$
 \mathbb E_G\left\|\mathbb E_{\xi,Z}
        (\mathscr D T_0\mathscr D^*+\mathscr N T_0\mathscr N^*)\right\|_2^2
 \le e^{-C_1 W}\|T_0\|_2^2+
                   e^{O(W)} m_* \mathfrak b(T_0)^2 ,
       \qquad m_*=d e^{-C_\alpha\mathcal H/2}.
$$

The constant in the last $O(W)$ is independent of $C_\theta,C_\alpha$.

**Proof.**

Write $T_0=\sum_j|Y_j\rangle\langle Y_j|$ and use $\widetilde T_0$ of [rearrange](#21_decoding/1_noise::lem::rearrange). Put $\theta=e^{-C_\theta W}$. For either $\mathcal B=\mathcal E,\mathcal J$ let $R_G=\widehat G\,\mathcal B(V')\,\widehat G^*$. For any fixed linear map $L_1$ on $\mathscr H$ we have

$$
       \mathbb E_G\operatorname{Tr}(L_1^*L_1 R_G)
          \le2\theta\|L_1\|_2^2+e^{O(W)}m_*\|L_1\|^2
$$

by [tail](../20_measurements/2_design.md#20_measurements/2_design::lem::tail), also after the omission of blocks. All factors implicit in $e^{O(W)}$ below are independent of $C_\theta,C_\alpha$.

1. **Noise.** Hold $G,\xi$ fixed. After averaging in $Z$ the rearranged map associated with $\mathscr N T_0\mathscr N^*$ is

   $$
        Z_0\longmapsto \frac{\sigma_n^2}{B_*^2}
                A^*\Phi_{\widetilde T_0}\big(
                         \widehat G\,\mathcal E(V')\,\widehat G^*(Z_0)\big) A .
   $$

   Indeed for any matrix $X_0$ the expectation of $Z X_0 Z^*$ is $\sigma_n^2\sum_a\operatorname{tr}(P_a X_0)P_a$ on retained blocks by independence of entries. Inserting $V'$ on the two sides gives precisely the displayed operator.

   Its squared Hilbert–Schmidt norm is $(\sigma_n^4/B_*^4)\operatorname{Tr}(\Phi_{\widetilde T_0}^*\Phi_{\widetilde T_0}R_G^2)$ using $\mathcal B=\mathcal E$. We have $R_G^2\le e^{O(W)} R_G$ by [convex](../20_measurements/2_design.md#20_measurements/2_design::lem::convex). Jensen's inequality in $\xi$, the preceding trace bound and [rearrange](#21_decoding/1_noise::lem::rearrange) now give

   $$
         \mathbb E_G\|\mathbb E_{\xi,Z}\mathscr N T_0\mathscr N^*\|_2^2
               \le e^{O(W)}\big(\theta\|T_0\|_2^2+m_*\mathfrak b(T_0)^2\big).
   $$

2. **The part without noise.** Set

   $$
     Y'_j=D^*(V')^*G^*L Y_j GD,\qquad
        T'=\sum_j|Y'_j\rangle\langle Y'_j|=U\widetilde T_0 U^*,\qquad
        U=(D^*(V')^*G^*)\otimes\overline{D^*G^*}.
   $$

   Then $\mathscr D(Y_j)=B_*^{-1} G V'\xi^*Y'_j\xi G^*$. As $D$ preserves all the blocks, $T'$ is supported in the retained active rows. Average first in $\xi$ using [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare). The outer multiplications including $B_*^{-1}$ are contractions. It follows that the squared norm after averaging is bounded by

   $$
      e^{-30K+O(W)}\|T_0\|_2^2+
             e^{O(W)}\left(\|\mathcal P_{\mathcal R}' T'\|_2^2+
                                       \sum_i\|T'_{ii}\|_2^2\right).
   $$

   We used [rearrange](#21_decoding/1_noise::lem::rearrange) and $\|L\|\le\tau^{-1}$ for the first term. Since $D$ preserves each of the two families,

   $$
             U^*\mathcal P_{\mathcal R}'U
                    =\widehat G\,\mathcal J(V')\,\widehat G^*.
   $$

   Thus the rectangle term is at most $\|U\|^2\operatorname{Tr}(\widetilde T_0^2 R_G)$ with $\mathcal B=\mathcal J$. Apply the trace bound with $L_1=\widetilde T_0$.

   For a row $i$ in $P_a$ the compression $T'_{ii}$ has the same norm and Hilbert–Schmidt norm as

   $$
         \Phi_{\widetilde T_0}
               (G V'D e_i e_i^*D^*(V')^*G^*)
   $$

   by conjugation and transposition. The argument is positive and bounded by $G D_a(V')G^*$. The map $\Phi_{\widetilde T_0}$ preserves positive matrices and Hilbert–Schmidt norm is nondecreasing in positive order. Therefore

   $$
        \sum_i\|T'_{ii}\|_2^2\le
              r_b\operatorname{Tr}(\Phi_{\widetilde T_0}^*
                     \Phi_{\widetilde T_0}R_G)
                         \qquad(\mathcal B=\mathcal E).
   $$

   This uses the identity between a sum of squares over the blocks and the trace against their outer products. Apply the trace bound again. Averaging over $G$ and adding the previous estimates costs a further factor two in squared norms. Now choose $C_\theta$ to absorb all multiples of $\theta$ and then $C_\alpha$ to give [tail](../20_measurements/2_design.md#20_measurements/2_design::lem::tail). Since $W=o(K)$, the term with $e^{-30K}$ is also absorbed. $\blacksquare$
