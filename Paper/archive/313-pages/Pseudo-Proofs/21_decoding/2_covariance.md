---
namespace: 21_decoding/2_covariance
imports:
  - 1_noise.md
  - ../1_foundations/1_notation.md
  - ../9_commuting/2_information.md
  - ../20_measurements/2_design.md
  - ../20_measurements/5_phase_samples.md
---

# Conditional means of prefixes

Use the independent step<sup>[step](1_noise.md#21_decoding/1_noise::def::step)</sup> and the notation of [parameters](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::parameters). Each position will use a distribution of labels determined by the laws at earlier positions, without using any of their realized values. Discrete records control the conditional mean. The measurements of the product will also use continuous Gaussian observations.

---

<a id="21_decoding/2_covariance::lem::classify"></a>`lem::classify` << [9_commuting/2_information::def::information](../9_commuting/2_information.md#9_commuting/2_information::def::information), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Recording a matrix with bounded conditional covariance).**
For a random matrix $J$ of finite support with $\|J\|_2\le\sqrt d$ and $\ell\ge1$ there is a deterministic record of entropy $\le C(d/\ell)\log(2+d)$ such that in each positive probability class the covariance as a matrix vector has operator norm at most $\ell$.

**Proof.**
If the covariance norm in a current class exceeds $\ell$, project onto a top eigenvector and split by squares of side $\sqrt\ell/4$ in the complex plane. The conditional variance along this vector was greater than $\ell$ and in each new class it is at most $\ell/8$ by the diameter of a square. The other orthogonal coordinates cannot increase their variance on average, by the least squares property of conditional means.

The mean drop in total variance within the class is at least $\ell/2$. There are $O((1+\sqrt{d/\ell})^2)$ occupied squares. Each split is proper, so this recursion terminates. Weighting the drops by the probabilities of reaching each class, their sum is at most $d$. The entropy chain rule of [calculus](../9_commuting/2_information.md#9_commuting/2_information::lem::calculus) therefore gives the claim. $\blacksquare$

---

<a id="21_decoding/2_covariance::def::prefixes"></a>`def::prefixes` << [21_decoding/1_noise::def::step](1_noise.md#21_decoding/1_noise::def::step), [20_measurements/5_phase_samples::def::parameters](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::parameters), [9_commuting/2_information::def::information](../9_commuting/2_information.md#9_commuting/2_information::def::information)

**Definition (The prefix variables and records).**
At position $i=1,\ldots,n$ take a fresh independent label difference $D_i$ with a prescribed law, together with independent samples $G_i,\xi_i,Z_i^{\rm noise}$ as in one step. Write $A_i,H_i,N_i,M_i$ for its $A,H_1,N_1,M_G$. The labels are chosen from $\mathcal A_1$ relative to a fixed anchor at each position, which may vary with $i$. Start with trivial record $\mathcal C_0$. Put

$$
 B_i=A_1\cdots A_{i-1},\qquad
 U_i=\prod_{h<i} L_h^*(H_h+N_h),\qquad
 W_i=U_i^* B_i,\qquad Z_i=\mathbb E[W_i\mid\mathcal C_{i-1}].
$$

The products are in increasing order, with empty products equal to $I$. Take $L_i$ to be the inverse of $Z_i$ on singular values at least $\tau$, zero on the omitted singular directions. Thus $L_i Z_i=I-J_i$ where $J_i$ projects onto the omitted right singular directions, $\|L_i\|\le\tau^{-1}$ and $\|Z_i J_i\|_2\le\tau\sqrt d$.

With $Y_i=H_i^*(I-J_i)A_i$, set

$$
       \bar Y_i=\mathbb E_{\xi_i}Y_i
$$

for fixed $\mathcal C_{i-1},G_i,D_i$. Given the previous record, apply [classify](#21_decoding/2_covariance::lem::classify) to $\bar Y_i$ with $\ell=e^{C_{\rm rec}W}$. Append the resulting record to form $\mathcal C_i$. The conditional entropy cost is at most $h_0=C d e^{-C_{\rm rec}W}\log(2+d)$. The constant $C_{\rm rec}$ is taken sufficiently large in terms of $C_h,C_t$ and the exponential moment constant of [stopping](../20_measurements/2_design.md#20_measurements/2_design::lem::stopping), independently of $C_\theta,C_\alpha$.

---

<a id="21_decoding/2_covariance::lem::deficit"></a>`lem::deficit` << [def::prefixes](#21_decoding/2_covariance::def::prefixes)

**Lemma (Loss from truncating the inverse).**
For every $i\le n$ we have

$$
       Z_{i+1}=\mathbb E[Y_i\mid\mathcal C_i],\quad
       \|Z_i\|\le1,\quad
       \mathbb E\operatorname{tr}(M_i J_i)
          =\mathbb E\operatorname{tr}(Q_M J_i)
                       \ll i\tau d,\qquad Q_M=\mathbb E M_i .
$$

**Proof.**
The record at the new step depends only on the previous record and $G_i,D_i$. Given $\mathcal C_i,G_i,D_i$, the past still has its original conditional law given $\mathcal C_{i-1}$, and the fresh phase and noise have their original independent laws. Expand

$$
 W_{i+1}
    =Y_i+N_i^*(I-J_i)A_i
            +(H_i^*+N_i^*)L_i(W_i-Z_i)A_i .
$$

The last two terms have mean zero conditional on $\mathcal C_i$, by centering first the past in the last term. The formula for $Z_{i+1}$ and the contraction bound follow since $Z_1=I$ and $Y_i$ is a contraction.

Write $\bar M_i=\mathbb E[M_i\mid\mathcal C_i]$. Then

$$
                     \mathbb E\|\bar M_i-Q_M\|_2\ll\tau^4\sqrt d .
$$

To see this, apply [means](1_noise.md#21_decoding/1_noise::lem::means) and [stopping](../20_measurements/2_design.md#20_measurements/2_design::lem::stopping) to the fresh $M_i$, independent of the old record. For a new record of conditional probability $p_1$ the conditional mean of the subgaussian term has norm at most $\sqrt{2v_1\log(1/p_1)}$, with $v_1=e^{O(W)}$ its parameter.

Indeed apply Jensen to the exponential on this event, test in the direction of its conditional mean and optimize the length. Average to get $\sqrt{2v_1 h_0}$, at most $\tau^4\sqrt d$ by the choice of $C_{\rm rec}$. The conditional mean of the remainder contributes at most $8\tau^4\sqrt d$ in expectation by its mean square estimate.

Now fix $\mathcal C_i$ and write $a_1=\operatorname{tr}(\bar M_i J_{i+1})$, $b_1=\operatorname{tr}(\bar M_i J_i)$, $\varepsilon=e^{-\mathcal L_{1.65}}$. Replace $H_i^*$ by $A_i^*M_i$ in the conditional mean of $Y_i$ using [means](1_noise.md#21_decoding/1_noise::lem::means). Taking the trace against $J_{i+1}$ costs $O(\varepsilon d)$ for this replacement and for replacing $A_i^*M_i A_i$ by $M_i$. The resulting cross term is the conditional mean of the inner product of

$$
                  M_i^{1/2}A_i J_{i+1}\quad\text{and}\quad
                  M_i^{1/2}J_i A_i .
$$

By Cauchy–Schwarz and the bound on $\|Z_{i+1}J_{i+1}\|_2$,

$$
          a_1\le \tau d+O(\varepsilon d)+
                         \sqrt{a_1+O(\varepsilon d)}\sqrt{b_1}.
$$

Bounding the product by half the sum of the squares gives $a_1\le b_1+O(\tau d)$. Replacing $\bar M_i$ by $Q_M$ in both traces costs $O(\tau^4d)$ in expectation. Sum the resulting inequalities from $J_1=0$ and use independence of $M_i$ from $J_i$. $\blacksquare$

---

<a id="21_decoding/2_covariance::def::covariance"></a>`def::covariance` << [def::prefixes](#21_decoding/2_covariance::def::prefixes)

**Definition (The two parts of the conditional covariance).**
Take $T_i=\operatorname{Cov}(W_i\mid\mathcal C_{i-1})$ as an operator on $\mathscr H$, the conditional expectation of the outer product of $W_i-Z_i$ with itself. Use the maps $\mathscr D_i,\mathscr N_i$ from [step](1_noise.md#21_decoding/1_noise::def::step) with $L=L_i$. Put $T_1^{(0)}=T_1^{(1)}=0$ and

$$
 \begin{aligned}
      T_{i+1}^{(0)}&=\operatorname{Cov}(Y_i\mid\mathcal C_i)+
         \operatorname{Cov}(N_i^*(I-J_i)A_i\mid\mathcal C_i),\\
      T_{i+1}^{(1)}&=\mathbb E[
         \mathscr D_i T_i\mathscr D_i^*+
                \mathscr N_i T_i\mathscr N_i^*\mid\mathcal C_i] .
 \end{aligned}
$$

---

<a id="21_decoding/2_covariance::lem::estimates"></a>`lem::estimates` << [def::covariance](#21_decoding/2_covariance::def::covariance), [20_measurements/2_design::def::geometry](../20_measurements/2_design.md#20_measurements/2_design::def::geometry)

**Lemma (Uniform and mean square estimates).**
We have $T_i=T_i^{(0)}+T_i^{(1)}$ and, for all records of positive probability,

$$
         \mathfrak b(T_i^{(0)})\le e^{C_0W},\qquad
                  \mathfrak b(T_i)\le e^{C_3\mathcal H}
$$

with fixed $C_0,C_3$ independent of $C_\theta,C_\alpha$. Given any fixed $C_{\rm old}>0$, one may choose $C_\theta$ and then $C_\alpha$ sufficiently large that for all $i$,

$$
            \mathbb E\|T_i^{(1)}\|_2^2
                           \le d e^{-C_{\rm old}W}.
$$

All these estimates are uniform in the choices of label laws.

**Proof.**

1. **The two contributions.** Use the expansion in [deficit](#21_decoding/2_covariance::lem::deficit). The conditional law of the past there gives zero cross terms between the term involving $W_i-Z_i$ and the first two terms. The two terms inside that last summand have zero cross moment by centering the noise. This also eliminates the cross term between $Y_i$ and $N_i^*(I-J_i)A_i$. The stated decomposition follows.

   For $Y_i$, the covariance norm given $\mathcal C_i,G_i,D_i$ is bounded by $e^{O(W)}$ by [means](1_noise.md#21_decoding/1_noise::lem::means). Its conditional mean $\bar Y_i$ has conditional covariance norm at most $\ell$ given $\mathcal C_i$ by construction. Adding by the law of total covariance gives the bound for the operator norm. The partial traces of the centered covariance are at most those of the second moment, bounded by $I$ since $Y_i$ is a contraction.

   The vector covariance of $(Z_i^{\rm noise})^*$ has norm at most $\sigma_n^2$ and both partial traces have norm at most $r_b\sigma_n^2$. The transformation to $N_i^*(I-J_i)A_i$ uses left and right contractions for fixed $G_i,D_i,\xi_i$. Apply [rearrange](1_noise.md#21_decoding/1_noise::lem::rearrange) and then conditionally average. This proves the first bound.

2. **Uniform bounds on transport.** For the transported term the deterministic part has $\mathfrak b$ at most $\tau^{-2}\mathfrak b(T_i)$ by [rearrange](1_noise.md#21_decoding/1_noise::lem::rearrange). In the other part, for fixed $G_i,D_i,\xi_i$ we have

   $$
             \mathbb E N_i^*N_i\le r_b\sigma_n^2 I,\qquad
                         \mathbb E N_iN_i^*\le r_b\sigma_n^2 I .
   $$

   For the operator norm, dominate $T_i$ by $\mathfrak b(T_i)I$ before applying the transport. The resulting bound is $\tau^{-2}r_b\sigma_n^2\mathfrak b(T_i)$ by the first inequality. For the marginals write $T_i=\sum_q|X_q\rangle\langle X_q|$.

   The two sums of products of $N_i^* L_i X_q A_i$ and their adjoints are bounded in mean by the same expression, using the first inequality after summing $X_q X_q^*$ in the first marginal, and the second inequality before summing $X_q^*L_i^*L_iX_q$ in the other.

   Hence $\mathfrak b(T_{i+1}^{(1)})\le e^{C_2W}\mathfrak b(T_i)$. Iterate for at most $n=\lceil K^{.35}\rceil$ steps, using $nW=O(\mathcal H)$. These bounds prove the claimed independence of $C_0,C_3$.

3. **Averaging over fresh choices.** For the mean square estimate condition first on $\mathcal C_i,G_i,D_i$ and average the fresh phase and noise. They retain their unconditional laws, since the record does not use them. Then average over $G_i,D_i$ given $\mathcal C_i$, bounding the squared norm by Jensen. Finally average the records. Given $\mathcal C_{i-1}$ the input $T_i,L_i$ is fixed and $G_i,D_i$ are fresh independent draws. Thus [propagation](1_noise.md#21_decoding/1_noise::lem::propagation) gives

   $$
    \mathbb E\|T_{i+1}^{(1)}\|_2^2
      \le e^{-C_1W}\mathbb E\|T_i\|_2^2+
           d\exp\big(O(W)-C_\alpha\mathcal H/2+2C_3\mathcal H\big).
   $$

   Also $\|T_i^{(0)}\|_2^2\le\|T_i^{(0)}\|\operatorname{Tr}T_i^{(0)}\le d e^{2C_0W}$. Choose $C_1>2C_0+C_{\rm old}+5$, choose $C_\theta$ as in that lemma, and then $C_\alpha$ large enough for it and larger than $5C_3+10$. The inequality $\|T_i\|_2^2\le2\|T_i^{(0)}\|_2^2+2\|T_i^{(1)}\|_2^2$ now gives the mean square estimate by induction. $\blacksquare$
