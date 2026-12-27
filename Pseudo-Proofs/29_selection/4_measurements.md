---
namespace: 29_selection/4_measurements
imports:
  - ../9_commuting/3_information.md
  - 2_spectral.md
  - 1_data.md
  - 3_resolvent.md
---

# Estimation from a product with partially known blocks

Each position has its own random conjugation. At that position we observe only noisy entries of certain diagonal blocks, along with a finite record. These observations will be shared by all estimators. A conditional mean at each new position keeps track of the part of the product that can still be measured.

---

<a id="29_selection/4_measurements::lem::record"></a>`lem::record` << [9_commuting/3_information::def::information](../9_commuting/3_information.md#9_commuting/3_information::def::information), [29_selection/2_spectral::def::moment](2_spectral.md#29_selection/2_spectral::def::moment)

**Lemma (A record controlling the covariance).**
Let $J^{\circ}$ be a finite random matrix with $\|J^{\circ}\|_2\le\sqrt d$ and let $\ell\ge1$. There is a classification, determined by $J^{\circ}$, with entropy at most

$$
                       h_\ell=C(d/\ell)\log(2+d)
$$

for an absolute constant $C$. Writing $\mathsf Z$ for the class label, the second moment of $J^{\circ}-\mathbb E(J^{\circ}\mid \mathsf Z)$ conditional on each class of positive probability is at most $\ell I$ on the space of matrices.

**Proof.**
If the covariance in a current class has norm greater than $\ell$, choose a unit vector in a direction of such variance. Split the class according to the inner product in that direction, using squares of side $\sqrt\ell/4$ in the complex plane. The new variance in that direction is at most $\ell/8$. By conditional variance decomposition the total variance decreases, on average within the class, by at least $\ell/2$. The entropy of this split is $O(\log(2+d))$ by the bound on the norm. Each split has at least two nonempty children, so the construction stops since $J^{\circ}$ has finite range.

The sum of probabilities of split classes is at most $2d/\ell$, since the initial total variance is at most $d$. The entropy chain rule gives the result. $\blacksquare$

---

<a id="29_selection/4_measurements::def::sequence"></a>`def::sequence` << [29_selection/1_data::def::selection_data](1_data.md#29_selection/1_data::def::selection_data), [29_selection/2_spectral::def::moment](2_spectral.md#29_selection/2_spectral::def::moment), [29_selection/3_resolvent::def::random_product](3_resolvent.md#29_selection/3_resolvent::def::random_product)

**Definition (Independent positions).**
Use the projections $\Pi_l$, sum $\Pi$ and block map $\mathcal L$ from [moment](2_spectral.md#29_selection/2_spectral::def::moment). Take an integer $n\ge1$ and a fixed $c_0\ge1$. Use independent draws $G_1,\ldots,G_n$ with the same law from [law](3_resolvent.md#29_selection/3_resolvent::lem::law) for $\Pi$ and $c_0$.

At position $i$ a finite label $x_i$ determines, together with $G_i$, a unitary $D_i$ preserving the projections $\Pi_l$. Require the pairs $(G_i,x_i)$ to be independent over $i$. The distributions of the labels may differ. Write

$$
       A_i=G_i^*D_iG_i,\qquad P_i=G_i^*\Pi G_i,\qquad
       Q_0=\mathbb E P_i,\qquad B_i=A_1\cdots A_{i-1}.
$$

Thus $A_i$ commutes with $P_i$. Take parameters $0<\tau<1$, $\ell\ge1$, $\nu\ge1$ and put

$$
 \delta=e^{-c_0 W}+\sqrt{2\ell_0 h_\ell/d},\qquad
 b_i=\big(4\tau^{-2}(1+2r\nu)\big)^{i-1}\qquad(1\le i\le n+1),
$$

where $\ell_0$ is from [law](3_resolvent.md#29_selection/3_resolvent::lem::law) and $h_\ell$ is from [record](#29_selection/4_measurements::lem::record). Empty products are identities.

---

<a id="29_selection/4_measurements::lem::conditional"></a>`lem::conditional` << [def::sequence](#29_selection/4_measurements::def::sequence), [29_selection/2_spectral::def::moment](2_spectral.md#29_selection/2_spectral::def::moment), [9_commuting/3_information::def::information](../9_commuting/3_information.md#9_commuting/3_information::def::information)

**Lemma (Conditional means of prefixes).**
Starting at $W_1=Z_1=I$, use the following recursion. Before position $i$ let $L_i$ be the inverse of $Z_i$ on singular values at least $\tau$, extended by zero at smaller singular values, so $L_i Z_i=I-E_i$ with $E_i$ the discarded right singular projection. Form

$$
          C_i=L_i^* P_i A_i,\qquad
          W_{i+1}=(C_1\cdots C_i)^* B_{i+1}.
$$

We may give a record at each position determined by the previous records and the new pair. Write $\mathscr C_i$ for the records through position $i$, initially empty. The recursion uses $Z_i=\mathbb E(W_i\mid\mathscr C_{i-1})$. With appropriate records the following hold.

1. Each new record has conditional entropy at most $h_\ell$. In each class of $\mathscr C_{i-1}$ the second moment of $W_i-Z_i$ is at most $\ell b_i I$. Also $\|Z_i\|\le1$ and $\|W_i\|\le\tau^{-(i-1)}$.
2. The discarded projections satisfy

   $$
                   \mathbb E\operatorname{tr}(P_i E_i)
                         \ll i^2(\tau+\delta)d .
   $$

**Proof.**

1. **Records and second moments.** We have the identity

   $$
   \begin{aligned}
    W_{i+1}&=J_i+A_i^*P_iL_i(W_i-Z_i)A_i,\\
        J_i&=A_i^*P_i(I-E_i)A_i.
   \end{aligned}
   $$

   In each previous class apply [record](#29_selection/4_measurements::lem::record) to $J_i$, which is a contraction, and keep this classification as the new record. Conditional on the previous class and on the entire new pair, $W_i-Z_i$ has mean zero because the pair is independent of the past. Hence $Z_{i+1}=\mathbb E(J_i\mid\mathscr C_i)$ has norm at most one. The bound on $\|W_i\|$ follows directly from $\|C_j\|\le\tau^{-1}$.

   The two centered summands have zero cross moment conditional on $\mathscr C_i$, by first conditioning on the previous class and the new pair. Under that finer conditioning, left and right multiplication of $W_i-Z_i$ in the second summand has operator norm at most $\tau^{-1}$ on matrix space. Thus the bound on the new conditional covariance follows by induction from $\ell+\tau^{-2}\ell b_i\le\ell b_{i+1}$, starting from zero.

2. **Loss from inversion.** Write $\overline P_i=\mathbb E(P_i\mid\mathscr C_i)$. Apply part 1 of [law](3_resolvent.md#29_selection/3_resolvent::lem::law) within each previous class with the new record as the conditioning variable. The law of $G_i$ is unchanged in each previous class. We obtain

   $$
          \mathbb E\|\overline P_i-Q_0\|_2\le\delta\sqrt d .
   $$

   Using $A_i^*P_iA_i=P_i$ we have

   $$
          Z_{i+1}=\overline P_i-
                 \mathbb E(A_i^*P_iE_i A_i\mid\mathscr C_i).
   $$

   In a fixed class of $\mathscr C_i$, test this identity against $E_{i+1}$. The term with $Z_{i+1}$ has trace of modulus at most $\tau d$, since $\|Z_{i+1}E_{i+1}\|\le\tau$. For the other term apply Cauchy–Schwarz to the conditional mean inner product of $P_iA_i E_{i+1}$ with $P_i E_i A_i$. The two conditional squared norms are $\operatorname{tr}(\overline P_i E_{i+1})$ and $\operatorname{tr}(\overline P_i E_i)$. Consequently

   $$
      \sqrt{\operatorname{tr}(\overline P_i E_{i+1})}
          \le\sqrt{\tau d}+\sqrt{\operatorname{tr}(\overline P_i E_i)} ,
   $$

   since the square of the left side is bounded by $\tau d$ plus its product with the second square root on the right.

   Put $u_i=(d^{-1}\mathbb E\operatorname{tr}(Q_0 E_i))^{1/2}$. Replacing $\overline P_i$ by $Q_0$ inside either trace changes its expectation by at most $\delta d$ by Cauchy–Schwarz. Taking root mean squares and using the triangle inequality gives

   $$
                   u_{i+1}\le u_i+2\sqrt\delta+\sqrt\tau .
   $$

   Now $u_1=0$, and $E_i$ is independent of $P_i$, so $\mathbb E\operatorname{tr}(P_i E_i)=d u_i^2$. This proves the claim. $\blacksquare$

---

<a id="29_selection/4_measurements::lem::estimate"></a>`lem::estimate` << [def::sequence](#29_selection/4_measurements::def::sequence), [29_selection/2_spectral::def::moment](2_spectral.md#29_selection/2_spectral::def::moment), [29_selection/1_data::def::selected](1_data.md#29_selection/1_data::def::selected), [9_commuting/3_information::def::information](../9_commuting/3_information.md#9_commuting/3_information::def::information)

**Lemma (Estimating all positions).**
At position $i$ there is a positive contraction $\mathcal T_i^0$ with partial traces at most $I$, determined by the distributions at earlier positions and the fixed parameters. Form

$$
           \mathcal T_i=\mathbb E\mathcal R(G_i)\mathcal T_i^0
                                                  \mathcal R(G_i)^*
$$

and use the cuts of [cuts](2_spectral.md#29_selection/2_spectral::lem::cuts) with lower projection $F_i$. Let $M$ be a function of the labels $\mathbf x$ and the draws $\mathbf G$ satisfying $\|M-B_{n+1}\|\le\epsilon$. There is a finite auxiliary observation $\mathsf U$ with

$$
      \mathsf I(\mathbf x;\mathsf U\mid\mathbf G,M)
                                \le n h_\ell+nd/\nu .
$$

Given $\mathbf G,M,\mathsf U$ and $x_{i+1},\ldots,x_n$, one can estimate $\mathcal L(F_i)D_i$ with expected squared Hilbert–Schmidt error at most

$$
     C d\left(i^2(\tau+\delta)
                 +(r+2)(\ell+1)b_{i+1}/\Lambda
                 + b_{i+1}\epsilon^2\right)
$$

with an absolute constant $C$. In particular the choice of $F_i$ is available before choosing the distribution of $x_i$.

**Proof.**

1. **A finite observation.** Send the records of [conditional](#29_selection/4_measurements::lem::conditional). Independently over all visible entries of the $D_i$, given $\mathbf G,\mathbf x$, send the real and imaginary parts of each entry using independent signs of amplitude $\sqrt\nu$. Give a sign of target mean $s$ the probabilities $(1\pm s/\sqrt\nu)/2$ of its two values. This is possible because $|s|\le1$. Here the visible entries are those inside each $\Pi_l$ block in a fixed adapted basis.

   The relative entropy of that sign from the fair sign is at most $s^2/\nu$ by $\log(1+x)\le x$, using continuity at zero probability. The sum over the entries at any one position is at most $d/\nu$ since $D_i$ is unitary. Conditional mutual information for the signs is bounded by the mean relative entropy of their conditional law from the fixed fair product law. Indeed subtracting the mutual information leaves the relative entropy from that same law after averaging out the labels in each conditioning class. The records themselves have entropy at most $n h_\ell$. The chain rule in [calculus](../9_commuting/3_information.md#9_commuting/3_information::lem::calculus) gives the asserted total.

   Rotate the observed block matrices back by $G_j^*$ on the left and $G_j$ on the right. These observations are $P_j A_j+N_j$. Conditional on all draws and labels the noises are independent and centered with

   $$
      \mathbb E |N_j\rangle\langle N_j|\preceq2\nu I,\qquad
      \mathbb E N_jN_j^*,\ \mathbb E N_j^*N_j\preceq2r\nu I .
   $$

   These inequalities follow before rotation from independence of the entries, each with variance at most $2\nu$, and at most $r$ entries per row or column.

2. **Products with noise.** Put

   $$
         V_i=\prod_{j<i} L_j^*(P_j A_j+N_j),\qquad
         Y_i=L_i(V_i^* B_i-Z_i).
   $$

   These matrices use only earlier positions and the auxiliary randomness there. In particular the $L_j$ are fixed given the noiseless draws and labels.

   In expanding $V_i$, terms with different sets of noise positions have zero cross moment conditional on all draws and labels. This follows by averaging first in any noise occurring in just one term. The same holds for the expansion of $Y_i$, including the term $L_i(W_i-Z_i)$ without noise.

   For a term of $V_i$ with $u$ noises, both partial traces of its conditional second moment are bounded by $\tau^{-2(i-1)}(2r\nu)^u I$. In a matrix product times its adjoint, integrate the innermost noise pair first and proceed outwards, using the preceding partial trace inequalities and $\|L_j\|\le\tau^{-1}$. The reverse product works identically. Summing over subsets gives $\mathbb E\|V_i\|_2^2\le d b_i$.

   In $Y_i$ the corresponding bound for a term with $u\ge1$ noises is $\tau^{-2i}(2r\nu)^u I$, allowing the extra $L_i$ and unitary $B_i$. The same bound holds for its full second moment. To see this, write it as $A N_j^* B$ for one of the noises. Testing the squared inner product against a matrix $X$ and integrating in $N_j$ gives at most $2\nu\|A^*X B^*\|_2^2$, by the vector second moment bound, which is unchanged by adjoint. The factors $A,B$ use disjoint remaining noises. Integrate them separately by the two partial trace estimates. This gives at most $\tau^{-2i}(2r\nu)^u\|X\|_2^2$.

   The term without noise has full second moment at most $\tau^{-2}\ell b_i I$ by part 1 of [conditional](#29_selection/4_measurements::lem::conditional), conditioning on $\mathscr C_{i-1}$ so $L_i$ is fixed. Its two partial traces are at most $4\tau^{-2i}I$ by the operator norm bounds in that lemma. Summing over noise sets, the second moment of $Y_i$ and both its partial traces are bounded by $8(\ell+1)b_{i+1}I$. Take

   $$
          \mathcal T_i^0=
            \frac{\mathbb E|Y_i\rangle\langle Y_i|}
                 {8(\ell+1)b_{i+1}} .
   $$

   It has the required bounds and uses only earlier distributions. All choices in constructing the records can be fixed at the step where they are made.

3. **The estimators.** Use

   $$
           \mathcal L\big(F_iG_i L_i V_i^* M
                              A_n^*\cdots A_{i+1}^*G_i^*\big).
   $$

   This is computable from the stated data. Replacing $M$ by the exact product changes the estimator in mean square by at most $\epsilon^2\tau^{-2}d b_i$, using contraction of $\mathcal L$ and the preceding estimate for $V_i$.

   After replacement, cancellation of the suffix, $G_iA_i=D_iG_i$ and $L_iZ_i=I-E_i$ give the estimator in the form

   $$
        \mathcal L\big(F_iG_i (Y_i+I-E_i) G_i^*\big)D_i.
   $$

   For the $Y_i$ term use [measurement](2_spectral.md#29_selection/2_spectral::lem::measurement), since $G_i$ is independent of $Y_i$. This gives a squared norm in expectation at most $8(r+2)(\ell+1)b_{i+1}d/\Lambda$. For the discarded term use

   $$
     \|\mathcal L(F_iG_i E_i G_i^*)\|_2^2
        \le\|F_iG_i E_i G_i^*\Pi\|_2^2
        \le\|E_i G_i^*\Pi\|_2^2=\operatorname{tr}(P_i E_i).
   $$

   Part 2 of [conditional](#29_selection/4_measurements::lem::conditional) applies. The remaining term is the target. Combining the three error estimates proves the bound. $\blacksquare$
