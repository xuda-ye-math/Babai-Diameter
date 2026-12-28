---
namespace: 21_decoding/3_decoding
imports:
  - 1_noise.md
  - 2_covariance.md
  - ../9_commuting/2_information.md
  - ../19_caps/1_windows.md
  - ../20_measurements/1_translates.md
  - ../20_measurements/4_measurements.md
  - ../20_measurements/5_phase_samples.md
---

# Recovering a large set of labels from one product

Use the input, sampling parameters and prefix records<sup>[input](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::input), [parameters](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::parameters), [prefixes](2_covariance.md#21_decoding/2_covariance::def::prefixes)</sup>. The finite label at position $i$ will be denoted by $x_i$, and $D_i$ is the corresponding unitary difference. Put $\mathcal L'(Y)=\sum_{a:\,P_a\le\Pi'}P_a Y P_a$. As an operator on matrix vectors it is an orthogonal projection of rank at most $r_b d$.

---

<a id="21_decoding/3_decoding::def::procedure"></a>`def::procedure` << [21_decoding/2_covariance::def::covariance](2_covariance.md#21_decoding/2_covariance::def::covariance), [20_measurements/4_measurements::def::measurement](../20_measurements/4_measurements.md#20_measurements/4_measurements::def::measurement)

**Definition (Successive choices of label laws).**
Put $\eta=\sqrt{f/(nb)}$, so $\eta\to0$ by the activity bound and $\eta\ge(3n)^{-1/2}$ since $b\le h(V_{4L})\le3f$. In particular $h_*=o(\eta b_{\mathcal A})$ by the assumptions on $b,b_{\mathcal A}$. Fix $C_{\rm old}>100(C_t+C_D+C_u+C_b+1)$ and take $C_\theta,C_\alpha$ as in [estimates](2_covariance.md#21_decoding/2_covariance::lem::estimates). At position $i$ take

$$
          R_i^0=\mathbb E\big[(L_i\otimes I)
                      T_i^{(0)}(L_i\otimes I)^*\big].
$$

This is determined by previous laws alone. The bound $\mathfrak b(R_i^0)\le\tau^{-2} e^{C_0W}$ follows from [rearrange](1_noise.md#21_decoding/1_noise::lem::rearrange) and [estimates](2_covariance.md#21_decoding/2_covariance::lem::estimates). By [complete](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::complete) take a positive contraction $\mathcal T_i^0$ with both partial traces $I$ and $R_i^0\le 4\tau^{-2} e^{C_0W}\mathcal T_i^0$. Take its average $\mathcal T_i$ and cuts $R_i,Q_i,E_{h,i},F_i$ as in [cuts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::cuts).

Use [shifts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::shifts) on $\mathcal A_1$ to obtain $\mathcal A_{1,i}$, with the cut estimates valid for all label differences since their Hilbert–Schmidt model errors are at most $\varepsilon\sqrt d$. Fix $x_{*,i}\in\mathcal A_{1,i}$ and take $x_i$ uniform there, with

$$
                 D_i=D_{x_{*,i}}^*D_{x_i}.
$$

Hence $h(\mathcal A_{1,i})\ge b_{\mathcal A}-o(\eta b_{\mathcal A})$ by [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare), [comparisons](../19_caps/1_windows.md#19_caps/1_windows::lem::comparisons) and $b_{\mathcal A}\ge b-h_*$. These deterministic choices of laws are made before drawing the independent positions.

At each position use

$$
 \begin{aligned}
   H_i'&=\mathcal L'\big((V')^*F_i(I-G_i^*J_iG_i)V'\big),\\
   H_i^0&=\mathcal L'\big((V')^*F_iV'\big).
 \end{aligned}
$$

Only $H_i'$ depends on the realized draws. Write $s_0=e^{-C_u W}$.

---

<a id="21_decoding/3_decoding::lem::recover"></a>`lem::recover` << [def::procedure](#21_decoding/3_decoding::def::procedure), [21_decoding/1_noise::def::step](1_noise.md#21_decoding/1_noise::def::step)

**Lemma (An estimate at every position).**
Make the following observations.

* Reveal all choices of $G_i,\xi_i$, including the sampled labels defining their group words.
* Give the model matrix of the actual group product corresponding to $A_1\cdots A_n$, using the prescribed group value for each factor.
* Give the discrete records $\mathcal C_n$ and the noisy blocks from [step](1_noise.md#21_decoding/1_noise::def::step) at all positions.

Given these observations and the actual suffix labels $x_{i+1},\ldots,x_n$, one can estimate $H_i' D_i$ to within $s_0^3\sqrt d$ in Hilbert–Schmidt norm with failure probability $o(\eta)$ under the original law. Moreover $H_i'$ is known under the same observations, and

$$
           \Pr(\|H_i'-H_i^0\|_2>s_0^2\sqrt d)=o(\eta).
$$

**Proof.**

The records give $L_i,J_i$ and the noisy observations give $U_i$ via [prefixes](2_covariance.md#21_decoding/2_covariance::def::prefixes). Supposing first the exact unitary product were known, use the estimate

$$
      \mathcal L'\big((V')^*F_i G_i^* L_i U_i^*
                                B_i A_i G_i\xi_i^* V'\big).
$$

The prefix $B_i A_i$ is obtained by removing the known suffix. Since $A_i G_i\xi_i^*V'=G_iD_iV'$, the expression equals

$$
          \mathcal L'\big((V')^*F_iG_i^* L_i W_i G_i D_i V'\big).
$$

We bound its error in three parts.

1. **Conditional mean.** Replacing $W_i$ by $Z_i$ gives $L_i Z_i=I-J_i$. Moving $D_i$ across $V'$ then gives $H_i'D_i$, since $D_i$ preserves all retained blocks. The change in this move is at most $D_*e^{-\mathcal L_{1.67}}\sqrt d$ by [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare). The deterministic comparison is

   $$
         \|H_i'-H_i^0\|_2^2
            \le D_*^2\|J_iG_i V'\|_2^2
            =D_*^4\operatorname{tr}(M_i J_i).
   $$

   By [deficit](2_covariance.md#21_decoding/2_covariance::lem::deficit) its expectation is $O(D_*^4 n\tau d)$. Markov's inequality gives the probability assertion, since $D_*^4 n\tau s_0^{-4}=o(\eta)$.

2. **Centered fluctuation.** Conditional on $\mathcal C_{i-1},G_i,D_i$ the input $W_i-Z_i$ has covariance $T_i$. For a linear measurement $\mathcal M$ its expected squared output is $\operatorname{Tr}(\mathcal M^*\mathcal M T_i)$.

   Thus the two positive contributions from [estimates](2_covariance.md#21_decoding/2_covariance::lem::estimates) can be bounded separately. On $T_i^{(1)}$ use rank $\le r_b d$ and operator norm $\le D_*^2/\tau$ of the displayed measurement. Cauchy–Schwarz on the operators gives a contribution, after expectation, of at most

   $$
          \sqrt{r_b d}\,(D_*^4/\tau^2)
                          \sqrt{\mathbb E\|T_i^{(1)}\|_2^2}
                 \le d\sqrt{r_b}\,D_*^4\tau^{-2} e^{-C_{\rm old} W/2}.
   $$

   On $T_i^{(0)}$ move $D_i$ across $V'$ before estimating. For a second moment with $\mathfrak b\le e^{C_0W}$, right multiplication by a matrix $C$ gives total squared mass at most $e^{C_0W}\|C\|_2^2$ by the second marginal. Thus this move costs squared mass at most

   $$
            D_*^2\tau^{-2}e^{C_0W-2\mathcal L_{1.67}}d .
   $$

   Remove the rightmost $D_i$ by unitary invariance. The map now applies $L_i$ on the left, conjugates by $G_i^*$, then applies the fixed measurement $Y\mapsto\mathcal L'((V')^*F_i YV')$. Before the fixed measurement the averaged second moment is

   $$
                \mathbb E_{G_i}\widehat G_i^*R_i^0\widehat G_i
                               \le 4\tau^{-2}e^{C_0W}\mathcal T_i
   $$

   by independence. Use $\mathcal T_i\le\Lambda^{-1}I+R_i$ from [cuts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::cuts). The identity term uses the rank $r_bd$ and norm bound $D_*^2$. The term $R_i$ first meets the projection $F_i\otimes I$, with trace after compression $\operatorname{tr}(F_i Q_i)\le2d/\Lambda$. The two terms give at most

   $$
                           e^{O(W)}(r_b+2)d/\Lambda .
   $$

   This bounds the main term after the move. A factor two in combining it with the move error is harmless.

3. **Replacing the product.** For $G_i$ the group value is in $V_{2Nr}$ by [local_law](../20_measurements/1_translates.md#20_measurements/1_translates::lem::local_law). The remaining factors have group values in $V_{r_* e^{O(W)}}$ by [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare). All prefixes of the full word lie in $V_L$, since

   $$
         n(4Nr+r_* e^{O(W)})<L .
   $$

   Each actual matrix factor expands into model matrices and adjoints. Multiplication along prefixes bounds the Hilbert–Schmidt error of the full product by $n(4N+e^{O(W)})\varepsilon\sqrt d\le e^{-90Z_*}\sqrt d$. Removing the exact suffix leaves this error unchanged.

   With probability at least $1-nd^2 e^{-K^2}$ every complex noise entry has modulus at most $K e^{2W}$ by integration of its Gaussian density. The blocks have rank at most $r_b\le e^{C_bW}$, so on this event

   $$
      \|U_i\|\le\big(\tau^{-1}(1+r_b K e^{2W})\big)^n
                    \le e^{O(\mathcal H)}
   $$

   for every $i$. Here $\|N_i\|\le\|Z_i^{\rm noise}\|$, $\|H_i\|\le1$ and $nW=O(\mathcal H)$. The linear measurement on the product has norm at most $D_*^2\tau^{-1}\|U_i\|$ on matrix vectors. Thus the replacement costs at most $e^{-80Z_*}\sqrt d$ on this event.

   The first two parts were estimated under the original law. Their error in estimating $H_i'D_i$ has mean squared norm $o(\eta s_0^6 d)$ by the choice of $C_{\rm old}$ and [comparisons](../19_caps/1_windows.md#19_caps/1_windows::lem::comparisons). Use Markov's inequality with threshold $s_0^3\sqrt d/2$ and add the probability $nd^2e^{-K^2}=o(\eta)$ of the noise exception. $\blacksquare$

---

<a id="21_decoding/3_decoding::lem::list"></a>`lem::list` << [def::procedure](#21_decoding/3_decoding::def::procedure), [9_commuting/2_information::def::information](../9_commuting/2_information.md#9_commuting/2_information::def::information)

**Lemma (Many labels in one ball).**
There is a position $i$, a realization $H'$ of $H_i'$ with $\|H'-H_i^0\|_2\le s_0^2\sqrt d$, and $\mathcal A_0\subseteq\mathcal A_{1,i}$ such that

$$
             h(\mathcal A_0)\ge(1-\eta)b_{\mathcal A},
$$

and all the signals $H'D_{x_{*,i}}^*D_x$, $x\in\mathcal A_0$, lie in a common Hilbert–Schmidt ball of radius $s_0^3\sqrt d$.

**Proof.**
Write $\mathbf x=(x_1,\ldots,x_n)$ and let $\mathcal O$ consist of the observations in [recover](#21_decoding/3_decoding::lem::recover). The first, public choices are independent of $\mathbf x$. The group product takes at most $|V_L|$ values, of log size at most $3f$. The discrete records have entropy at most $nh_0$ by the chain rule.

Conditional on the public choices, product, labels and records, the Gaussian noises retain their original independent laws, since none of these data uses the noises. In each noisy block observation the signal, aggregated over that position, has squared norm at most $d$, by unitarity. The Gaussian estimate of [Gaussian](../9_commuting/2_information.md#9_commuting/2_information::lem::Gaussian) applied to the concatenated real and imaginary entries with variance $\sigma_n^2/2$ gives

$$
               \mathsf I(\mathbf x;\mathcal O)
                    \le 3 f+n h_0+n d/\sigma_n^2
                    =3 f+o(f).
$$

Here $C_{\rm rec}$ was taken large and $\log(d/f)=o(W)$.

If the conclusion fails then for the realized suffix and observations at position $i$ the estimate of [recover](#21_decoding/3_decoding::lem::recover) supplies a list of candidate labels of size less than $\exp((1-\eta)b_{\mathcal A})$.

Use the empty list if $H_i'$ fails its required bound, and otherwise take every candidate in the indicated ball about the estimate. The realized label lies in this list except with probability $o(\eta)$, uniformly in $i$. Giving the indicator of failure and applying [calculus](../9_commuting/2_information.md#9_commuting/2_information::lem::calculus) yields

$$
       \mathsf H(x_i\mid\mathcal O,x_{i+1},\ldots,x_n)
                  \le\log2+(1-\eta)b_{\mathcal A}+o(\eta)b_{\mathcal A} .
$$

Each independent label has entropy at least $b_{\mathcal A}-o(\eta b_{\mathcal A})$. The chain rule in reverse order would therefore give $\mathsf I(\mathbf x;\mathcal O)\ge(1-o(1))n\eta b_{\mathcal A}$. But

$$
               \frac{n\eta b_{\mathcal A}}{f}
              =(1+o(1))\sqrt{\frac{nb}{f}}\longrightarrow\infty
$$

by the choice of $\eta$ and [input](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::def::input). This contradicts the upper bound. $\blacksquare$

---

<a id="21_decoding/3_decoding::prop::concentration"></a>`prop::concentration` << [def::procedure](#21_decoding/3_decoding::def::procedure)

**Proposition (Control of the low subspace).**
There are a measurement with its cuts $R,Q,E_h,F$ as above and $\mathcal A_0\subseteq\mathcal A_1$ of log size at least $(1-\eta)b_{\mathcal A}$ such that every $u\in\partial\mathcal A_0$ satisfies

$$
 \begin{aligned}
     \|[R,\widehat{\pi(u)}]_{\rm add}\|_2+
        \|[E_h,\pi(u)]_{\rm add}\|_2
                          &\le e^{-\mathcal L_{1.62}}\sqrt d ,\\
               \|F V(\pi(u)-I)\|_2 &\le e^{-C_m W}\sqrt d .
 \end{aligned}
$$

These cuts also have the arbitrary restriction and distribution assertions of [shifts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::shifts).

**Proof.**
Take the position and set from [list](#21_decoding/3_decoding::lem::list) and use its cuts. For $x\in\mathcal A_0$ put $D(x)=D_{x_{*,i}}^*D_x$, and use the diagonal projection $T_0=\mathbf1_{[s_0,\infty)}(|H'|)$. Indeed $H'$ is diagonal since the first blocks are coordinate lines. For $u=x^{-1}y$ with $x,y\in\mathcal A_0$, the common ball implies

$$
       \|T_0(D(y)-D(x))\|_2\le2s_0^2\sqrt d,\qquad
       \|T_0(\pi(u)-I)\|_2\le 3s_0^2\sqrt d.
$$

For the second bound use diagonality and the model error $\varepsilon\sqrt d$ between $D(x)^*D(y)$ and $\pi(u)$. The commutator assertions for $\pi(u)$ follow directly from [shifts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::shifts) and [cuts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::cuts), since the group difference itself is allowed.

By diagonality and $V'=V'\Pi'$ we have

$$
          \|FV'(I-T_0)\|_2^2
                =\operatorname{tr}(H_i^0(I-T_0))
                \le\sqrt d\,\|H_i^0(I-T_0)\|_2\le2s_0d .
$$

Here $H_i^0$ differs from $H'$ by at most $s_0^2\sqrt d$ and $\|H'(I-T_0)\|\le s_0$. Split the input through $T_0$ and $I-T_0$, and restore the omitted first blocks of total rank at most $d e^{-C_{\rm del}W}$ by [prepare](../20_measurements/5_phase_samples.md#20_measurements/5_phase_samples::lem::prepare). The resulting bound on $\|FV(\pi(u)-I)\|_2$ is

$$
        \big(3D_*s_0^2+2\sqrt{2s_0}
                          +2D_*e^{-C_{\rm del}W/2}\big)\sqrt d
                     \le e^{-C_m W}\sqrt d .
$$

The distribution and further restrictions use the same fixed measurement by [shifts](../20_measurements/4_measurements.md#20_measurements/4_measurements::lem::shifts). $\blacksquare$
