---
namespace: 22_caps/17_decoding
imports:
  - ../9_commuting/3_information.md
  - 10_translates.md
  - 13_measurements.md
  - 14_phase_samples.md
  - 15_noise.md
  - 16_covariance.md
  - 1_windows.md
---

# Recovering a large set of labels from one product

Use the input, sampling parameters and prefix records<sup>[input](14_phase_samples.md#22_caps/14_phase_samples::def::input), [parameters](14_phase_samples.md#22_caps/14_phase_samples::def::parameters), [prefixes](16_covariance.md#22_caps/16_covariance::def::prefixes)</sup>. The finite label at position $i$ will be denoted by $x_i$, and $D_i$ is the corresponding unitary difference. Put $\mathcal L'(Y)=\sum_{a:\,P_a\le\Pi'}P_a Y P_a$. As an operator on matrix vectors it is an orthogonal projection of rank at most $r_b d$.

---

<a id="22_caps/17_decoding::def::procedure"></a>`def::procedure` << [22_caps/16_covariance::def::covariance](16_covariance.md#22_caps/16_covariance::def::covariance), [22_caps/13_measurements::def::measurement](13_measurements.md#22_caps/13_measurements::def::measurement)

**Definition (Successive choices of label laws).**
Fix $C_{\rm old}>100(C_t+C_D+C_u+C_b+1)$ and take $C_\theta,C_\alpha$ as in [estimates](16_covariance.md#22_caps/16_covariance::lem::estimates). At position $i$ take

$$
          R_i^0=\mathbb E\big[(L_i\otimes I)
                      T_i^{(0)}(L_i\otimes I)^*\big].
$$

This is determined by previous laws alone. The bound $\mathfrak b(R_i^0)\le\tau^{-2} e^{C_0W}$ follows from [rearrange](15_noise.md#22_caps/15_noise::lem::rearrange) and [estimates](16_covariance.md#22_caps/16_covariance::lem::estimates). By [complete](13_measurements.md#22_caps/13_measurements::lem::complete) take a positive contraction $\mathcal T_i^0$ with both partial traces $I$ and $R_i^0\le 4\tau^{-2} e^{C_0W}\mathcal T_i^0$. Take its average $\mathcal T_i$ and cuts $R_i,Q_i,E_{h,i},F_i$ as in [cuts](13_measurements.md#22_caps/13_measurements::lem::cuts).

Use [shifts](13_measurements.md#22_caps/13_measurements::lem::shifts) on $\mathcal A_1$ to obtain $\mathcal A_{1,i}$, with the cut estimates valid for all label differences since their model errors are at most $3P^{-100}$. Fix $x_{*,i}\in\mathcal A_{1,i}$ and take $x_i$ uniform there, with

$$
                 D_i=D_{x_{*,i}}^*D_{x_i}.
$$

Hence $h(\mathcal A_{1,i})\ge b_{\mathcal A}-o(\eta b_{\mathcal A})$ by [prepare](14_phase_samples.md#22_caps/14_phase_samples::lem::prepare), [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons) and $b_{\mathcal A}\ge(1-O(\eta))\Gamma$. These deterministic choices of laws are made before drawing the independent positions.

At each position use

$$
 \begin{aligned}
   H_i'&=\mathcal L'\big((V')^*F_i(I-G_i^*J_iG_i)V'\big),\\
   H_i^0&=\mathcal L'\big((V')^*F_iV'\big).
 \end{aligned}
$$

Only $H_i'$ depends on the realized draws. Write $s_0=e^{-C_u W}$.

---

<a id="22_caps/17_decoding::lem::recover"></a>`lem::recover` << [def::procedure](#22_caps/17_decoding::def::procedure), [22_caps/15_noise::def::step](15_noise.md#22_caps/15_noise::def::step)

**Lemma (An estimate at every position).**
Make the following observations.

* Reveal all choices of $G_i,\xi_i$, including the sampled labels defining their group words.
* Give the model matrix of the actual group product corresponding to $A_1\cdots A_n$, using the prescribed group value for each factor.
* Give the discrete records $\mathcal C_n$ and the noisy blocks from [step](15_noise.md#22_caps/15_noise::def::step) at all positions.

Given these observations and the actual suffix labels $x_{i+1},\ldots,x_n$, one can estimate $H_i' D_i$ to within $s_0^3\sqrt d$ in Hilbert–Schmidt norm with failure probability $o(\eta)$ under the original law. Moreover $H_i'$ is known under the same observations, and

$$
           \Pr(\|H_i'-H_i^0\|_2>s_0^2\sqrt d)=o(\eta).
$$

**Proof.**

The records give $L_i,J_i$ and the noisy observations give $U_i$ via [prefixes](16_covariance.md#22_caps/16_covariance::def::prefixes). Supposing first the exact unitary product were known, use the estimate

$$
      \mathcal L'\big((V')^*F_i G_i^* L_i U_i^*
                                B_i A_i G_i\xi_i^* V'\big).
$$

The prefix $B_i A_i$ is obtained by removing the known suffix. Since $A_i G_i\xi_i^*V'=G_iD_iV'$, the expression equals

$$
          \mathcal L'\big((V')^*F_iG_i^* L_i W_i G_i D_i V'\big).
$$

We bound its error in three parts.

1. **Conditional mean.** Replacing $W_i$ by $Z_i$ gives $L_i Z_i=I-J_i$. Moving $D_i$ across $V'$ then gives $H_i'D_i$, since $D_i$ preserves all retained blocks. The change in this move is at most $D_*e^{-\mathcal L_{1.67}}\sqrt d$ by [prepare](14_phase_samples.md#22_caps/14_phase_samples::lem::prepare). The deterministic comparison is

   $$
         \|H_i'-H_i^0\|_2^2
            \le D_*^2\|J_iG_i V'\|_2^2
            =D_*^4\operatorname{tr}(M_i J_i).
   $$

   By [deficit](16_covariance.md#22_caps/16_covariance::lem::deficit) its expectation is $O(D_*^4 n\tau d)$. Markov's inequality gives the probability assertion, since $D_*^4 n\tau s_0^{-4}=o(\eta)$.

2. **Centered fluctuation.** Conditional on $\mathcal C_{i-1},G_i,D_i$ the input $W_i-Z_i$ has covariance $T_i$. For a linear measurement $\mathcal M$ its expected squared output is $\operatorname{Tr}(\mathcal M^*\mathcal M T_i)$.

   Thus the two positive contributions from [estimates](16_covariance.md#22_caps/16_covariance::lem::estimates) can be bounded separately. On $T_i^{(1)}$ use rank $\le r_b d$ and operator norm $\le D_*^2/\tau$ of the displayed measurement. Cauchy–Schwarz on the operators gives a contribution, after expectation, of at most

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

   by independence. Use $\mathcal T_i\le\Lambda^{-1}I+R_i$ from [cuts](13_measurements.md#22_caps/13_measurements::lem::cuts). The identity term uses the rank $r_bd$ and norm bound $D_*^2$. The term $R_i$ first meets the projection $F_i\otimes I$, with trace after compression $\operatorname{tr}(F_i Q_i)\le2d/\Lambda$. The two terms give at most

   $$
                           e^{O(W)}(r_b+2)d/\Lambda .
   $$

   This bounds the main term after the move. A factor two in combining it with the move error is harmless.

3. **Replacing the product.** For $G_i$ the group value is in $V_{2Nr}$ by [local_law](10_translates.md#22_caps/10_translates::lem::local_law). The other factors in $A_i$ have values in $V_{r_*}$ by [prepare](14_phase_samples.md#22_caps/14_phase_samples::lem::prepare) and the length bounds in [input](14_phase_samples.md#22_caps/14_phase_samples::def::input). Hence the group product is in $V_{R_l}$, since $n(4Nr+2r_*)\le R_l$.

   Its model differs from $A_1\cdots A_n$ in operator norm by at most $O(nNP^{-C}+nP^{-90})\le P^{-80}$ by multiplication along prefixes. Removing the exact suffix preserves this error. The further squared error in the estimate has expectation bounded by $P^{-160}D_*^4\tau^{-2}\mathbb E\|U_i\|_2^2\le P^{-150}d$, by [estimates](16_covariance.md#22_caps/16_covariance::lem::estimates) and $\mathcal H=o(\log P)$.

   All squared errors above for estimating $H_i'D_i$ sum to $o(\eta s_0^6 d)$ by the choice of $C_{\rm old}$ and [comparisons](1_windows.md#22_caps/1_windows::lem::comparisons). The triangle inequality in mean square and Markov's inequality prove the result. $\blacksquare$

---

<a id="22_caps/17_decoding::lem::list"></a>`lem::list` << [def::procedure](#22_caps/17_decoding::def::procedure), [9_commuting/3_information::def::information](../9_commuting/3_information.md#9_commuting/3_information::def::information)

**Lemma (Many labels in one ball).**
There is a position $i$, a realization $H'$ of $H_i'$ with $\|H'-H_i^0\|_2\le s_0^2\sqrt d$, and $\mathcal A_0\subseteq\mathcal A_{1,i}$ such that

$$
             h(\mathcal A_0)\ge(1-\eta)b_{\mathcal A},
$$

and all the signals $H'D_{x_{*,i}}^*D_x$, $x\in\mathcal A_0$, lie in a common Hilbert–Schmidt ball of radius $s_0^3\sqrt d$.

**Proof.**
Write $\mathbf x=(x_1,\ldots,x_n)$ and let $\mathcal O$ consist of the observations in [recover](#22_caps/17_decoding::lem::recover). The first, public choices are independent of $\mathbf x$. The group product takes at most $|V_{R_l}|$ values, of log size at most $3f$. The discrete records have entropy at most $nh_0$ by the chain rule.

Conditional on the public choices, product, labels and records, the Gaussian noises retain their original independent laws, since none of these data uses the noises. In each noisy block observation the signal, aggregated over that position, has squared norm at most $d$, by unitarity. The Gaussian estimate of [Gaussian](../9_commuting/3_information.md#9_commuting/3_information::lem::Gaussian) applied to the concatenated real and imaginary entries with variance $\sigma_n^2/2$ gives

$$
               \mathsf I(\mathbf x;\mathcal O)
                    \le 3 f+n h_0+n d/\sigma_n^2
                    =3 f+o(f).
$$

Here $C_{\rm rec}$ was taken large and $\log(d/f)=o(W)$.

If the conclusion fails then for the realized suffix and observations at position $i$ the estimate of [recover](#22_caps/17_decoding::lem::recover) supplies a list of candidate labels of size less than $\exp((1-\eta)b_{\mathcal A})$.

Use the empty list if $H_i'$ fails its required bound, and otherwise take every candidate in the indicated ball about the estimate. The realized label lies in this list except with probability $o(\eta)$, uniformly in $i$. Giving the indicator of failure and applying [calculus](../9_commuting/3_information.md#9_commuting/3_information::lem::calculus) yields

$$
       \mathsf H(x_i\mid\mathcal O,x_{i+1},\ldots,x_n)
                  \le\log2+(1-\eta)b_{\mathcal A}+o(\eta)b_{\mathcal A} .
$$

Each independent label has entropy at least $b_{\mathcal A}-o(\eta b_{\mathcal A})$. The chain rule in reverse order would therefore give $\mathsf I(\mathbf x;\mathcal O)\ge(1-o(1))n\eta b_{\mathcal A}$. But

$$
               n\eta b_{\mathcal A}\ge(1-o(1))(100/3)\,f K^{.6t}
$$

by [windows](1_windows.md#22_caps/1_windows::def::windows) and [input](14_phase_samples.md#22_caps/14_phase_samples::def::input). This contradicts the upper bound. $\blacksquare$

---

<a id="22_caps/17_decoding::prop::concentration"></a>`prop::concentration` << [def::procedure](#22_caps/17_decoding::def::procedure)

**Proposition (Control of the low subspace).**
There are a measurement with its cuts $R,Q,E_h,F$ as above and $\mathcal A_0\subseteq\mathcal A_1$ of log size at least $(1-\eta)b_{\mathcal A}$ such that every $u\in(\partial\mathcal A_0)^{\lceil e^{C_s W}\rceil}$ satisfies

$$
 \begin{aligned}
     \|[R,\widehat{\pi(u)}]_{\rm add}\|_2+
        \|[E_h,\pi(u)]_{\rm add}\|_2
                          &\le e^{-\mathcal L_{1.62}}\sqrt d ,\\
               \|F V(\pi(u)-I)\|_2 &\le e^{-C_m W}\sqrt d .
 \end{aligned}
$$

These cuts also have the arbitrary restriction and distribution assertions of [shifts](13_measurements.md#22_caps/13_measurements::lem::shifts).

**Proof.**
Take the position and set from [list](#22_caps/17_decoding::lem::list) and use its cuts. For $x\in\mathcal A_0$ put $D(x)=D_{x_{*,i}}^*D_x$, and choose $D_0=D(x_0)$ with $x_0\in\mathcal A_0$. Set

$$
                T_0=\mathbf1_{[s_0,\infty)}(|H'|),\qquad
                               T'=D_0^*T_0D_0 .
$$

The common ball gives $\|T_0(D(x)-D_0)\|_2\le2s_0^2\sqrt d$ by the definition of the spectral projection. Hence $\|T'(D_0^*D(x)-I)\|_2\le2s_0^2\sqrt d$. For unitaries $A,B$ and a fixed operator $J$,

$$
          \|J(AB-I)\|_2\le\|J(A-I)\|_2+\|J(B-I)\|_2,\qquad
          \|J(A^*-I)\|_2=\|J(A-I)\|_2 .
$$

Apply this to the differences via the common anchor, then to products. All model replacements cost $O(e^{C_sW}P^{-100})\sqrt d$ in total. Thus

$$
             \|T'(\pi(u)-I)\|_2
                        \le 6e^{C_sW}s_0^2\sqrt d.
$$

Each unitary label difference in $\mathcal A_{1,i}$, including $D_0$, has the commutator estimates of [cuts](13_measurements.md#22_caps/13_measurements::lem::cuts). Telescoping and the same model replacements give the first inequality of the proposition, using $\|R\|_2\le\sqrt{\beta d}$, $\beta=3\Lambda^2$. By [prepare](14_phase_samples.md#22_caps/14_phase_samples::lem::prepare), $D_0$ nearly commutes with $V'$ as well. Since it preserves every block, $\mathcal L'$ commutes with conjugation by $D_0$ and is a contraction in Hilbert–Schmidt norm. We obtain

$$
             \|[H_i^0,D_0]_{\rm add}\|_2\le e^{-\mathcal L_{1.62}}\sqrt d
$$

by expanding the product with $(V')^*,F,V'$.

The projection $T'$ is block diagonal and vanishes outside the retained blocks, since $H'$ has these properties. With $V'=V'\Pi'$ we get

$$
 \begin{aligned}
         \|F V'(I-T')\|_2^2
              &=\operatorname{tr}(H_i^0(I-T'))\\
              &\le\sqrt d\,\|H_i^0(I-T_0)\|_2+e^{-\mathcal L_{1.62}}d
                 \le 2s_0d .
 \end{aligned}
$$

Indeed $H_i^0$ differs from $H'$ by at most $s_0^2\sqrt d$ in Hilbert–Schmidt norm, and $\|H'(I-T_0)\|\le s_0$. Split the input through $T'$ and $I-T'$, and restore the deleted blocks of total rank $\le de^{-C_{\rm del}W}$. This bounds the second norm of the proposition by

$$
        \big(6D_* e^{C_s W}s_0^2+2\sqrt{2s_0}
                                +2D_* e^{-C_{\rm del}W/2}\big)\sqrt d
                   \le e^{-C_m W}\sqrt d .
$$

The distribution and further restrictions use the same fixed measurement by [shifts](13_measurements.md#22_caps/13_measurements::lem::shifts). $\blacksquare$
