---
namespace: 13_charges/2_labels
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/2_quotients.md
  - 1_channels.md
---

# Entropy from a family of labels

A position in an ordered sequence will use a coherent superposition of conjugations. The entropy of its marginal and the entropy gained under further averaging can be compared separately with two products on the same matrix space. A second state with small coefficients will give a lower bound on the sum. All estimates along a sequence hold for sufficiently large indices, uniformly over its chosen positions.

---

<a id="13_charges/2_labels::def::coherent"></a>`def::coherent` << [13_charges/1_channels::def::products](1_channels.md#13_charges/1_channels::def::products), [13_charges/1_channels::def::channel](1_channels.md#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Definition (Coherent conjugations).**
For $k\ge2$ and $d$-dimensional unitaries $X_a,Y_e$ with $1\le a,e\le k$, let $L=\mathbb C^k$ have orthonormal basis $|a\rangle$. Use the matrix registers $A=\mathbb C^d$ and $B=\overline A$ of [products](1_channels.md#13_charges/1_channels::def::products). Put

$$
 \begin{aligned}
 R_a&=X_a^\#,&
 V&=k^{-1/2}\sum_a |a\rangle\otimes R_a ,\\
 R_{e,a}&=(Y_e^*X_aY_e)^\#,&
 V_e&=k^{-1/2}\sum_a |a\rangle\otimes R_{e,a},\\
 W_{e,ba}&=R_{e,b}^* R_{e,a}.
 \end{aligned}
$$

The maps $V,V_e$ are isometries from $A\otimes B$ to $L\otimes A\otimes B$, since the $R$ matrices are unitary and the labels are orthonormal. Given a state $\rho$ on $A\otimes B$ and a random unitary $G_0$ on $A$, define states on $L\otimes A$ by

$$
     \Omega=\operatorname{Tr}_B(V\rho V^*),\qquad
     \bar\Omega=\mathbb E\,\widehat G_0^*\Omega\widehat G_0,
          \qquad \widehat G_0=I_L\otimes G_0 .
$$

The partial trace over $B$ keeps the label register. In particular the block of $\Omega$ in row $b$ and column $a$ is $k^{-1}\operatorname{Tr}_B(R_b\rho R_a^*)$, also when $a\ne b$.

---

<a id="13_charges/2_labels::as::ordered"></a>`as::ordered` << [def::coherent](#13_charges/2_labels::def::coherent), [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), [13_charges/1_channels::def::products](1_channels.md#13_charges/1_channels::def::products)

**Assumption (Ordered families on the original space).**
Fix one original model $\pi_*$ of dimension $d$, with error at most $\epsilon=P^{-10^7}$. At each index of the sequence of groups take an arbitrary finite ordered list of $s=O(W)$ positions. For a nonempty list suppose

$$
          H_1\ge\cdots\ge H_s\ge H_{s+1}=1,\qquad H_1\le G,\qquad
          D_i\triangleleft H_i,\qquad N_i=C_{H_i}(D_i)
            \quad(1\le i\le s).
$$

The final trivial group just encodes an empty suffix. At position $i$ fix $k_i\ge2$ labels $x_{ia}$ and $k_i$ conjugators $y_{ie}$, all in $H_i\cap B_{P^{100}}$. The indices $a,e$ each run from $1$ through $k_i$. Require

$$
 \begin{gathered}
  [x_{ia},H_{i+1}]\subseteq N_i,\qquad
  [x_{ja},D_i]=1\quad(j<i,\ 1\le a\le k_j),\\
  \min_i k_i\longrightarrow\infty,\qquad
  \max_i k_i=P^{o(1)} .
 \end{gathered}
$$

The first commutator condition means that each commutator with an element of $H_{i+1}$ lies in $N_i$. At each position take a law on $u\in D_i\cap B_{P^{600000}}$ giving the following state on $A\otimes B$ and bound, with $A=\mathbb C^d$ and $B=\overline A$.

$$
 \rho_i=\mathbb E_u|\pi_*(u)\rangle\langle\pi_*(u)|,\qquad
 \|L_h\rho_i L_h^*-\rho_i\|_1\le P^{-50}
       \quad(h\in H_i\cap B_{P^{112}}),\qquad
 L_h=\pi_*(h)^\# .
$$

All small quantities are uniform over the positions, with limits on indices having nonempty lists.

With these data fixed, use the two random products<sup>[products](1_channels.md#13_charges/1_channels::def::products)</sup> with $X_{ia}=\pi_*(x_{ia})$ and $G_i(g)=\pi_*(g)$. At position $i$ choose the law of $g_i$ by [translation](1_channels.md#13_charges/1_channels::lem::translation) in $H_i$. Take the $\alpha_i$ and $g_i$ independently over both families and all positions. The law defining $\rho_i$ has already been averaged out.

When discussing position $i$, omit its subscript on $k,\rho,x_a,y_e,X_a$. Take $Y_e=\pi_*(y_e)$ and use [coherent](#13_charges/2_labels::def::coherent) with $G_0=G_i$. The independent classical index $\alpha_i$ selects a matrix in the random product. All $k$ indices occur together in $V$.

---

<a id="13_charges/2_labels::lem::prefix"></a>`lem::prefix` << [as::ordered](#13_charges/2_labels::as::ordered), [def::coherent](#13_charges/2_labels::def::coherent), [13_charges/1_channels::def::products](1_channels.md#13_charges/1_channels::def::products), [13_charges/1_channels::def::channel](1_channels.md#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (The prefix and the first entropy difference).**
At every position we have

$$
 \begin{gathered}
     \operatorname{Tr}_L\Omega=I_A/d,\qquad
     \Omega,\bar\Omega\preceq I/d,\\
     0\le S(\Omega)-\log d
           \le\Delta_{N,i}+2d^3 P^{-1}\log(eP).
 \end{gathered}
$$

**Proof.**

1. **Complementary states.** Both marginals of $\rho$ are normalized identities by [products](1_channels.md#13_charges/1_channels::def::products). Tracing out $L$ replaces $V\rho V^*$ by the average of $R_a\rho R_a^*$. These conjugations act separately on the two registers, so the marginal on $A$ stays $I_A/d$.

   With $p_u$ the weights of the chosen law for $\rho$, take a register $F$ with orthonormal labels $|u\rangle$ and put

   $$
    \begin{aligned}
    \psi&=\sum_u\sqrt{p_u}\,|\pi_*(u)\rangle\otimes|u\rangle,\qquad
    \Theta=\operatorname{Tr}_A(\psi\psi^*),\\
    \Theta_a&=(\bar X_a\otimes I_F)\Theta(\bar X_a^*\otimes I_F).
    \end{aligned}
   $$

   Orthogonality gives $\operatorname{Tr}_F(\psi\psi^*)=\rho$. Thus $\Theta$ is a state on $B\otimes F$ with marginal $I_B/d$ on $B$. By [marginal](1_channels.md#13_charges/1_channels::lem::marginal) its nonzero spectrum is that of the marginal of $\psi$ on $A$, namely $d$ copies of $1/d$. In particular $S(\Theta_a)=\log d$.

   In $(V\otimes I_F)\psi$ the marginal on $L\otimes A$ is $\Omega$. On the complementary registers $B\otimes F$ it is $\mathbb E_a\Theta_a$ for uniform $a$. Indeed tracing out $L$ removes the terms with distinct indices, and tracing out $A$ removes conjugation there by each $X_a$. The two marginals have the same nonzero spectrum by [marginal](1_channels.md#13_charges/1_channels::lem::marginal). As each $\Theta_a\preceq I/d$, this proves $\Omega\preceq I/d$ and hence the same bound for $\bar\Omega$. It gives

   $$
       \chi(a\mapsto\Theta_a)=S(\Omega)-\log d\ge0
   $$

   by [processing](1_channels.md#13_charges/1_channels::lem::processing).

2. **Action of the prefix.** By [ordered](#13_charges/2_labels::as::ordered) every earlier label commutes with every $u$ in the law defining $\rho$. The local product rule<sup>[model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)</sup> in the original domain<sup>[ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient)</sup> gives

   $$
     \|X_{ja}\pi_*(u)-\pi_*(u)X_{ja}\|\le2\epsilon\quad(j<i)
   $$

   since the two orders have length at most $P^{100}+P^{600000}$. Commuting through the product one factor at a time costs at most $2s\epsilon$. For any realization of $M_i$, orthogonality of the original $u$ labels now gives

   $$
    \begin{aligned}
       \|(M_i^\#\otimes I_F)\psi-\psi\|^2
        &=\sum_u p_u d^{-1}
              \|M_i\pi_*(u)-\pi_*(u)M_i\|_2^2\\
        &\le4s^2\epsilon^2 .
    \end{aligned}
   $$

   Here $d^{-1}\|T\|_2^2\le\|T\|^2$. Taking pure state projections costs at most twice the vector difference by [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement). Taking the partial trace over $A$ contracts trace norm by [processing](1_channels.md#13_charges/1_channels::lem::processing), and removes the conjugation on $A$. We obtain

   $$
     \|(\bar M_i\otimes I_F)\Theta(\bar M_i^*\otimes I_F)-\Theta\|_1
                \le4s\epsilon .
   $$

3. **A fixed channel.** We can now restrict $F$ to the support of its marginal in $\psi$. This has dimension at most $d^2$ by the complementary spectrum on $A\otimes B$. The vector lies in the restricted tensor product since the squared norm projected onto the discarded part is zero. All the operations on $A,B$ preserve this restriction.

   Use [marginal](1_channels.md#13_charges/1_channels::lem::marginal) with target $\Theta$ on $B\otimes F$. For the first ensemble of [increments](1_channels.md#13_charges/1_channels::lem::increments) the output at $a$ is

   $$
      \mathbb E_{M_i}
      (\overline{X_aM_i}\otimes I_F)\Theta
                    ((\overline{X_aM_i})^*\otimes I_F).
   $$

   This is within $4s\epsilon\le P^{-1}$ of $\Theta_a$ in trace norm, using $s=O(W)$ and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). The output information is at most $\Delta_{N,i}$ by [processing](1_channels.md#13_charges/1_channels::lem::processing). The comparison in [continuity](1_channels.md#13_charges/1_channels::lem::continuity) on the space of dimension at most $d^3$ proves the upper bound. $\blacksquare$

---

<a id="13_charges/2_labels::lem::suffix_action"></a>`lem::suffix_action` << [as::ordered](#13_charges/2_labels::as::ordered), [def::coherent](#13_charges/2_labels::def::coherent), [13_charges/1_channels::def::products](1_channels.md#13_charges/1_channels::def::products), [13_charges/1_channels::def::channel](1_channels.md#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (The suffix and the second entropy difference).**
For every position and every realization of $Z_{i+1}$,

$$
 \begin{gathered}
   \|\widehat Z_{i+1}^*\Omega\widehat Z_{i+1}-\Omega\|_1
         \le P^{-50}+(16+2s)\epsilon ,\\
   0\le S(\bar\Omega)-S(\Omega)
          \le\Delta_{H,i}+2kdP^{-1}\log(eP).
 \end{gathered}
$$

**Proof.**
Use the original group word $h=g_s\cdots g_{i+1}$, with $h=1$ for the empty suffix. By the nesting in [ordered](#13_charges/2_labels::as::ordered) and the radius from [translation](1_channels.md#13_charges/1_channels::lem::translation),

$$
    h\in H_{i+1},\qquad |h|\le s P^{110}\le P^{112},\qquad
    \|Z_{i+1}-U\|\le s\epsilon,\qquad U=\pi_*(h).
$$

Indeed $s=O(W)$ satisfies the length bound by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), and the original product rule<sup>[model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient)</sup> applies at each prefix.

By the first commutator condition in [ordered](#13_charges/2_labels::as::ordered), for every $a$ the elements $hx_a,x_a h$ agree modulo $N_i$, the kernel of the conjugation action of $H_i$ on $D_i$. They therefore act identically on each $u$ in the support of the law defining $\rho$. The two words

$$
                  h x_a u x_a^{-1}h^{-1},\qquad
                  x_a h u h^{-1} x_a^{-1}
$$

have all prefixes within length $P^{600000}+2P^{112}+2P^{100}<P^{10^7}$. Since the model preserves inversion, each five-factor matrix product differs from the model value of the common group element by at most $4\epsilon$. On the normalized matrix vectors this gives

$$
    \|(U^\# R_a-R_a U^\#)|\pi_*(u)\rangle\|\le8\epsilon .
$$

Apply this estimate to the full superposition in [coherent](#13_charges/2_labels::def::coherent). For each $u$ the squared distance between $(I_L\otimes U^\#)V|\pi_*(u)\rangle$ and $VU^\#|\pi_*(u)\rangle$ is the average over $a$ of the squared distances just bounded. Thus the corresponding pure states differ by at most $16\epsilon$ in trace norm by [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement). Averaging over $u$ and then using the assumed invariance of $\rho$ yields

$$
 \begin{aligned}
 &\|(I_L\otimes U^\#)V\rho V^*(I_L\otimes U^\#)^*-V\rho V^*\|_1\\
 &\hspace{2em}\le16\epsilon+\|V(U^\#\rho(U^\#)^*-\rho)V^*\|_1
                \le16\epsilon+P^{-50}.
 \end{aligned}
$$

Trace out $B$ by [processing](1_channels.md#13_charges/1_channels::lem::processing). This leaves conjugation by $\widehat U$ on $\Omega$, and the inverse conjugation has the same error by unitary invariance. For the replacement by $Z=Z_{i+1}$ use

$$
 \begin{aligned}
 \|\widehat Z^*\Omega\widehat Z-\widehat U^*\Omega\widehat U\|_1
 &\le\|(\widehat Z-\widehat U)^*\Omega\widehat Z\|_1
       +\|\widehat U^*\Omega(\widehat Z-\widehat U)\|_1\\
 &\le2\|Z-U\|\|\Omega\|_1\le2s\epsilon ,
 \end{aligned}
$$

by trace norm duality<sup>[measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement)</sup>. The resulting bound is at most $P^{-1}$ for large indices. Since $\operatorname{Tr}_L\Omega=I_A/d$ by [prefix](#13_charges/2_labels::lem::prefix), the entropy estimate follows from [suffix](1_channels.md#13_charges/1_channels::lem::suffix) with $\delta=P^{-1}$. $\blacksquare$

---

<a id="13_charges/2_labels::lem::weighted"></a>`lem::weighted` << [as::ordered](#13_charges/2_labels::as::ordered), [def::coherent](#13_charges/2_labels::def::coherent), [13_charges/1_channels::def::products](1_channels.md#13_charges/1_channels::def::products), [13_charges/1_channels::def::channel](1_channels.md#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Weighted trace bound).**
At a position suppose that a single state $\sigma$ on $A\otimes B$ and a positive semidefinite $E$ satisfy, for $C\ge1$,

$$
      \sigma\preceq C\rho+E,\qquad
      |\operatorname{tr}(\sigma W_{e,ba}^* W_{e',ba})|
            \le1/k \quad(a\ne b,\ e\ne e').
$$

If $S(\bar\Omega)-\log d\le\eta\log k$ for $\eta\ge0$, then

$$
  1-2C\eta-C(P^{-5}+P^{-50})-\operatorname{tr}E
       \le \sqrt{3C/\sqrt k+3\operatorname{tr}E}+3kP^{-5}.
$$

**Proof.**

1. **Mass on a small projection.** By [prefix](#13_charges/2_labels::lem::prefix) we have $\Omega\preceq I/d$. Use [cut](1_channels.md#13_charges/1_channels::lem::cut) for $H_i$ and the law in [coherent](#13_charges/2_labels::def::coherent). The resulting positive contraction $Q'$ on $L\otimes A$ satisfies

   $$
     \operatorname{tr}Q'\le d\sqrt k,\qquad
     \operatorname{tr}(Q'\Omega)\ge1-2\eta,\qquad
     \|Q'\widehat U-\widehat U Q'\|\le P^{-5}
          \quad(U=X_a\ \text{or}\ Y_e).
   $$

   Put $T=Q'\otimes I_B$ and $A_e=V_e^*TV_e$. Each $A_e$ is a positive contraction. With $B_e=Y_e^\#$ the identities

   $$
     V_e=(I_L\otimes B_e^*)V B_e,\qquad
     \operatorname{tr}(\rho V^* T V)=\operatorname{tr}(Q'\Omega)
   $$

   follow from the action on matrix vectors<sup>[products](1_channels.md#13_charges/1_channels::def::products)</sup> and the partial trace. Since $T$ acts trivially on $B$, conjugation by $I_L\otimes B_e$ changes $T$ in norm by at most $P^{-5}$. Conjugation by $B_e$ changes $\rho$ in trace norm by at most $P^{-50}$ by [ordered](#13_charges/2_labels::as::ordered), since $|y_e|\le P^{100}$.

   A trace against a state has modulus at most the operator norm of the test. Testing a difference of states against a contraction costs at most its trace norm, by duality<sup>[measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement)</sup>. Since $V$ is isometric, the two changes together give

   $$
    \begin{aligned}
    \operatorname{tr}(\rho A_e)
       &=\operatorname{tr}\big(B_e\rho B_e^* V^*
            (I_L\otimes B_e)T(I_L\otimes B_e^*)V\big)\\
       &\ge 1-2\eta-P^{-5}-P^{-50}.
    \end{aligned}
   $$

   Apply $\sigma\preceq C\rho+E$ to the positive complement $I-A_e$. The trace of the product of two positive semidefinite matrices is nonnegative by inserting a square root on both sides of one of them. It follows that

   $$
    \begin{aligned}
       \operatorname{tr}(\sigma A_e)
       &\ge1-C\operatorname{tr}(\rho(I-A_e))-\operatorname{tr}E\\
       &\ge1-2C\eta-C(P^{-5}+P^{-50})-\operatorname{tr}E .
    \end{aligned}
   $$

2. **Averaging the blocks.** Write $Q'_{ba}$ for the block in row $b$ and column $a$ and $T_{ba}=Q'_{ba}\otimes I_B$. Set $F_{ba}=k^{-1}\sum_e W_{e,ba}$. The block expansion is

   $$
        A_e=k^{-1}\sum_{a,b}R_{e,b}^* T_{ba} R_{e,a}.
   $$

   Each $Q'_{ba}$ commutes with $X_b,Y_e$ up to $P^{-5}$ in norm by taking the corresponding block of the preceding commutators. The same estimates hold for the inverse unitaries by multiplication on the left and right by their inverses. On $A$, the action in $R_{e,b}^*$ is $Y_e^* X_b^* Y_e$, and its action on $B$ commutes with $T_{ba}$. Moving $R_{e,b}^*$ to the right of $T_{ba}$ therefore costs at most $3P^{-5}$ per term. Averaging uniformly over $e$ gives

   $$
    \left|\mathbb E_e\operatorname{tr}(\sigma A_e)
       - k^{-1}\sum_{a,b}\operatorname{tr}(\sigma T_{ba} F_{ba})\right|
                    \le3kP^{-5}.
   $$

   Here the same $e$ occurs on both sides of each block, and every term uses the same state $\sigma$. For $a=b$ we have $F_{aa}=I$. For $a\ne b$ unitarity and the coefficient bound yield

   $$
    \operatorname{tr}(\sigma F_{ba}^*F_{ba})
      =k^{-2}\sum_{e,e'}\operatorname{tr}(\sigma W_{e,ba}^* W_{e',ba})
      \le k^{-2}\big(k+k(k-1)/k\big)\le2/k .
   $$

   Thus $\sum_{a,b}\operatorname{tr}(\sigma F_{ba}^*F_{ba})\le3k$.

3. **The other square sum.** By self-adjointness and $0\preceq Q'\preceq I$,

   $$
        \sum_{a,b}T_{ba}T_{ba}^*
            =(\operatorname{Tr}_L\big((Q')^2\big))\otimes I_B
            \preceq kI .
   $$

   Its trace against $\rho$ equals $\operatorname{tr}((Q')^2)/d$ because the $A$ marginal is $I_A/d$. Therefore

   $$
    \sum_{a,b}\operatorname{tr}(\sigma T_{ba}T_{ba}^*)
           \le \frac{C}{d}\operatorname{tr}((Q')^2)+k\operatorname{tr}E
           \le C\sqrt k+k\operatorname{tr}E .
   $$

   Use Cauchy–Schwarz in the direct sum of matrix Hilbert spaces, pairing $T_{ba}^*\sqrt\sigma$ with $F_{ba}\sqrt\sigma$. This gives

   $$
    \left|k^{-1}\sum_{a,b}\operatorname{tr}(\sigma T_{ba}F_{ba})\right|
      \le k^{-1}\sqrt{(C\sqrt k+k\operatorname{tr}E)\,3k}
      =\sqrt{3C/\sqrt k+3\operatorname{tr}E}.
   $$

   Combining this upper bound with the expansion and the lower bound for each $e$ proves the claim. $\blacksquare$

---

<a id="13_charges/2_labels::prop::labels"></a>`prop::labels` << [as::ordered](#13_charges/2_labels::as::ordered), [def::coherent](#13_charges/2_labels::def::coherent), [13_charges/1_channels::def::products](1_channels.md#13_charges/1_channels::def::products), [13_charges/1_channels::def::channel](1_channels.md#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Proposition (Sum over ordered labels).**
Under [ordered](#13_charges/2_labels::as::ordered), suppose that for some fixed $C\ge1$ we can choose at each position a state $\sigma_i$ and a matrix $E_i\succeq0$ with

$$
 \sigma_i\preceq C\rho_i+E_i,\qquad
 \operatorname{tr}E_i=o(1),\qquad
 |\operatorname{tr}(\sigma_i W_{e,ba}^*W_{e',ba})|\le1/k_i
                    \quad(a\ne b,\ e\ne e')
$$

uniformly, where $W_{e,ba}$ refers to position $i$. Then for all sufficiently large indices,

$$
      \Delta_{N,i}+\Delta_{H,i}\ge\frac{\log k_i}{20C}
             \quad(1\le i\le s),\qquad
      \sum_{i=1}^s\log k_i\le80C\log d=O(W).
$$

**Proof.**
An empty list has zero sum. On nonempty lists set $\eta=1/(10C)$. If $S(\bar\Omega)-\log d\le\eta\log k_i$ at any position, [weighted](#13_charges/2_labels::lem::weighted) gives a left side $4/5-o(1)$ and right side $o(1)$, since $\min_i k_i\to\infty$, $\max_i k_i=P^{o(1)}$ and $\max_i\operatorname{tr}E_i\to0$. Thus uniformly at every position,

$$
 \begin{aligned}
 \eta\log k_i
   &< S(\bar\Omega)-\log d\\
   &=\big(S(\Omega)-\log d\big)+\big(S(\bar\Omega)-S(\Omega)\big)\\
   &\le\Delta_{N,i}+\Delta_{H,i}
       +2(d^3+k_i d)P^{-1}\log(eP),
 \end{aligned}
$$

using [prefix](#13_charges/2_labels::lem::prefix) and [suffix_action](#13_charges/2_labels::lem::suffix_action). The error is $o(1)$ uniformly since $d\le Y^2=P^{o(1)}$ by the original bounds<sup>[ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack)</sup>. It is eventually less than $\eta\log k_i/2$. This proves the first inequality. By [increments](1_channels.md#13_charges/1_channels::lem::increments) the two sums on the same space total at most $4\log d$. Multiplication by $20C$ gives the result since $\log d\le2W\log 2$. $\blacksquare$
