---
namespace: 13_charges/5_commuting
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../10_scales/1_parameters.md
  - ../10_scales/2_mother.md
  - ../11_residuals/1_generation.md
  - ../11_residuals/2_quotients.md
  - 1_channels.md
  - 4_test_words.md
---

# Counting steps with commuting residual subgroups

We first estimate one entropy increase on the original matrix space with an additional register for the tests. Then a centralization condition in each quotient produces genuinely commuting subgroups in the original group. This permits summation with a single random product.

---

<a id="13_charges/5_commuting::lem::entropy_gain"></a>`lem::entropy_gain` << [13_charges/4_test_words::as::test_group](4_test_words.md#13_charges/4_test_words::as::test_group), [13_charges/1_channels::def::products](1_channels.md#13_charges/1_channels::def::products), [13_charges/1_channels::def::channel](1_channels.md#13_charges/1_channels::def::channel), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Entropy from one subgroup).**
Under the test group assumptions there are $x_1,\ldots,x_k\in F^{P^{50}}$ with the following property. Let $e_1,\ldots,e_k$ be the standard basis of the label register $\mathbb C^k$. Write $X_a=U_{x_a}$ and set

$$
 Vv=\frac1{\sqrt k}\sum_a e_a\otimes X_a v,\qquad
 \Omega=VV^*/d,\qquad \widehat U=I_k\otimes U .
$$

Then $V$ is an isometry, $\Omega$ has marginal $I/d$ on $\mathbb C^d$, and $S(\Omega)=\log d$. For $g$ drawn in $L$ with the law of [translation](1_channels.md#13_charges/1_channels::lem::translation), put $\bar\Omega=\mathbb E_g\widehat U_g^*\Omega\widehat U_g$. Then

$$
            S(\bar\Omega)-\log d>\eta\log k,\qquad
            \eta=\frac1{10C_1}.
$$

**Proof.**
Choose the matrix $B$, the law $\nu$ and the tests $x_a$ from [test_words](4_test_words.md#13_charges/4_test_words::prop::test_words). Orthogonality of the labels gives $V^*V=k^{-1}\sum_a X_a^*X_a=I$. Thus $\Omega$ is a rank $d$ projection divided by $d$, with entropy $\log d$. The sum of its diagonal blocks is $(kd)^{-1}\sum_a X_a X_a^*=I/d$.

Suppose that $S(\bar\Omega)-\log d\le\eta\log k$. Since $\Omega\preceq I/d$ and $k\ge2$ for large indices, apply [cut](1_channels.md#13_charges/1_channels::lem::cut) in $L$. It gives a matrix $Q'$ on $\mathbb C^k\otimes\mathbb C^d$ with

$$
 \begin{gathered}
  0\preceq Q'\preceq I,\qquad
  \operatorname{tr}Q'\le d\sqrt k,\qquad
  \operatorname{tr}(Q'\Omega)\ge 1-2\eta,\\
  \|[Q',\widehat U_x]_{\rm add}\|\le P^{-5}
              \qquad(x\in L\cap B_{P^{100}}).
 \end{gathered}
$$

In particular this holds for every $x_a$ and every $y$ in the support of $\nu$, since $F^{P^{50}}\subseteq B_{P^{60}}$ by [test_group](4_test_words.md#13_charges/4_test_words::as::test_group).

For each such $y$ define

$$
       V_y=\widehat U_y^* V U_y,\qquad
       A_y=V_y^*Q' V_y,\qquad B_y=U_y^*B U_y.
$$

We have $0\preceq A_y\preceq I$ and

$$
 \tau(A_y)=\operatorname{tr}(\widehat U_y Q'\widehat U_y^*\Omega)
        \ge 1-2\eta-P^{-5}.
$$

Here the commutator bound controls the change of $Q'$ in operator norm, and $\Omega$ has trace one. Since $\tau(B_y)=1$ and $B_y\preceq C_1 I$,

$$
 \begin{aligned}
  1-\tau(B_y A_y)
     &=\tau\big((I-A_y)^{1/2} B_y (I-A_y)^{1/2}\big)\\
     &\le C_1\tau(I-A_y)\le C_1(2\eta+P^{-5}).
 \end{aligned}
$$

Thus $\tau(B_y A_y)\ge4/5-C_1P^{-5}$ for each $y$, without any commutation assumption on this pair.

Write $Q'_{ba}$ for the block of $Q'$ in row $b$, column $a$, and put $R_{y,a}=U_y^*X_a U_y$. Each block commutes to within $P^{-5}$ with $X_b,U_y$ and their adjoints, by taking blocks in the commutator bound and its version for inverse unitaries. Consequently $\|[Q'_{ba},R_{y,b}^*]_{\rm add}\|\le3P^{-5}$. Expanding in the label basis and then using cyclicity of trace gives

$$
\begin{aligned}
 \tau(B_y A_y)
   &=\frac1k\sum_{a,b}\tau(B_y R_{y,b}^* Q'_{ba} R_{y,a})\\
   &=\frac1k\sum_{a,b}\tau(Q'_{ba} R_{y,b}^* R_{y,a} B_y)
                          +O(C_1 kP^{-5}).
\end{aligned}
$$

Indeed the cost for each summand before division by $k$ is at most $3C_1P^{-5}$. Using the same $y$ in both $B_y$ and $A_y$ gives the identity

$$
             R_{y,b}^* R_{y,a} B_y=U_y^* X_b^* X_a B U_y .
$$

The matrix $Q'$ is fixed when averaging this equality. With the matrices $D'_{ba}$ from [test_words](4_test_words.md#13_charges/4_test_words::prop::test_words) we obtain

$$
 \mathbb E_{y\sim\nu}\tau(B_y A_y)
       =\frac1k\sum_{a,b}\tau(Q'_{ba}D'_{ba})+O(C_1 kP^{-5}).
$$

The blocks satisfy

$$
 \sum_{a,b}\|Q'_{ba}\|_{\rm av}^2
    =\frac{\operatorname{tr}(Q'^2)}d
    \le \frac{\operatorname{tr} Q'}d\le\sqrt k .
$$

Apply Hilbert–Schmidt Cauchy–Schwarz to the arrays of $(Q'_{ba})^*$ and $D'_{ba}$. The sum divided by $k$ is bounded in modulus by $k^{-1}(\sqrt k)^{1/2} O(\sqrt k)=O(k^{-1/4})$. Since $k\to\infty$ and $kP^{-5}=o(1)$, this contradicts the uniform lower bound $4/5-C_1P^{-5}$. $\blacksquare$

---

<a id="13_charges/5_commuting::prop::commuting"></a>`prop::commuting` << [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/1_generation::def::residual](../11_residuals/1_generation.md#11_residuals/1_generation::def::residual), [11_residuals/2_quotients::def::limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Proposition (Counting subgroups outside the small-factor class).**
Use the fixed original model and fix a constant $C>0$. Consider any finite subchain

$$
          G\ge H_1\ge H_1'\ge H_2\ge H_2'\ge\cdots
               \ge H_s\ge H_s',\qquad 0\le s\le CW .
$$

At each selected pair put

$$
 D_i=\mathcal P(H_i),\qquad D_i'=\mathcal P(H_i'),\qquad
 q_i:H_i\longrightarrow Q_i=H_i/C_{H_i}(D_i).
$$

Suppose each $Q_i$ contains a subgroup $K_i$ with

$$
          K_i\notin\mathcal C,\qquad [K_i,q_i(D_i')]=1,
$$

having a generating set whose members have representatives in $H_i\cap B_{P^9}$. Then, uniformly for sufficiently large indices,

$$
                            s\ll W/\ell .
$$

The pairs may omit intervening steps. If a step passes through an intermediate full inverse image, we may use that intermediate subgroup as $H_i$, taking $K_i$ in its quotient and the subsequent subgroup as $H_i'$. Such a step contributes one pair.

If positive numbers $f_i,b_i'$ attached to the selected steps satisfy $b_i'\ge f_i/(4M^3)$, then

$$
              \sum_{i=1}^s\max\{0,\log(f_i/b_i')\}\ll W .
$$

**Proof.**

1. **Lifting the subgroups.** We may assume $s\ge1$. Choose the indicated lifts for a generating set of $K_i$ and let $R_i\le H_i$ be the subgroup they generate. We may include inverses and $1$. Set $L_i=\mathcal P(R_i)$. By [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality),

   $$
      q_i(L_i)=\mathcal P(K_i)\ne1,\qquad
      L_i=\mathcal P(L_i)\le D_i,\qquad D_i'\le D_i .
   $$

   Indeed $K_i/\mathcal P(K_i)\in\mathcal C$, so a trivial residual would contradict $K_i\notin\mathcal C$. Also $D_i'$ is perfect and $q_i(R_i)=K_i$ centralizes $q_i(D_i')$. By [centralizers](../11_residuals/1_generation.md#11_residuals/1_generation::lem::centralizers), every element of $R_i$ centralizes $D_i'$ in $G$. For $j>i$, monotonicity gives $L_j\le \mathcal P(H_j)\le D_i'$, hence

   $$
                         [L_i,L_j]=1 .
   $$

   This proof only uses the displayed inclusions of original subgroups. In particular a certificate obtained between two successive quotient maps is used in the layer where it holds. If its successor is replaced by a smaller original subgroup, the successor residual can only decrease.

   We have $h(R_i)\le Y$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). By [generation](../11_residuals/1_generation.md#11_residuals/1_generation::lem::generation), $L_i$ has a symmetric generating alphabet $F_i$ containing $1$, whose elements have length at most $Y^{O(1)}$ in the chosen lifts. Their original lengths are at most $P^9Y^{O(1)}\le P^{10}$. This gives [test_group](4_test_words.md#13_charges/4_test_words::as::test_group) for each $L_i,F_i$.

2. **A product on the original space.** Use [entropy_gain](#13_charges/5_commuting::lem::entropy_gain) separately for each $L_i$. Fix the tests and denote the resulting isometry and state by $V_i,\Omega_i$. All use the same $d$-dimensional model and the same $k=\lfloor W^{1/20}\rfloor$. Draw independent $g_i\in L_i$ according to [translation](1_channels.md#13_charges/1_channels::lem::translation), each of length at most $P^{110}$. Form the actual matrix products, in decreasing index order from left to right,

   $$
        G_i=\pi_*(g_i),\qquad Z_{s+1}=I,\qquad Z_i=Z_{i+1}G_i .
   $$

   Take the other family of choices in [products](1_channels.md#13_charges/1_channels::def::products) to be trivial. By [increments](1_channels.md#13_charges/1_channels::lem::increments),

   $$
         \Delta_{H,i}=S(J(Z_i))-S(J(Z_{i+1}))\ge0,\qquad
                       \sum_i\Delta_{H,i}\le 2\log d .
   $$

3. **The action of later factors.** Fix $i$ and write $X_a=\pi_*(x_a)$ for its test matrices. For $j>i$ we have $x_a g_j=g_j x_a$. Their lengths sum to at most $P^{60}+P^{110}$, within the original domain<sup>[ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient)</sup>. Applying the product rule<sup>[model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)</sup> in both orders gives $\|G_j X_a-X_a G_j\|\le2\epsilon$. Moving $X_a$ through the product $Z=Z_{i+1}$ costs at most $2s\epsilon$. Thus for every unit vector $v$,

   $$
       \|(\widehat Z V_i-V_i Z)v\|^2
          =\frac1k\sum_a\|(Z X_a-X_a Z)v\|^2
          \le (2s\epsilon)^2 .
   $$

   The states $\widehat Z\Omega_i\widehat Z^*$ and $\Omega_i$ are the respective averages of the rank-one projections onto corresponding columns of $\widehat Z V_i$ and $V_i Z$. Their trace norm distance is at most $4s\epsilon$ by the unit vector estimate in [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement). Conjugating by $\widehat Z^*$ preserves this distance, so for every possible suffix

   $$
         \|\widehat Z^*\Omega_i\widehat Z-\Omega_i\|_1
                       \le4s\epsilon\le P^{-1}.
   $$

   Here $s\le CW$ and $\epsilon=P^{-10^7}$, making the bound uniform over the chosen subchains.

4. **Summation.** The state $\Omega_i$ has marginal $I/d$ and entropy $\log d$. For $\bar\Omega_i=\mathbb E_{g_i}\widehat G_i^*\Omega_i\widehat G_i$, combine [entropy_gain](#13_charges/5_commuting::lem::entropy_gain) with [suffix](1_channels.md#13_charges/1_channels::lem::suffix) at error $P^{-1}$. This gives

   $$
         \eta\log k < S(\bar\Omega_i)-\log d
              \le \Delta_{H,i}+2kdP^{-1}\log(eP).
   $$

   Here $\eta=\gamma_*/20$ is fixed. By [mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother) and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), $d\le Y^2=P^{o(1)}$, so the error is $o(1)$. Since $\log k=\ell/20+o(1)$, each increment is at least $(\eta/2)\log k$ for sufficiently large indices. Therefore

   $$
             s\le\frac{4\log d}{\eta\log k}\ll \frac W\ell .
   $$

   Finally each positive logarithmic loss is at most $\log(4M^3)=O(\ell)$ by the common [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit). This applies to the loss across a whole step even when the certificate is taken at an intermediate subgroup. Summing gives the second bound. $\blacksquare$
