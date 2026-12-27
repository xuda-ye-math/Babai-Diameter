---
namespace: 30_exclusion/4_entropy
imports:
  - ../1_foundations/1_notation.md
  - ../29_selection/1_data.md
  - ../9_commuting/3_information.md
  - 1_data.md
  - 2_columns.md
  - 3_width.md
---

# Entropy growth for separated columns

Fix an admissible choice and retained blocks<sup>[scales](1_data.md#30_exclusion/1_data::def::scales), [retained](2_columns.md#30_exclusion/2_columns::def::retained)</sup>. An independent left multiplier increases the entropy of a random group element by the information it reveals. A second multiplication controls the mean squared displacement, and the average over conjugates lets us repeat the construction. We use the entropy convention of [information](../9_commuting/3_information.md#9_commuting/3_information::def::information) and the real pairing $(M,Z)=\operatorname{Re}\operatorname{tr}(M^*Z)$.

---

<a id="30_exclusion/4_entropy::lem::center"></a>`lem::center` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Choosing a distribution on separated matrices).**
Suppose $r>0$, $b'\ge10$ and at least $e^{b'}$ matrices $W_x$ lie within Hilbert–Schmidt distance $5r$ of a common matrix $w$, with mutual distances at least $r/2$. Put $\eta=100r^2/b'$. There is a distribution $\mu$ on this finite family with mean $u$ such that

$$
   \mathbb E_\mu\|W_x-u\|_2^2\ge r^2/10,\qquad
   \mathbb E_\mu\exp((W_x-u,Z))\le \exp(\eta\|Z\|_2^2/4)
                                       \quad\text{for every } Z.
$$

**Proof.**
For the uniform law $\nu$, choose $u$ maximizing

$$
               \Phi(u)=\mathbb E_\nu e^{-\|W_x-u\|_2^2/\eta}.
$$

The function is positive and tends to zero at infinity. Weight $\nu$ by the exponential inside the expectation and normalize to a probability $\mu$. The derivative condition gives $u=\mathbb E_\mu W_x$, and $\Phi(u)\ge\Phi(w)\ge e^{-b'/4}$ gives $\max_x\mu(x)\le e^{-3b'/4}$. Thus for independent $x,y$ sampled from $\mu$,

$$
   \mathbb E_\mu\|W_x-u\|_2^2
      =\tfrac12\mathbb E\|W_x-W_y\|_2^2
      \ge (1-e^{-3b'/4})r^2/8\ge r^2/10.
$$

The other inequality follows by expanding $\Phi(u+\eta Z/2)\le\Phi(u)$. $\blacksquare$

---

<a id="30_exclusion/4_entropy::lem::separated"></a>`lem::separated` << [30_exclusion/1_data::def::scales](1_data.md#30_exclusion/1_data::def::scales), [30_exclusion/2_columns::def::retained](2_columns.md#30_exclusion/2_columns::def::retained), [30_exclusion/2_columns::def::columns](2_columns.md#30_exclusion/2_columns::def::columns), [30_exclusion/3_width::def::averaging](3_width.md#30_exclusion/3_width::def::averaging), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Lemma (Ruling out separation).**
Fix a sum $J'$ of retained blocks and $s/100\le r\le 2k^3s$. There is no set $\mathcal X\subseteq V_{v_0}$ with $h(\mathcal X)\ge2b'$ for $b'\gg m/\log k$ satisfying

$$
 \begin{gathered}
   \mathcal C(\pi(x))\le\varepsilon\sqrt d,\qquad r_{J'}(x)\le4r
                             \quad(x\in\mathcal X),\\
   \|(\pi(x)-\pi(y))J'\|_2\ge r\qquad(x\ne y\text{ in }\mathcal X).
 \end{gathered}
$$

**Proof.**

1. **The iteration.** Suppose such a set exists. Start at the constant group element $G_0=1$. Write $D_{J'}(G)=\mathbb E r_{J'}(G)^2$ for a group random variable. For $G=G_i$ we maintain

   $$
    \begin{gathered}
         D_{J'}(G)\le40 i r^2,\qquad w=\mathbb E\pi(G)J',
                    \qquad \bar w=\mathcal P_{J'}(w),\\
         \|w-\bar w\|_2=o(s^2/\sqrt d).
    \end{gathered}
   $$

   Each realization of $G_i$ uses letters in $\mathcal X$ and their inverses of assigned radius $v_0$, and tests and their inverses of assigned radius one. The sum of the radii is at most $2i(v_0+L)$. All these letters satisfy the commutator bound in [average](3_width.md#30_exclusion/3_width::lem::average), also for inverses by unitarity. The conditions hold initially. We construct $G_{i+1}$ for $0\le i<N$, with uniform errors.

2. **Selecting multipliers from the original set.** Both $w,\bar w$ are contractions and $\bar w=J'\bar w J'$. Jensen's inequality gives

   $$
      \|\bar w-J'\|_2^2\le\|w-J'\|_2^2\le40 i r^2 .
   $$

   Take the sum $P_{\rm bad}$ of those $P_j\le J'$ for which $\|P_j(w-I)P_j\|>1/4$. Its rank is at most $640R_b i r^2\le10^9 R_b N k^6s^2$. By [small_columns](3_width.md#30_exclusion/3_width::lem::small_columns) with $\mathcal B=\mathcal X$ we can keep $\mathcal X'\subseteq\mathcal X$ of log size at least $b'$ and of diameter at most $r/10$ on $P_{\rm bad}$, because $v_0<\rho$ and the log loss is $o(b')$. This choice depends only on the law of $G$.

   Set $W_x=\pi(x)w$ for $x\in\mathcal X'$. Then

   $$
             \|W_x-w\|_2\le5r,\qquad
             \|W_x-W_y\|_2\ge r/2\quad(x\ne y).
   $$

   In both bounds one can replace $w$ by $\bar w$ at cost $o(r)$ since $s\le\sqrt d$. For the first use $\bar w=J'\bar w$ and contractivity. For the second the separation on $J'-P_{\rm bad}$ is at least $9r/10$. The associated diagonal blocks of $\bar w$ have least singular value at least $3/4$, so the resulting separation is at least $(3/4)(9r/10)$ before the error.

3. **Information from one multiplier.** Take the law $\mu$, mean $u$ and parameter $\eta$ of [center](#30_exclusion/4_entropy::lem::center). Use independent samples $X_1,X_2$ from $\mu$, both independent of $G$. Form $Y=X_1G$ and observe $Z(Y)=\pi(Y)J'-J'$. Conditional on $X_1$ the mean of $Z(Y)$ is $W_{X_1}-J'$ up to Hilbert–Schmidt error $P^{-D}\sqrt d$, by local multiplication.

   It follows that

   $$
     \begin{aligned}
       \mathbb E(W_{X_1}-u,Z(Y))
          &\ge\mathbb E\|W_{X_1}-u\|_2^2-O(P^{-D}d)
                  \ge r^2/11 ,\\
       \mathbb E\|Z(Y)\|_2^2&\le200(i+1)r^2 .
     \end{aligned}
   $$

   Indeed $P^{-D}d=o(s^2)$, and the second line follows from $r_{J'}(Y)\le4r+r_{J'}(G)+P^{-D}\sqrt d$ and the induction bound.

   For each realization of $Y$ compare the conditional law of $X_1$ given $Y$ to $\mu$ tilted by $\exp(\lambda(W_x-u,Z(Y)))$ and normalized. Nonnegativity of relative entropy<sup>[calculus](../9_commuting/3_information.md#9_commuting/3_information::lem::calculus)</sup> and the exponential estimate in [center](#30_exclusion/4_entropy::lem::center) give, on averaging,

   $$
     \mathsf I(X_1;Y)\ge
         \lambda\mathbb E(W_{X_1}-u,Z(Y))-
                     \frac{\eta\lambda^2}{4}\mathbb E\|Z(Y)\|_2^2 .
   $$

   In detail the relative entropy from the conditional law to $\mu$ equals the relative entropy to the tilted law plus the conditional expectation of the exponent minus the log normalizing factor. The left hand side here is its average. Taking $\lambda=1/(2000(i+1)\eta)$ yields

   $$
         \mathsf H(Y)-\mathsf H(G)
             =\mathsf I(X_1;Y)\gg b'/(i+1).
   $$

   The equality holds since for fixed $X_1$ left multiplication is a bijection.

4. **The independent inverse and the conjugation.** Set $G'=X_2^{-1}Y$. Conditioning on $X_2$ gives $\mathsf H(G')\ge\mathsf H(Y)$. Put $T_0=\mathbb E_\mu\pi(X_1)$ and $C_0'=I-T_0^*T_0\ge0$. By independence, $\mathbb E\pi(G')J'$ is within $2P^{-D}\sqrt d$ of $T_0^* T_0 w$ in Hilbert–Schmidt norm. Use $D_{J'}(G)=2\operatorname{tr}J'-2\operatorname{Re}\operatorname{tr}w$ to obtain

   $$
     \begin{aligned}
        D_{J'}(G')-D_{J'}(G)
           &\le2\operatorname{Re}\operatorname{tr}(C_0'\bar w)+o(s^2)\\
           &\le2\operatorname{tr}(J'C_0'J')+o(s^2)\\
           &=2\mathbb E\|\pi(X_1)J'-T_0J'\|_2^2+o(s^2)
             \le32r^2+o(s^2) .
     \end{aligned}
   $$

   Replacing $w$ by $\bar w$ costs at most $\sqrt d\,\|w-\bar w\|_2$ in the trace. For the second inequality compress $C_0'$ to $J'$ and use $\operatorname{Re}\bar w\le I$ in Hermitian order. For the last inequality the mean gives no greater squared error than $J'$.

   Finally take $G_{i+1}=\omega G'\omega^{-1}$ with independent $\omega$ as in [averaging](3_width.md#30_exclusion/3_width::def::averaging). Again conditioning shows entropy cannot decrease. All radii count at most $2(i+1)(v_0+L)$, and the word $G'$ has the additional room of $2L$ required by [average](3_width.md#30_exclusion/3_width::lem::average). Averaging its two bounds over $G'$ gives the approximation by diagonal blocks with uniform error and at most $o(s^2)$ extra squared displacement. This preserves the induction bounds because $s\le100r$.

   Since $L_{\rm av}<R_*$, [calculus](../9_commuting/3_information.md#9_commuting/3_information::lem::calculus) and summation give

   $$
        3f\ge h(V_{R_*})\ge\mathsf H(G_N)
                \gg b'\log N\gg m\log N/\log k .
   $$

   This contradicts [sizes](1_data.md#30_exclusion/1_data::lem::sizes). $\blacksquare$

---

<a id="30_exclusion/4_entropy::def::deletion"></a>`def::deletion` << [30_exclusion/2_columns::def::retained](2_columns.md#30_exclusion/2_columns::def::retained), [30_exclusion/2_columns::def::columns](2_columns.md#30_exclusion/2_columns::def::columns), [30_exclusion/1_data::def::scales](1_data.md#30_exclusion/1_data::def::scales)

**Definition (Successive sums of retained blocks).**
Put

$$
        J_i=\sum_{j>i}P_j,\qquad
        F_i=\{x\in V_2:r_{J_i}(x)\le s\}\qquad(0\le i\le n),
        \qquad J_{n+1}=0 .
$$

Here $J_n=0$ also. The sets $F_i$ contain the identity and are increasing by orthogonality. They are symmetric since $\pi(x^{-1})=\pi(x)^*$ and $r_{J_i}(x^{-1})=r_{J_i}(x)$.

---

<a id="30_exclusion/4_entropy::lem::return"></a>`lem::return` << [def::deletion](#30_exclusion/4_entropy::def::deletion), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Lemma (Returning to the preceding sum).**
For $0\le i\le n$, every $\mathcal L\subseteq V_{v_0/4}$ with $h(\mathcal L)\ge m$ and $r_{J_{i+1}}(x)\le k^3s$ on $\mathcal L$ contains distinct $x,y$ with $x^{-1}y\in F_i$.

**Proof.**
The difference of the two projections has rank at most $R_b$. Hence $r_{J_i}(x)\le k^3s+2\sqrt{R_b}\le 2k^3s$ by [sizes](1_data.md#30_exclusion/1_data::lem::sizes). Suppose there is no such pair. Use the selected data on $\mathcal L$ to keep a subset of log loss $h_*=o(m)$ with the commutator estimate $\mathcal C\le\varepsilon\sqrt d$ on the images of all differences. Restrict further to a subset carried into $V_1$ by a common left translation. Indeed each label $x$ has $|V_1|$ choices of translator in $V_1x^{-1}\subseteq V_{2v_0}$. Averaging gives log loss at most $h(V_{2v_0})-h(V_1)=o(m)$.

Keep the original labels of this subset. All differences lie in $V_2$. Therefore the points $\pi(x)J_i$ have pairwise distances greater than $s-P^{-D}\sqrt d$, in a ball of radius $2k^3 s$ around $J_i$. Set

$$
            j_0=\lceil\log_{5/3}(16k^3)\rceil .
$$

In the current ball of radius $u'$ take a maximal subset with separation $3u'/5$. If its size is below $\exp(m/(3j_0))$, a ball of radius $3u'/5$ keeps a fraction at least $\exp(-m/(3j_0))$. This cannot continue for $j_0$ steps, since the last diameter would be at most $s/4$ and the log size would still be at least $m/2$.

At the first successful separation take $r=11u'/20$. Before the last allowed shrinkage $u'>s/8$, so $s/100\le r\le2k^3s$. Left divide the separated labels by a fixed one among them. This gives a set $\mathcal X\subseteq V_2$ of log size at least $m/(3j_0)$ with the required commutator bound. Left division changes matrix distances on $J_i$ by at most $2P^{-D}\sqrt d$, since multiplication by the inverse model matrix is isometric. Thus the displacements are at most $2u'+o(s)\le4r$, and separation is at least $3u'/5-o(s)\ge r$. This contradicts [separated](#30_exclusion/4_entropy::lem::separated) with $J'=J_i$ and $b'=m/(6j_0)$. $\blacksquare$
