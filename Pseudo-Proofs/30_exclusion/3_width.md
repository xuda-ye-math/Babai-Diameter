---
namespace: 30_exclusion/3_width
imports:
  - ../29_selection/1_data.md
  - 1_data.md
  - 2_columns.md
---

# Covering selected columns and averaging between blocks

Fix admissible data and retained blocks<sup>[scales](1_data.md#30_exclusion/1_data::def::scales), [retained](2_columns.md#30_exclusion/2_columns::def::retained)</sup>. In recording a column of small approximate rank, we use a covering in $\mathcal H$ obtained by testing matrices against a Gaussian vector. A separate averaging step uses the tests from the original basis.

---

<a id="30_exclusion/3_width::lem::cover"></a>`lem::cover` << [30_exclusion/2_columns::def::columns](2_columns.md#30_exclusion/2_columns::def::columns), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Lemma (Covering by approximate rank).**
For $\eta>0$ there exists a finite $\mathcal N\subseteq E_{\rm hi}\mathcal H$ such that

$$
   \log|\mathcal N|\ll\ell\beta^2\sigma^{-2}\eta^{-2}\log(2d),
    \qquad
    \operatorname{dist}(w,\mathcal N)
         \le\|Fw\|+\sqrt\beta\,\alpha(w)/\sigma+\eta
                      \quad(\|w\|\le1).
$$

**Proof.**

1. **An image of low rank matrices.** Write $\mathcal Lw=L_w$ with the Hilbert–Schmidt norm on the target. We have in every orthonormal basis

   $$
       \mathcal L^*\mathcal L=Q,\qquad
       \sum_i L_i L_i^*=R,\qquad
       \sum_i L_i^* L_i\le\beta I .
   $$

   The first identity follows by summing the inner products of $R(w\otimes\overline e_j)$ and $R(w'\otimes\overline e_j)$ over $j$. For the second, insert the decomposition of the first factor in $R^2$. The third is the other partial trace bound. Let $Q^+$ invert $Q$ on $E_{\rm hi}\mathcal H$ and be zero on $F\mathcal H$. Put

   $$
      \mathcal M=
       \left\{Q^+\mathcal L^*D':\operatorname{rank}D'\le\ell,\quad
                                      \|D'\|_2\le\sqrt\beta\right\}.
   $$

   For $\|w\|\le1$ we have $\|L_w\|_2\le\sqrt\beta$. Its best singular value truncation $D'$ gives a point of $\mathcal M$ at distance at most $\sqrt\beta\,\alpha(w)/\sigma$ from $E_{\rm hi}w$, by the bounds on $Q^+$ and $\mathcal L$. We seek an $\eta$-net of $\mathcal M$.

2. **A Gaussian estimate.** View $\mathcal H$ as a real Euclidean space with pairing $(z,w)=\operatorname{Re}\langle z,w\rangle$. Let $g$ be standard Gaussian in it. Each admissible $D'$ has sum of singular values at most $\sqrt{\ell\beta}$ by Cauchy–Schwarz. Thus

   $$
       \mathbb E\sup_{w\in\mathcal M}(g,w)
        \le\sqrt{\ell\beta}\,\mathbb E\|L_{Q^+g}\|
        \ll\sqrt\ell\,\beta\sigma^{-1}\sqrt{\log(2d)} .
   $$

   For the last estimate expand the real and imaginary parts of $g$ in a complex eigenbasis of $Q$. Form the Hermitian dilation of $L_{Q^+g}$, of size $d'=d+d^2$. It is a sum $Z=\sum_j g_j A_j$ with independent standard real Gaussians $g_j$ and Hermitian $A_j$. By the two sums in step 1, $\sum_j A_j^2\le cI$ with $c=2\beta\sigma^{-2}$. Each of the two real coefficients per complex coordinate contributes a copy of the corresponding diagonal blocks $L_iL_i^*$ and $L_i^*L_i$ scaled by at most $\sigma^{-2}$.

   For any positive integer $l$, integration by parts against the Gaussian density gives

   $$
    \begin{aligned}
      \mathbb E\operatorname{tr} Z^{2l}
        &=\sum_j\sum_{a'=0}^{2l-2}
          \mathbb E\operatorname{tr}(A_j Z^{a'} A_j Z^{2l-2-a'})\\
        &\le(2l-1)c\,\mathbb E\operatorname{tr} Z^{2l-2}.
    \end{aligned}
   $$

   Indeed expand the trace in an eigenbasis of $Z$. For $l>1$ bound each $|\lambda_i|^{a'}|\lambda_h|^{2l-2-a'}$ by the weighted arithmetic mean of the two powers of degree $2l-2$. The squared entry weights of each Hermitian coefficient are symmetric in the two eigenvalue indices. The result follows by summing the coefficient squares, directly also for $l=1$. Iteration gives $\mathbb E\|Z\|\le (d')^{1/(2l)}\sqrt{2lc}$. Take $l=\lceil\log(2d')\rceil$.

3. **Separation and Gaussian maxima.** Take a maximal $\eta$-separated subset $\mathcal N$ of the compact set $\mathcal M$. It is a finite $\eta$-net. Write $w_i$ for its points and $n'$ for its size. Put $X_i=(g,w_i)$ and take independent centered real Gaussians $Y_i$ of variance $\eta^2/2$, independent also of $X$. Then

   $$
        \mathbb E\max_i X_i\ \ge\ \mathbb E\max_i Y_i
                           \gg\eta\sqrt{\log n'}.
   $$

   For the first inequality let $\phi(z)=l^{-1}\log\sum_i e^{l z_i}$ for $l>0$ and $Z_r=\sqrt r\,X+\sqrt{1-r}\,Y$. For $0<r<1$ differentiate the expectation of $\phi(Z_r)$ and integrate by parts in the independent normal variables. The derivative is half the contraction of the covariance difference of $X,Y$ with the expected Hessian. With $p_i=e^{l(Z_r)_i}/\sum_j e^{l(Z_r)_j}$, the Hessian is $l(\operatorname{diag}p-pp^{\mathsf T})$. Hence the derivative is

   $$
      \frac l4\sum_{i,j}\mathbb E(p_i p_j)
          \left(\mathbb E(X_i-X_j)^2-\mathbb E(Y_i-Y_j)^2\right)\ge0 .
   $$

   The gradient and Hessian are bounded for fixed $l$, justifying the calculation and continuity at the two endpoints. Send $l$ to infinity using the uniform error $(\log n')/l$ for the maximum.

   For a standard real Gaussian the upper tail at $x\ge1$ is at least a constant times $e^{-x^2/2}/x$, by integrating from $x$ to $x+1/x$. With $x=\sqrt{\log n'}$ the maximum of $n'$ independent samples exceeds $x$ with probability tending to one. Its negative part has expectation bounded by the mean absolute value of the first sample. This proves the second inequality for large $n'$. For bounded $n'\ge2$ use the positive expected maximum of two samples, and for $n'=1$ both sides vanish.

   Comparing with the preceding estimate proves the claimed size bound. The approximation follows by the triangle inequality in step 1. $\blacksquare$

---

<a id="30_exclusion/3_width::lem::small_columns"></a>`lem::small_columns` << [30_exclusion/2_columns::def::retained](2_columns.md#30_exclusion/2_columns::def::retained), [30_exclusion/1_data::def::scales](1_data.md#30_exclusion/1_data::def::scales), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Lemma (Recording a few columns).**
Take $I'\subseteq\mathcal I$ with $r_0=|I'|\le 10^9 R_b N k^6 s^2$ and let $P_{I'}$ project onto the corresponding basis vectors. For any nonempty $\mathcal B\subseteq V_\rho$ some $\mathcal B_1\subseteq\mathcal B$ satisfies

$$
 h(\mathcal B_1)\ge h(\mathcal B)-o(f/k^C),\qquad
       \|(\pi(x)-\pi(y))P_{I'}\|_2=o(s)
                    \quad(x,y\in\mathcal B_1)
$$

uniformly for every fixed $C>0$.

**Proof.**
If $r_0=0$, take $\mathcal B_1=\mathcal B$. Suppose $r_0>0$. Use the selected data to choose $\mathcal B_0\subseteq\mathcal B$ with loss at most $h_*$ and $\mathcal C(\pi(u))\le\varepsilon\sqrt d$ for $u\in\partial\mathcal B_0$. Fix $x_0\in\mathcal B_0$. For $y\in\mathcal B_0$ put $U=\pi(x_0^{-1}y)$. Evaluating the tensor commutator on $e_i\otimes\overline U^*z$, with $z$ running through an orthonormal basis, gives

$$
  \sum_{i\in\mathcal I}
     \|L_{U e_i}-(U\otimes\overline U)L_i\overline U^*\|_2^2
                                \le\varepsilon^2d .
$$

The second term for each $i$ has the same singular values as $L_i$. Also $\sum_{i\in\mathcal I}\|FU e_i-UFe_i\|^2\le\varepsilon^2d$. Combining both estimates with [retained](2_columns.md#30_exclusion/2_columns::lem::retained) and $\varepsilon=o(u_0)$ gives

$$
 \sum_{i\in\mathcal I}\big(\alpha(Ue_i)^2+\|FUe_i\|^2\big)
                              \le 8 u_0^2d .
$$

Apply [cover](#30_exclusion/3_width::lem::cover) with $\eta=s/(k^2\sqrt{r_0})$ to $Ue_i$ for $i\in I'$. Record one approximating point for each. By taking the Euclidean norm of the column errors and multiplying back by $\pi(x_0)$, the resulting diameter of $\pi(y)P_{I'}$ in any one class is at most

$$
      O\left(\eta\sqrt{r_0}
            +(\sqrt\beta\,u_0/\sigma+P^{-D})\sqrt d\right)=o(s).
$$

The log number of records is at most

$$
  O(r_0\ell\beta^2\sigma^{-2}\eta^{-2}\log(2d))
   \ll \ell\beta^2\sigma^{-2} k^5(R_b N k^6)^2 s^2
   =o(f/k^C).
$$

Indeed $\log(\ell\beta^2\sigma^{-2}R_b N)+\log k+\log(2+d/f)=o(k^{A+25t})$ and $s^2=d\exp(-2k^{A+25t})$. A largest class suffices. $\blacksquare$

---

<a id="30_exclusion/3_width::def::averaging"></a>`def::averaging` << [30_exclusion/2_columns::def::retained](2_columns.md#30_exclusion/2_columns::def::retained), [30_exclusion/2_columns::def::partition](2_columns.md#30_exclusion/2_columns::def::partition), [30_exclusion/1_data::def::scales](1_data.md#30_exclusion/1_data::def::scales)

**Definition (Conjugating by the tests).**
Use a fixed suitable partition and its tests $b_1,\ldots,b_j$. Set

$$
 l_0=\lceil\tau^{-14}\rceil,\qquad
 L=1+\lceil J_* l_0\rceil,\qquad
 L_{\rm av}=10N(L+v_0).
$$

Take $\omega=\prod_{l=1}^j b_l^{n_l}\in V_L$ with the $n_l$ independent uniform on $\{0,\ldots,l_0-1\}$. For a sum $J'$ of retained projections define

$$
             \mathcal P_{J'}(M)=\sum_{P_i\le J'} P_i M P_i .
$$

---

<a id="30_exclusion/3_width::lem::average"></a>`lem::average` << [def::averaging](#30_exclusion/3_width::def::averaging), [30_exclusion/2_columns::def::columns](2_columns.md#30_exclusion/2_columns::def::columns), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Lemma (Accuracy of the block average).**
Suppose $g$ is a word whose individual letters $x$ lie in balls $V_{r_x}$ with $r_x\ge1$ and $\mathcal C(\pi(x))\le\varepsilon\sqrt d$. Suppose the sum of the radii, counting all occurrences, is at most $L_{\rm av}-2L$. Then $L_{\rm av}<R_*$ and, for every $J'$ as above,

$$
 \begin{gathered}
    \left|r_{J'}(\omega g\omega^{-1})^2-r_{J'}(g)^2\right|=o(s^2),\\
    M_g=\mathbb E_\omega\pi(\omega g\omega^{-1})J',
    \qquad
    \|M_g-\mathcal P_{J'}(M_g)\|_2=o(s^2/\sqrt d).
 \end{gathered}
$$

The first estimate holds pointwise and both estimates are uniform.

**Proof.**

1. **Preserving a sum.** By the parameters, $\log L_{\rm av}=O(k^{A+38t})=o(\log R_*)$. For $x'=\omega,g,\omega g\omega^{-1}$ the word product error, expanded on the original letters and tests, gives

   $$
         \|[E_{\rm hi},\pi(x')]_{\rm add}\|_2
              \ll L_{\rm av}(\varepsilon+P^{-D})\sqrt d
              =o(\tau^{10}\sqrt d).
   $$

   The selected data supply the estimate on each test and its inverse. Replace $E_{\rm hi}$ by $E_0$ once, using [retained](2_columns.md#30_exclusion/2_columns::lem::retained), at cost $O(\tau^3\sqrt d)$. In the original basis the diagonal unitary $\widehat\omega=\prod_{l=1}^j Z_{b_l}^{n_l}$ satisfies

   $$
                  \|\widehat\omega-\pi(\omega)\|\ll LP^{-30}.
   $$

   As $\widehat\omega$ preserves every $C$, and $J'$ is a sum of $CE_0$, we have $\|[J',\pi(\omega)]_{\rm add}\|_2\ll\tau^3\sqrt d$. Replacing $\pi(\omega g\omega^{-1})$ by the exact unitary conjugate of $\pi(g)$, then moving the conjugating operator past $J'$, changes displacement by $O(\tau^3\sqrt d)$. The squared displacement changes by $O(\tau^3 d)=o(s^2)$, as desired.

2. **Averaging across blocks.** Let $T_g=\mathbb E_\omega\pi(\omega g\omega^{-1})$. It differs by $O(LP^{-30})$ in operator norm from the average of $\widehat\omega\pi(g)\widehat\omega^*$. In the latter average each entry across original blocks, with both indices outside the exceptional set of [partition](2_columns.md#30_exclusion/2_columns::def::partition), is multiplied by a scalar of absolute value at most $4/(l_0\tau^{10})=O(\tau^4)$. Indeed choose the separating test and average over its single exponent by the geometric sum formula. The squared entries in exceptional rows or columns sum to $O(J_*\tau^9 d)$ by unitarity. Hence

   $$
            \left\|T_g-\sum_C CT_g C\right\|_2\ll\tau^3\sqrt d .
   $$

   We also have $\|[E_0,T_g]_{\rm add}\|_2\ll\tau^3\sqrt d$ by step 1. Right multiply by $J'$ in the block estimate. Within each chosen $C$ the part of $CT_gCE_0$ with output orthogonal to $E_0$ is a compression of $[T_g,E_0]_{\rm add}$. The sum of its squared norms is bounded by the squared norm of that commutator. Since $\tau^3\sqrt d=o(s^2/\sqrt d)$ this proves the second estimate. $\blacksquare$
