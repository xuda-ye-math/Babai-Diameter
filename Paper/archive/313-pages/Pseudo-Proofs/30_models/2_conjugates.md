---
namespace: 30_models/2_conjugates
imports:
  - 1_smoothing.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../29_support/3_blocks.md
---

# Conjugating a fixed element

The next two segments of the same path apply to a table of conjugators and then to the conjugates. A one-column recording argument controls the effect of inversion between the segments.

---

<a id="30_models/2_conjugates::lem::tilt"></a>`lem::tilt` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Choosing one law for several tests).**
On a finite nonempty set $Y$ let $\nu$ be uniform and let $a_j(y)$ be a finite list of vectors in real Hilbert spaces with $\sum_j\|a_j(y)\|^2\le A_0$ everywhere. Given $\lambda>0$ there is a probability law $\mu$ on $Y$ such that, with $b_j=a_j-\mathbb E_\mu a_j$,

$$
 \frac{d\mu}{d\nu}\le e^{A_0/\lambda},\qquad
 \mathbb E_\mu e^{\langle w,b_j\rangle}\le e^{\lambda\|w\|^2/4},
 \qquad \mathbb E_\mu b_j b_j^*\preceq(\lambda/2)I.
$$

**Proof.**
Minimize $\lambda D(\mu\Vert\nu)+\sum_j\mathbb E_\mu\|a_j-m_j\|^2$ over laws and centers. For fixed $\mu$ take means, so existence follows by compactness. For fixed centers, writing $u=\sum_j\|a_j-m_j\|^2$, the minimum is $-\lambda\log\mathbb E_\nu e^{-u/\lambda}$ at density proportional to $e^{-u/\lambda}$, by nonnegative relative entropy. The uniform law and zero centers cost at most $A_0$. Thus the minimizing density has the claimed upper bound.

Moving just one center to $m_j+\lambda w/2$ cannot increase the corresponding partition sum, giving the moment inequality after expansion. Differentiation at zero gives the covariance bound. $\blacksquare$

---

<a id="30_models/2_conjugates::lem::column"></a>`lem::column` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (A single input vector).**
Let $U$ be an orthogonal action and $B$ a finite nonempty set in its group. Suppose $\|C\|\le1$, $\|w\|\le1$, and $\|C(U_y-I)\|_2\le E_0$ for $y\in B$. Take $\lambda>0$, $N\ge1$ integral and put

$$
 d_0=N E_0\sqrt\lambda+\sqrt{\lambda\log|B^N|/N}.
$$

For each nonempty $Y\subseteq B$ there is $Y'\subseteq Y$ satisfying

$$
 \log|Y'|\ge\log|Y|-1/\lambda-\log2,\qquad
 \|C(U_y-U_z)w\|\le4\sqrt{d_0}\quad(y,z\in Y').
$$

**Proof.**
Apply [tilt](#30_models/2_conjugates::lem::tilt) with $a(y)=C U_y w$, $A_0=1$ and write $b_y=a(y)-\mathbb E_\mu a(y)$. For any auxiliary variable $Z$, the moment estimate and the conditional entropy inequality used in [linearization](1_smoothing.md#30_models/1_smoothing::lem::linearization) give

$$
          \mathbb E\|\mathbb E(b_y\mid Z)\|^2\le\lambda I(y;Z).
$$

Indeed optimize the linear functional minus $\lambda\|u\|^2/4$ in each conditional law. Take independent $y_1,\ldots,y_N$ with law $\mu$ and $Z_i=y_1\cdots y_i$, starting with $Z_0=1$. Conditioning on $y_i$ translates the law of $Z_{i-1}$, so

$$
 I(y_i;Z_i)=\mathsf H(Z_i)-\mathsf H(Z_{i-1})
$$

for Shannon entropy $\mathsf H$. Hence at some $i$ the information is at most $\log|B^N|/N$. With $y=y_i$, insert the prefix to get

$$
 \begin{aligned}
 \mathbb E\|b_y\|^2
 &=\mathbb E\langle C U_yw,b_y\rangle\\
 &\le\mathbb E\langle C U_{Z_i} w,b_y\rangle
    +\mathbb E\|(U_{Z_{i-1}}^*-I)C^*b_y\|\\
 &\le\sqrt{\lambda\log|B^N|/N}+N E_0\sqrt\lambda.
 \end{aligned}
$$

Use the conditional mean for the first term. For the second, condition on the independent prefix, apply the covariance estimate and telescope $\|C(U_{Z_{i-1}}-I)\|_2\le N E_0$. The set with $\|b_y\|\le2\sqrt{d_0}$ has mass at least one half. Its cardinality is sufficient by [tilt](#30_models/2_conjugates::lem::tilt). $\blacksquare$

---

<a id="30_models/2_conjugates::lem::contract"></a>`lem::contract` << [30_models/1_smoothing::def::path](1_smoothing.md#30_models/1_smoothing::def::path), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [29_support/3_blocks::def::cover](../29_support/3_blocks.md#29_support/3_blocks::def::cover)

**Lemma (Two successive segments).**
Let $F_1,F_2$ be the maps on two consecutive segments with initial, intermediate and final vectors $v',v'',v'''$ on the path. Let $C_1,C_2$ be their derivatives at the respective initial vectors. Take $0<r\le R^{1/3}$, a nonempty set $\mathcal F$ of conjugators with $|\mathcal F|=R^{o(1)}$, a fixed $x$ and a nonempty table $Y_0$ in $T_i^0$. Assume for all $s\in\mathcal F$ and $a=x^s$ or $a=y^s$ with $y\in Y_0$ that

$$
 \|D_a v'\|\le r,\qquad
 \max\{\|D_a C_1\|_2,\|C_2D_a\|_2\}\le R^{-70}\sqrt f .
$$

If $N=\lceil R^{30}\rceil$ and $h(Y_0^N)\le fR$, there is a nonempty $Y_1\subseteq Y_0$ such that, writing $q_y=y^{-1}xy$,

$$
 h(Y_1)\ge h(Y_0)-f/R^2,\qquad
 \|D_{(q_z^{-1}q_y)^s}v'''\|\le r/R
                     \quad(s\in\mathcal F,\ y,z\in Y_1).
$$

**Proof.**
Put $\lambda=R^4/f$. For a segment with map $F$, initial vector $v_*$ and corresponding derivative $C$, suppose elements $t_s(y)$ have $\|D_{t_s(y)}v_*\|\le10r$. Apply [tilt](#30_models/2_conjugates::lem::tilt) to the vectors $a_s(y)=D_{t_s(y)}v_*/r$ on the current table with $A_0=100|\mathcal F|$. Write $m_s=\mathbb E a_s$, $d_s=a_s-m_s$. By equivariance and [linearization](1_smoothing.md#30_models/1_smoothing::lem::linearization),

$$
 D_{t_s(y)}F(v_*)=A_s+r C d_s+\varepsilon_s,\qquad
 A_s=F(v_*+r m_s)-F(v_*),\qquad
 \|\varepsilon_s\|_{L^2}\le r R^{-90}.
$$

The input bounds hold because $\|d_s\|\le20$ and $\lambda/2<R^5/f$. A subset of probability at least one half loses at most $100|\mathcal F|f/R^4+\log2$ in log size.

Apply this first to $t_s(y)=y^s$ on $Y_0$. By the covariance bound,
$\|D_{x^s}C_1 d_s\|_{L^2}\le\sqrt\lambda R^{-70}\sqrt f=R^{-68}$.
The conjugation identity

$$
 D_{q_y^s}v''=U_{y^s}^*(D_{x^s}v''+D_{x^s}D_{y^s}v'')
$$

therefore gives, on a set of mass at least one half and for all $s$ at once,

$$
 D_{q_y^s}v''=U_{y^s}^*c_s+O(rR^{-60}),\qquad
 c_s=D_{x^s}v''+D_{x^s}A_s,\qquad \|c_s\|\le6r.
$$

For simultaneity use the squared error bound and sum the exceptional probabilities over $R^{o(1)}$ tests. Here $\|m_s\|\le1$ in the first segment and its Lipschitz constant is at most two.

Next use [column](#30_models/2_conjugates::lem::column) successively for each $s$ on the surviving labels under $y\mapsto(y^s)^{-1}$. Use $B=(Y_0^s)^{-1}$, $C=C_2/2$, $w=c_s/(6r)$ and the same $\lambda,N$. The inverse has the same Hilbert–Schmidt bound since $D_{a^{-1}}=-D_aU_{a^{-1}}$. Also $|B^N|=|Y_0^N|$, so

$$
 d_0\le N R^{-68}+\sqrt{R^5/N}\le 2R^{-12.5}.
$$

The additional log loss is at most $|\mathcal F|(f/R^4+\log2)$. Consequently the diameter of the values $C_2 D_{q_y^s}v''$ is at most $r R^{-5}$ for each $s$.

Apply the first paragraph to the second segment with $t_s(y)=q_y^s$. The required displacements are at most $6r$ by subadditivity, equivariance and the Lipschitz bound on the first segment. Since the diameter bound persists, $r\|C_2d_s\|\le rR^{-5}$ pointwise. Keeping a set of mass at least one half ensures that all $D_{q_y^s}v'''$ are within $2rR^{-5}$ of their respective $A_s$. Subtract the two values for $y,z$ and apply $U_{q_z^s}^*$ to conclude. The total log loss is at most $f/R^2$ since $\log R=o(\log f)$. $\blacksquare$
