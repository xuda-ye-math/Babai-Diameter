---
namespace: 20_measurements/1_translates
imports:
  - ../1_foundations/1_notation.md
  - ../9_commuting/2_information.md
  - ../19_caps/1_windows.md
---

# One sampling law for several unitary actions

The next argument chooses a law on a finite set of labels. Drawing independent pairs from this law gives one product of differences acting in several spaces. We require concentration only in one space. The same product still has the usual averaging estimates in every other space.

---

<a id="20_measurements/1_translates::lem::powers"></a>`lem::powers`

**Lemma (Simultaneous approximation of powers by resolvents).**
For $l\ge2$ and an integer $N\ge1$ with $\log(2+N)\le e^l$, there are real $t_a\ge e^{-Cl}$, $1\le a\le M\le e^{Cl}$, and real $c_{ja}$ for $0\le j\le N$ such that

$$
 \begin{aligned}
   \sum_a|c_{ja}|&\le e^{Cl}/\sqrt{j+1},\\
   \sup_{0\le x\le1}\sqrt x
       \left|(1-x)^j-\sum_a c_{ja}\frac{\sqrt{t_a}}{1+t_a x}\right|
       &\le e^{-l}/\sqrt{j+1}.
 \end{aligned}
$$

Here $C$ is absolute and the zeroth power is identically one.

**Proof.**

1. **Fourier transforms for the large powers.** Choose $B=C_0l$ with $C_0$ a sufficiently large absolute constant. First suppose $j\ge2B$. Put

   $$
       g_j(u)=e^{u/2}(1-e^u)_+^j,\qquad h(u)=\frac{e^{u/2}}{1+e^u}.
   $$

   For $\widehat f(\zeta)=\int_{\mathbb R}f(u)e^{-i\zeta u}\,du$ we have

   $$
      \widehat h(\zeta)=\frac{\pi}{\cosh(\pi\zeta)},\qquad
      \widehat g_j(\zeta)=\frac{j!}{\prod_{b=0}^j(b+1/2-i\zeta)} .
   $$

   For the first identity integrate on a rectangle up to height $2\pi i$ and let its width tend to infinity. The vertical integrals vanish by exponential decay, the top integral is $e^{2\pi\zeta}$ times the bottom integral in the limit, and the only pole at $\pi i$ has residue $-i e^{\pi\zeta}$. For the second identity substitute $x=e^u$ and integrate by parts repeatedly. At zero, $\widehat g_j(0)\ll(j+1)^{-1/2}$ by $(1-x)^j\le e^{-jx}$. Therefore

   $$
              \int_{|\zeta|>B}|\widehat g_j(\zeta)|\,d\zeta
                           \le e^{-2l}/\sqrt{j+1}.
   $$

   Indeed in the quotient by $\widehat g_j(0)$ the factors $2\le b\le B/2$ are bounded by $1/\sqrt2$ and the factors $b=0,1$ together by $O(1/(1+\zeta^2))$.

2. **Truncation and a common grid.** Define the real function

   $$
              a_j(v)=\frac1{2\pi}\int_{-B}^{B}
                     \frac{\widehat g_j(\zeta)}{\widehat h(\zeta)}
                                          e^{i\zeta v}\,d\zeta .
   $$

   The conjugate symmetry gives reality. The quotient and its derivative are bounded by $e^{O(l)}/\sqrt{j+1}$, since the logarithmic derivative of $\widehat g_j$ has modulus $\le\sum_{b=0}^j(b+1/2)^{-1}\ll\log(j+2)\le e^l$ up to a constant. Differentiating in $v$ and integrating by parts in $\zeta$ gives

   $$
             |a_j(v)|+|a_j'(v)|+|v a_j(v)|\le e^{C_2l}/\sqrt{j+1}
   $$

   for an absolute $C_2$. By Fubini, $a_j*h$ is the frequency truncation of $g_j$ to $[-B,B]$. For the inversion step one can first insert $e^{-\varepsilon\zeta^2/2}$ in the full inverse integral. By the Gaussian integral this convolves $g_j$ with the centered normal density of variance $\varepsilon$, so continuity gives $g_j$ as $\varepsilon\downarrow0$. The integrable transform allows the same limit inside the integral.

   For $u\le0$ restrict the convolution integral in $v$ to

   $$
                  -e^{(C_2+8)l}\le v\le (2C_2+16)l .
   $$

   On the left use the bound for $v a_j(v)$ and the integral of $h$. On the right use $h(u-v)\le e^{-v/2}$. The omitted tails are $O(e^{-8l}/\sqrt{j+1})$. A common uniform grid with mesh comparable to $e^{-(3C_2+30)l}$ approximates the integral by a Riemann sum within the same bound, using the interval length, the derivative estimate and boundedness of $h,h'$.

   This uses at most $e^{O(l)}$ points. The weights, the mesh times $a_j(v_a)$, have absolute sum $\le e^{O(l)}/\sqrt{j+1}$. With $x=e^u$ and $t_a=e^{-v_a}$,

   $$
                    h(u-v_a)=\sqrt x\frac{\sqrt{t_a}}{1+t_a x}.
   $$

   The estimates give the claim on $(0,1]$, and at zero the weighted inequality is automatic.

3. **Interpolation for the small powers.** For $0\le j<2B$ interpolate $F(t)=(1+tx)^{-1}$ at $m=\lceil C_3l\rceil$ equally spaced nodes in $[1/32,1/16]$, including the endpoints. For the interpolation polynomial $p(t)$ of degree less than $m$,

   $$
       F(t)-p(t)=\frac{(-x)^m\prod_a(t-t_a)}
                            {(1+tx)\prod_a(1+t_a x)}.
   $$

   This follows by multiplying by $1+tx$, using the roots and evaluating at $-1/x$ when $x>0$. Thus on $|t|=1/8$ the error is at most $2(3/16)^m$. Cauchy's coefficient estimate shows that

   $$
                           \sum_{b=0}^j\binom jb[t^b]p(t)
   $$

   differs from $(1-x)^j$ by at most $2\cdot9^j(3/16)^m$. Take $C_3$ sufficiently large. Each Lagrange basis polynomial on this circle is bounded by $e^{O(m)}$, since its denominator has modulus $[32(m-1)]^{1-m}(a-1)!(m-a)!$ and $(a-1)!(m-a)!\ge (m-1)!/2^{m-1}$.

   The combined coefficients of $F(t_a)$ thus have absolute sum $e^{O(l)}$, which also permits division by $\sqrt{t_a}$ and inclusion of the factor $1/\sqrt{j+1}$ by enlarging the absolute constant. Unite the two grids. $\blacksquare$

---

<a id="20_measurements/1_translates::lem::sampling"></a>`lem::sampling` << [9_commuting/2_information::def::information](../9_commuting/2_information.md#9_commuting/2_information::def::information), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (One law for concentration and averaging).**
Take a finite nonempty set of labels with uniform law $\nu$, and unitaries $U_g$ on $\mathbb C^d$ indexed by these labels. Let $R_g$ denote $Z\mapsto U_g Z U_g^*$ on the real Hilbert space of matrices with inner product $\operatorname{Re}\operatorname{tr}(Z^*Z')$. Suppose $M$ is a positive contraction, $l\ge2$, $\log(2+N)\le e^l$, $N$ a positive integer and $\ell\ge1$. There is a law $\mu$ with relative entropy

$$
                       D(\mu\Vert\nu)\le e^{Cl}d/\ell
$$

for an absolute constant $C$. For independent $g_i,h_i$ of law $\mu$ put $G=\prod_{i=1}^N U_{g_i}^*U_{h_i}$, $A=\mathbb E_\mu R_g$, $B=A^*A$. Then

$$
 \begin{aligned}
         GMG^*&=Q+Y+Z,\qquad Q=B^NM=\mathbb E GMG^*,\\
       \mathbb E e^{\langle D_1,Y\rangle}
             &\le\exp\left(e^{Cl}\ell\|D_1\|_2^2/2\right)
                            \qquad\text{for every }D_1,\\
       \mathbb E\|Z\|_2^2&\le e^{-2l}d ,
 \end{aligned}
$$

with $Y,Z$ centered. Here $Q$ is a positive contraction and $G^*$ has the same law as $G$.

For any family of unitaries $V_g$ on a Hilbert space and $C_1=(\mathbb E_\mu V_g)^*(\mathbb E_\mu V_g)$ we also have, for any vector $T_0$,

$$
 \begin{aligned}
    \mathbb E\left(\prod_{i=1}^N V_{g_i}^*V_{h_i}\right)T_0&=C_1^N T_0,\\
   \mathbb E_{g,h\sim\mu}\|(V_g^*V_h-I) C_1^N T_0\|^2
                           &\le2\|T_0\|^2/(2N+1)
 \end{aligned}
$$

with independent $g,h$.

**Proof.**

1. **Choosing the law.** Use [powers](#20_measurements/1_translates::lem::powers) with accuracy parameter $2l$. Minimize, over laws $\mu$ and matrices $Q_a,D_a$,

   $$
          \ell D(\mu\Vert\nu)+\sum_a\left(\|M-Q_a\|_2^2+
                      t_a\mathbb E_\mu\|R_g Q_a-D_a\|_2^2\right).
   $$

   For fixed $\mu$ the quadratic minimum occurs at

   $$
                    D_a=A Q_a,\qquad Q_a=(I+t_a(I-B))^{-1}M,
   $$

   by first minimizing over $D_a$ and then differentiating in $Q_a$. These choices are continuous in $\mu$ since $0\le B\le I$, so the full minimum exists. Compare to $Q_a=D_a=0$, $\mu=\nu$ to get the entropy bound, using $\|M\|_2^2\le d$.

2. **Exponential moment estimates.** With $Q_a,D_a$ fixed at the minimum, $\mu$ is proportional to $\nu$ times the weight $\exp(-\sum_a t_a\|R_g Q_a-D_a\|_2^2/\ell)$. Indeed the entropy and expectation terms equal $\ell$ times the relative entropy to the normalized weighted law minus $\ell$ times the log normalizer. Change one $D_a$ to $D_a+H$ and minimize in the law again. By minimality, comparing the two normalizers gives

   $$
       \mathbb E_\mu\exp((2t_a/\ell)\langle H,R_g Q_a-AQ_a\rangle)
                              \le\exp(t_a\|H\|_2^2/\ell).
   $$

   Changing instead $Q_a$ to $Q_a+H$ gives

   $$
       \mathbb E_\mu\exp((2t_a/\ell)\langle H,R_g^*D_a-A^*D_a\rangle)
                              \le\exp((1+t_a)\|H\|_2^2/\ell).
   $$

   Here the deterministic linear term cancels using $M-Q_a=t_a(Q_a-A^*D_a)$. Say a centered vector has parameter $v$ if the exponential moment tested against $H$ is at most $\exp(v\|H\|_2^2/2)$. The two centered vectors inside the tests, after multiplication by $\sqrt{t_a}$, have parameters bounded by $e^{O(l)}\ell$, since $t_a^{-1}\le e^{O(l)}$.

   For $S=R_g^*R_h$ with independent labels use

   $$
             (S-B)Q_a=R_g^*(R_h Q_a-D_a)+(R_g^*D_a-A^*D_a).
   $$

   Conditioning first on $g$ gives the same bound for the parameter of $\sqrt{t_a}(S-B)Q_a$. Put

   $$
              T_j=\sum_a c_{ja}\sqrt{t_a} Q_a,\qquad W_j=B^j M-T_j.
   $$

   Hölder's inequality with weights proportional to $|c_{ja}|$ bounds the parameter of $(S-B)T_j$ by $e^{O(l)}\ell/(j+1)$. The weighted approximation from [powers](#20_measurements/1_translates::lem::powers) applied to $I-B$ gives

   $$
    \mathbb E\|(S-B)W_j\|_2^2=\langle W_j,(I-B^2)W_j\rangle
          \le 2\langle W_j,(I-B)W_j\rangle\le2e^{-4l}d/(j+1).
   $$

3. **Expanding the product.** Writing $S_i=R_{g_i}^*R_{h_i}$ we have the exact expansion

   $$
        GMG^*-B^NM=\sum_{i=1}^N
                S_1\cdots S_{i-1}(S_i-B)(T_{N-i}+W_{N-i}).
   $$

   Take the $T$ terms as $Y$ and the $W$ terms as $Z$. Each is a sum of martingale differences for the successive choices. Conditional exponential estimates for $Y$ multiply, since earlier isometries preserve the test norm. Their parameters sum to at most $e^{O(l)}\ell(1+\log N)=e^{O(l)}\ell$.

   The $Z$ terms are orthogonal in mean square, with total squared norm in expectation at most $2e^{-4l}d(1+\log N)\le e^{-2l}d$. Inversion of $G$ interchanges the pairs in reverse order. The other expectation formula is immediate by independence and its squared difference estimate follows from

   $$
          2\langle T_0,C_1^{2N}(I-C_1)T_0\rangle
                          \le2\|T_0\|^2/(2N+1)
   $$

   by spectral calculus. $\blacksquare$

---

<a id="20_measurements/1_translates::lem::translate"></a>`lem::translate` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [9_commuting/2_information::def::information](../9_commuting/2_information.md#9_commuting/2_information::def::information)

**Lemma (Using a positive mass set on arbitrary labels).**
Let $V_s$ be increasing balls in a group and let $\mu$ be a law on $V_r$ of relative entropy at most $h_1$ from the uniform law. Suppose $\log |V_{r+\rho}|-\log |V_r|\le h_2$. If $B\subseteq V_r$ has $\mu(B)\ge1/4$, then for any finite nonempty family of labels with values $x\in V_\rho$, one can keep labels of log loss at most $4(h_1+\log2)+h_2$ and find a common $z\in V_{r+\rho}$ with $zx\in B$ on all retained labels.

**Proof.**
Condition on membership in $B$ and use [calculus](../9_commuting/2_information.md#9_commuting/2_information::lem::calculus) to obtain

$$
             h_1\ge\log |V_r|-\mathsf H(\mu)
                 \ge\mu(B)\log(|V_r|/|B|)-\log2.
$$

For each label the $|B|$ possible left translators lie in $V_{r+\rho}$. Average over this ball and use the size bounds. $\blacksquare$

---

<a id="20_measurements/1_translates::def::sampling_scale"></a>`def::sampling_scale` << [19_caps/1_windows::def::windows](../19_caps/1_windows.md#19_caps/1_windows::def::windows), [19_caps/1_windows::def::detection_data](../19_caps/1_windows.md#19_caps/1_windows::def::detection_data)

**Definition (Sampling inside the short model).**
Take the radii $\rho,N$ and the parameter $\Lambda$ of the given scales. For $g\in V_{4L}$ take $U_g=\pi(g)$. We use actual matrix products for the unitaries $G$ of [sampling](#20_measurements/1_translates::lem::sampling). A corresponding group element is the product with each factor $U_g^* U_h$ replaced by $g^{-1}h$.

---

<a id="20_measurements/1_translates::lem::local_law"></a>`lem::local_law` << [def::sampling_scale](#20_measurements/1_translates::def::sampling_scale), [19_caps/1_windows::def::detection_data](../19_caps/1_windows.md#19_caps/1_windows::def::detection_data)

**Lemma (Sampling within a ball of bounded volume).**
Fix $C_h,C_l\ge1$. There is a common $r$ with $\rho\le r\le\rho e^{(C_h+2)W}$, and for each positive contraction $M$ a law $\mu$ on $V_r$ such that

$$
      \log|V_{r+\rho}|-\log|V_r|\le f e^{-C_h W},\qquad
                D(\mu\Vert\operatorname{Unif}(V_r))\le f e^{-C_hW}.
$$

All conclusions of [sampling](#20_measurements/1_translates::lem::sampling) hold with $l=C_l W$ and $\ell=e^{O_{C_h,C_l}(W)}$. Each product $G$ has a corresponding group element in $V_{2Nr}$, with Hilbert–Schmidt model error at most $2N\varepsilon\sqrt d$. For every fixed $c>0$ we have $e^{cW}Nr\le e^{\mathcal L_{1.8}}<L$.

**Proof.**
Take consecutive intervals of length $\rho$ starting at $\rho$ up to $\lceil e^{(C_h+1)W}\rceil\rho+\rho$. These endpoints are all at most $L$, by [comparisons](../19_caps/1_windows.md#19_caps/1_windows::lem::comparisons). The total increase is at most $\log |V_{4L}|\le3f$. Choose an interval with the indicated bound. Apply [sampling](#20_measurements/1_translates::lem::sampling) on its left ball.

Here $\log(2+N)\le e^{C_lW}$, $d/f\le e^W$, so taking $\ell=e^{(CC_l+C_h+2)W}$ with the absolute constant of that lemma suffices. The radius assertion follows from $\mathcal L_{1.75}+O(\mathcal L_{1.7}+W)=o(\mathcal L_{1.8})$, and local multiplication on prefixes proves the error bound. $\blacksquare$
