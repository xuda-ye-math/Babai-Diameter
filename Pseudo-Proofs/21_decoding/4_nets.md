---
namespace: 21_decoding/4_nets
imports:
  - ../1_foundations/1_notation.md
  - ../20_measurements/2_design.md
---

# Nets for columns of operators on matrix space

Use $H=\mathbb C^d$, $\mathscr H=H\otimes\bar H$ with the matrix inner product, and partial traces as in [geometry](../20_measurements/2_design.md#20_measurements/2_design::def::geometry). All Gaussian vectors below are standard on the underlying real Euclidean spaces. Thus the real and imaginary parts along a complex orthonormal basis are independent standard real Gaussians.

---

<a id="21_decoding/4_nets::lem::Gaussian_series"></a>`lem::Gaussian_series` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Two Gaussian bounds).**
For independent standard real Gaussians $g_i$ and self-adjoint matrices $A_i$ of size $m$ with $\sum_i A_i^2\le cI$,

$$
                 \mathbb E\left\|\sum_i g_iA_i\right\|
                                   \ll\sqrt{c\log(2m)} .
$$

For points $v_1,\ldots,v_n$ in a real Euclidean space at pairwise distances at least $\epsilon>0$, and a standard Gaussian $g$,

$$
             \mathbb E\max_i\langle g,v_i\rangle
                            \gg\epsilon\sqrt{\log n}.
$$

**Proof.**
For $Z=\sum_i g_iA_i$ and $p\ge1$ integral, integration by parts against the Gaussian density gives

$$
 \mathbb E\operatorname{tr} Z^{2p}
   =\sum_i\sum_{j=0}^{2p-2}
         \mathbb E\operatorname{tr}(A_i Z^j A_i Z^{2p-2-j})
     \le (2p-1)c\mathbb E\operatorname{tr} Z^{2p-2}.
$$

For the inequality expand in an eigenbasis of $Z$. For $p>1$ use the weighted arithmetic-geometric mean bound on $|\lambda_u|^j|\lambda_v|^{2p-2-j}$ with weights $j/(2p-2)$ and $1-j/(2p-2)$ applied to the two absolute powers of degree $2p-2$.

The squared entries $|(A_i)_{uv}|^2$ are symmetric in the two indices, so summation gives the stated bound by $\sum_iA_i^2\le cI$. For $p=1$ use this inequality directly. Hence $\mathbb E\|Z\|\le m^{1/(2p)}\sqrt{2pc}$ and one can take $p=\lceil\log(2m)\rceil$.

For the second bound let $X_i=\langle g,v_i\rangle$ and let $Y_i$ be independent centered Gaussians of variance $\epsilon^2/2$, independent of $X$. For $t>0$ put $F_t(x)=t^{-1}\log\sum_i e^{tx_i}$ and $p_i=e^{tx_i}/\sum_j e^{tx_j}$. The Hessian is $t(\operatorname{diag}(p)-pp^*)$. Differentiate $\mathbb E F_t(\sqrt u X+\sqrt{1-u}Y)$ for $0<u<1$. Integration by parts in each underlying Gaussian, using the displayed Hessian, gives the derivative

$$
       \frac t4\sum_{i,j}\mathbb E(p_i p_j)
             \big(\mathbb E(X_i-X_j)^2-\mathbb E(Y_i-Y_j)^2\big)\ge0.
$$

The differentiation is valid on every compact subinterval by bounded first and second derivatives of $F_t$. By continuity at the endpoints and $0\le F_t(x)-\max_i x_i\le t^{-1}\log n$, it follows that $\mathbb E\max_i X_i\ge \mathbb E\max_i Y_i$. A standard normal exceeds $x\ge1$ with probability $\gg e^{-x^2/2}/x$, by integration over $[x,x+1/x]$.

At $x=\sqrt{\log n}$ the maximum of $n$ independent standard normals therefore exceeds $x$ with probability tending to one. Its negative part has mean bounded by the mean absolute value of one variable. This gives the claim for large $n$, and for the remaining $n\ge2$ use the maximum of two. $\blacksquare$

---

<a id="21_decoding/4_nets::lem::column_net"></a>`lem::column_net` << [20_measurements/2_design::def::geometry](../20_measurements/2_design.md#20_measurements/2_design::def::geometry)

**Lemma (Rank and net size).**
Let $A\ge0$ on $\mathscr H$ with $\mathfrak b(A^2)\le b$. Use the linear map $\mathcal L:x\mapsto L_x$ taking $H$ into the Hilbert space of operators from $\bar H$ to $\mathscr H$, where

$$
                L_x u=A(x\otimes u).
$$

For a self-adjoint operator $B$ on $H$, $l\ge1$, $s>0$ and $\epsilon>0$, the set

$$
       \{B\mathcal L^*D:\operatorname{rank}D\le l,\ \|D\|_2\le s\}
$$

has an $\epsilon$-net of log size at most $C l s^2 b\|B\|^2\epsilon^{-2}\log(2d)$ with points in that set.

**Proof.**
For any orthonormal basis $(e_i)_i$ of $H$ we have

$$
  \mathcal L^*\mathcal L=\operatorname{Tr}_2 A^2,\qquad
  \sum_i L_{e_i}L_{e_i}^*=A^2,\qquad
  \sum_i L_{e_i}^*L_{e_i}=\operatorname{Tr}_1 A^2
$$

by expanding the tensor coordinates. For $g$ standard Gaussian on $H$ in the real convention, choose the eigenbasis of $B$ and use the self-adjoint dilation
$\left(\begin{smallmatrix}0&L_{Bg}\\L_{Bg}^*&0\end{smallmatrix}\right)$.
Its Gaussian coefficients use $L_{e_i}$ and $iL_{e_i}$ multiplied by the eigenvalues. The sum of their squares is bounded by $2b\|B\|^2I$ by the last formulas. By [Gaussian_series](#21_decoding/4_nets::lem::Gaussian_series) and the trace norm estimate $\|D\|_1\le\sqrt l\,s$,

$$
 \mathbb E\sup_D\operatorname{Re}\langle g,B\mathcal L^*D\rangle
           \le\sqrt l\,s\,\mathbb E\|L_{Bg}\|
           \ll\sqrt{l b}\,s\|B\|\sqrt{\log(2d)} .
$$

Take a maximal $\epsilon$-separated subset, finite by compactness, and use the second bound of [Gaussian_series](#21_decoding/4_nets::lem::Gaussian_series) to bound its log size. $\blacksquare$

---

<a id="21_decoding/4_nets::cor::vectors"></a>`cor::vectors` << [20_measurements/2_design::def::geometry](../20_measurements/2_design.md#20_measurements/2_design::def::geometry)

**Corollary (Two sets of vectors).**
Suppose $A$ satisfies the hypotheses of [column_net](#21_decoding/4_nets::lem::column_net). The vectors $(Az)v$ for $\|z\|_2,\|v\|\le1$ have an $\epsilon$-net of log size at most $Cb\epsilon^{-2}\log(2d)$.

For a projection $A=R$ with $\mathfrak b(R)\le b$, put $Q=\operatorname{Tr}_2R$, $E_h=\mathbf1_{[\sigma,\infty)}(Q)$ with $\sigma>0$, and for $l\ge1$ let $a_l(v)$ be the Hilbert–Schmidt distance from $L_v$ to maps of rank at most $l$. There is a net $\mathcal N\subseteq E_hH$ with

$$
 \begin{aligned}
     \log|\mathcal N|&\le C l b^2\sigma^{-2}\epsilon^{-2}\log(2d),\\
     \operatorname{dist}(v,\mathcal N)
           &\le \|(I-E_h)v\|+\sqrt b\,a_l(v)/\sigma+\epsilon
                                     \qquad(\|v\|\le1).
 \end{aligned}
$$

**Proof.**
If $b=0$ then $A=0$, so the singleton $\{0\}$ works for both assertions. Suppose $b>0$. For the first assertion take $D=z\bar v^*$ of rank at most one and $B=I$. Testing against $x$ gives $\mathcal L^*D=(Az)v$. For the second use $B=Q^+$, the inverse of $Q$ on $E_h H$ extended by zero. Since $Q=\mathcal L^*\mathcal L$, $Q^+\mathcal L^*L_v=E_h v$.

Use a best rank-$l$ truncation $D$ of $L_v$, with $\|D\|_2\le\|L_v\|_2\le\sqrt b$ by the singular value decomposition. Then $\|Q^+\mathcal L^*(D-L_v)\|\le\sqrt b\,a_l(v)/\sigma$. Apply [column_net](#21_decoding/4_nets::lem::column_net) with $s=\sqrt b$ and $\|Q^+\|\le1/\sigma$. $\blacksquare$
