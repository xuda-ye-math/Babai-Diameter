---
namespace: 14_orders/3_single
imports:
  - ../1_foundations/1_notation.md
  - 2_pair.md
---

# The order of a prescribed element

There are two ways to supply the projection for a difference of random samples. When a single spectral cut would lose too much mass, we round the entire state in a direct sum. With either projection the same conjugacy count tests an element chosen in advance.

---

<a id="14_orders/3_single::lem::copies"></a>`lem::copies` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Lemma (Rounding a state to a projection in a direct sum).**
Let $U$ be a finite-dimensional orthogonal or unitary representation of a finite group $Q$. Let $\rho$ be a state of rank at most a positive integer $d$. For every integer $N>d$ there is an orthogonal projection $P_0$ of rank $N-d\le r\le N$ in the representation $\widehat U=U^{\oplus N}$ such that for every $z\in Q$,

$$
 \begin{aligned}
    \left|r^{-1}\operatorname{tr}(P_0\widehat U_z)
                           -\operatorname{tr}(\rho U_z)\right|&\le 2d/N,\\
    \|P_0\widehat U_z-\widehat U_zP_0\|_2^2
        &\le 2d+2N\|\sqrt\rho U_z-U_z\sqrt\rho\|_2.
 \end{aligned}
$$

**Proof.**
Choose an orthonormal eigenbasis of $\rho$ on the full representation space, with eigenvalues $\lambda_i$ including zeros. Put $n_i=\lfloor N\lambda_i\rfloor$. In copy $p$, $1\le p\le N$, retain the basis vectors with $n_i\ge p$, and let $P_0$ project onto the direct sum of these subspaces. Then $r=\sum_i n_i$ and $0\le N-r\le d$. Since

$$
 \sum_i\left|\frac{n_i}r-\lambda_i\right|
   \le\sum_i\left(\frac{n_i}r-\frac{n_i}N\right)
       +\sum_i\left(\lambda_i-\frac{n_i}N\right)
   =2\frac{N-r}N,
$$

comparison of the diagonals of $U_z$ gives the coefficient estimate.

For each ordered pair of coordinates $i,j$ the projection indicators differ on exactly $|n_i-n_j|$ copies. Write $u_{ij}=(U_z)_{ij}$. We get

$$
 \|P_0\widehat U_z-\widehat U_zP_0\|_2^2
   =\sum_{i,j}|u_{ij}|^2|n_i-n_j|
   \le 2d+N\sum_{i,j}|u_{ij}|^2|\lambda_i-\lambda_j|.
$$

Indeed the excess from rounding is at most one per pair and vanishes for two zero eigenvalues. The remaining pairs are covered by at most $d$ rows and $d$ columns, each of squared norm one. Cauchy–Schwarz gives

$$
 \begin{aligned}
   \sum_{i,j}|u_{ij}|^2|\lambda_i-\lambda_j|
   &\le
    \left(\sum_{i,j}|u_{ij}|^2(\sqrt{\lambda_i}-\sqrt{\lambda_j})^2\right)^{1/2}
    \left(\sum_{i,j}|u_{ij}|^2(\sqrt{\lambda_i}+\sqrt{\lambda_j})^2\right)^{1/2}\\
   &\le2\|\sqrt\rho U_z-U_z\sqrt\rho\|_2.
 \end{aligned}
$$

The second factor is at most two since its square is bounded by $2\sum_{i,j}|u_{ij}|^2(\lambda_i+\lambda_j)=4$. $\blacksquare$

---

<a id="14_orders/3_single::prop::single"></a>`prop::single` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Proposition (Order of a prescribed element).**
Let $(D_a)$ be increasing balls in a finite group $Q$. For $s>0$ put $F=h(D_{4s})$ and take independent uniform $A,B$ in $D_{4s}$. Write $p_t=\Pr(\operatorname{ord}(A^{-1}B)=t)$. For every $1\ne y\in D_s$ we have

$$
   p_{\operatorname{ord}(y)}
    \ge \exp\left(-2\big(F-h(D_s)\big)-h(C_Q(y)\cap D_{2s})\right).
$$

Consequently, on any sequence with $K\to\infty$ and $F>0$, suppose the conclusion of [pair](2_pair.md#14_orders/2_pair::prop::pair) holds on the balls $V_a=D_{4sa}$ and
$2(F-h(D_s))+h(C_Q(y)\cap D_{2s})=o(F/K)$.
Then $\operatorname{ord}(y)>K$ eventually.

**Proof.**
Map $g\in D_s$ to $gyg^{-1}\in D_{3s}$. Fixing $g_0$ in a fibre, the map $g\mapsto g_0^{-1}g$ injects that fibre into $C_Q(y)\cap D_{2s}$. For each distinct image $y'$ and each $a\in D_s$, the ordered pair $(a,ay')$ lies in $D_{4s}^2$ and determines both $a$ and $y'$. The difference has order $\operatorname{ord}(y)$, so

$$
 p_{\operatorname{ord}(y)}
   \ge\frac{|D_s|^2}{|D_{4s}|^2\,|C_Q(y)\cap D_{2s}|}.
$$

This proves the first claim. An order $2\le t\le K$ would give $-\log p_t\ge cF/t\ge cF/K$, contradicting the lower bound on $p_t$. $\blacksquare$
