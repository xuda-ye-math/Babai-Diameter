---
namespace: 14_orders/3_single
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - 1_Gaussian.md
  - 2_pair.md
---

# The order of a prescribed element

A bound on the frequency of a given order need not control an element selected in advance. We randomize the conjugating element while keeping the prescribed element fixed. The representation used to test the resulting random pair will be a direct sum of copies of an exact representation.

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

<a id="14_orders/3_single::prop::single"></a>`prop::single` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Proposition (A lower bound on the order of each element).**
Let $(D_z)$ be increasing balls in finite groups $Q$. Let $K\to\infty$ through integers, $F\gg K^{12}$, and $s>0$. Put

$$
     \Gamma(z)=\max_{1\ne x\in D_z} h(C_Q(x)\cap D_z),
$$

with empty maximum zero. Suppose

$$
     h(D_s)\ge F,\qquad \Gamma(Ks)\le F/3,\qquad
     h(D_{4s})-h(D_s)+\Gamma(4s)=o(F/K).
$$

Let $U$ be an exact finite-dimensional orthogonal or unitary representation, $E$ an orthogonal projection of rank $d\ge1$, and $\sigma=E\sigma E$ a state with $d\|\sigma\|\le L$. Set $a=100Ks$. Suppose for some integer $J\ge1$ and $0<\epsilon<1/16$ one has

$$
 \begin{aligned}
  dK^{600}\log K&=o(F),\\
  \frac{\log(2L)}J+\epsilon\log(2L/\epsilon)&\ll K^{-800},\\
  \|(I-E)U_z\sqrt\sigma\|_2&\le\epsilon
                         &&(z\in D_{(2J+1)a}),\\
  |\operatorname{tr}(\sigma U_z)|&\ll K^{-40}
                         &&(1\ne z\in D_{(2J+1)a}).
 \end{aligned}
$$

Then for all sufficiently large indices every $1\ne y\in D_s$ has order greater than $K$.

**Proof.**

1. **Projection for the common domain.**
   Use [plateau](1_Gaussian.md#14_orders/1_Gaussian::lem::plateau) with the given $a,J,L,\epsilon$. As $L\ge1$, the numerical hypothesis also gives $\epsilon\ll K^{-800}$. The resulting state $\rho$ has rank at most $d$ and satisfies

   $$
     \|\sqrt\rho U_z-U_z\sqrt\rho\|_2\ll K^{-400}\quad(z\in D_a),\qquad
     |\operatorname{tr}(\rho U_z)|\ll K^{-40}\quad(1\ne z\in D_a).
   $$

   Apply [copies](#14_orders/3_single::lem::copies) with $N=\lceil d K^{600}\rceil$. It gives $r\asymp N$ and $r\log K=o(F)$. For the resulting projection $P_0$ and the state $\widehat\rho=P_0/r$ in $\widehat U$,

   $$
    \begin{aligned}
      \|P_0\widehat U_z-\widehat U_zP_0\|_2^2
         &\ll N(K^{-600}+K^{-400})\ll rK^{-400}
                                        &&(z\in D_a),\\
      |\operatorname{tr}(\widehat\rho\widehat U_z)|
         &\ll K^{-40}+K^{-600}\ll K^{-40}
                                        &&(1\ne z\in D_a).
    \end{aligned}
   $$

   In particular the domination in [compression](2_pair.md#14_orders/2_pair::as::compression) holds with $\tau=0$ and $P_0=r\widehat\rho$.

2. **A random conjugate of the given element.**
   Suppose on a subsequence that some $1\ne y\in D_s$ has order $2\le t\le K$. Fix such a $y$ in each instance. Choose $g,H$ independently and uniformly from $D_s$ and set

   $$
       X=gyg^{-1},\qquad Y=HX^{-1}.
   $$

   For any $1\le i<t$, two choices $g,g'$ giving the same $X^i$ have $(g')^{-1}g\in C_Q(y^i)\cap D_{2s}$. Here $y^i$ is nonidentity and belongs to $D_{Ks}$ by [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls). Fixing one choice $g'$ in a nonempty fiber therefore bounds the size of that fiber by $e^{\Gamma(Ks)}$, since $2s\le Ks$. Thus each point probability of $X^i$ is at most

   $$
       \exp(\Gamma(Ks)-h(D_s))\le e^{-2F/3}.
   $$

   Conditioning on $H$ leaves $X$ unchanged in law, so $HX^iH^{-1}$ has the same bound on point probabilities. Conditioning on $X$ instead, each $HX^i$ with $0\le i<t$ has maximum point probability $e^{-h(D_s)}$. The same estimates hold for inverses. This verifies [lists](2_pair.md#14_orders/2_pair::as::lists) for $(X,H)$, including any occurrences of $HX^i=1$.

   Since $X^i=gy^ig^{-1}$, each list value belongs to $D_{(K+4)s}$ and every difference of two list values belongs to $D_{2(K+4)s}\subseteq D_a$. The preceding projection bounds now verify all of [compression](2_pair.md#14_orders/2_pair::as::compression). By [rotation](2_pair.md#14_orders/2_pair::prop::rotation),

   $$
               \mathsf I(H;Y)\ge c_0 F/t\ge c_0 F/K.
   $$

3. **Information from the smaller ball.**
   For $X$ itself the same fiber argument only needs $y\in D_s$ and $(g')^{-1}g\in D_{2s}$. Thus its maximum point probability is at most $\exp(\Gamma(4s)-h(D_s))$. Since entropy is the mean of the negative log probability, $\mathsf H(X)\ge h(D_s)-\Gamma(4s)$. Also $Y\in D_{4s}$, so $\mathsf H(Y)\le h(D_{4s})$ by nonnegativity of relative entropy against the uniform law<sup>[observation](1_Gaussian.md#14_orders/1_Gaussian::def::observation)</sup>.

   For fixed $H$ the map $X\mapsto HX^{-1}$ is bijective, and $X$ is independent of $H$. Thus $\mathsf H(Y\mid H)=\mathsf H(X)$, and by [information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information),

   $$
      \mathsf I(H;Y)=\mathsf H(Y)-\mathsf H(X)
          \le h(D_{4s})-h(D_s)+\Gamma(4s)=o(F/K).
   $$

   This contradicts the lower bound for the law constructed from $y$. $\blacksquare$
