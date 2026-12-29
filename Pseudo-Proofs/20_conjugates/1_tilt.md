---
namespace: 20_conjugates/1_tilt
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../19_paths/4_linearization.md
---

# Tilting a finite law and controlling one column

We choose one law that controls several random vectors at once. For a vector of the form $CU_yw$, a product of independent group elements then bounds its variance in terms of the size of a product set. All spaces here are finite-dimensional real Euclidean spaces. We use natural logarithms, $h(A)=\log|A|$<sup>[scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)</sup> and the unnormalized Hilbert–Schmidt norm<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>.

---

<a id="20_conjugates/1_tilt::lem::tilt"></a>`lem::tilt` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [19_paths/4_linearization::def::subgaussian](../19_paths/4_linearization.md#19_paths/4_linearization::def::subgaussian)

**Lemma (One law for several vectors).**
Let $\nu$ be the uniform law on a finite nonempty set $\Omega$. Let $a_j:\Omega\to E_j$ be a finite family of vector-valued functions satisfying $\sum_j\|a_j(y)\|^2\le K$ for every $y\in\Omega$. For every $\tau>0$ there is a probability law $\mu$ on $\Omega$ such that

$$
   0<\frac{\mu(y)}{\nu(y)}\le e^{K/\tau},\qquad
   \mu(S)\ge\tfrac12\ \Longrightarrow\
       h(S)\ge h(\Omega)-K/\tau-\log 2 .
$$

Under $\mu$, each $d_j=a_j-\mathbb E_\mu a_j$ has subgaussian variance proxy $\tau/2$<sup>[subgaussian](../19_paths/4_linearization.md#19_paths/4_linearization::def::subgaussian)</sup>. In particular, for every $j$ and every fixed linear map $T:E_j\to V$ to a Euclidean space,

$$
       \mathbb E_\mu d_jd_j^*\preceq(\tau/2)I,\qquad
       \mathbb E_\mu\|Td_j\|^2\le(\tau/2)\|T\|_2^2 .
$$

**Proof.**
Write $a=(a_j)_j$ in the orthogonal direct sum of the spaces $E_j$. Choose $m$ maximizing

$$
                 \Phi(m)=\mathbb E_\nu \exp(-\|a-m\|^2/\tau).
$$

This continuous function tends to zero as $\|m\|\to\infty$ and satisfies $\Phi(0)\ge e^{-K/\tau}>0$, so it attains its maximum. Set

$$
             \mu(y)=\frac{\nu(y)}{\Phi(m)}\exp(-\|a(y)-m\|^2/\tau).
$$

The density bound follows from $\Phi(m)\ge\Phi(0)$. Summing over $S$ gives $\mu(S)\le e^{K/\tau}|S|/|\Omega|$, which implies the asserted size bound.

The gradient at $m$ is $2\Phi(m)\mathbb E_\mu(a-m)/\tau$, so $m=\mathbb E_\mu a$. For every vector $v$ in the direct sum, expansion of the square gives

$$
     1\ge\frac{\Phi(m+\tau v/2)}{\Phi(m)}
       =e^{-\tau\|v\|^2/4}\mathbb E_\mu e^{\langle v,a-m\rangle}.
$$

Taking $v$ supported in the $j$-th summand proves the asserted proxy. Part 3 of [entropy](../19_paths/4_linearization.md#19_paths/4_linearization::lem::entropy) gives the covariance bound. Taking the trace of $T(\mathbb E_\mu d_jd_j^*)T^*$ gives the last inequality. $\blacksquare$

---

<a id="20_conjugates/1_tilt::lem::column"></a>`lem::column` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (One column on a subset of group elements).**
Let $U$ be an orthogonal representation of a finite group $Q$ on $E$, let $C:E\to V$ be linear with $\|C\|\le1$, and let $w\in E$ satisfy $\|w\|\le1$. Suppose $\varnothing\ne B\subseteq Q$ and

$$
                 \|C(U_y-I)\|_2\le\varepsilon\qquad(y\in B).
$$

Given $\tau>0$ and an integer $N\ge1$, put

$$
      B^N=\{y_1\cdots y_N:y_1,\ldots,y_N\in B\},\qquad
      d_0=N\varepsilon\sqrt\tau+\sqrt{\frac{\tau h(B^N)}{N}} .
$$

For every nonempty $\Omega\subseteq B$ there is a nonempty $\Omega'\subseteq\Omega$ such that

$$
     h(\Omega')\ge h(\Omega)-1/\tau-\log 2,\qquad
     \|C(U_y-U_z)w\|\le 4\sqrt{d_0}\qquad(y,z\in\Omega').
$$

**Proof.**

1. **An index with little information.**
   Apply [tilt](#20_conjugates/1_tilt::lem::tilt) on $\Omega$ with the single vector $a(y)=CU_yw$, using $K=1$. Put $d(y)=a(y)-\mathbb E_\mu a$. Let $Y_1,\ldots,Y_N$ be independent with law $\mu$, and set $Z_0=1$ and $Z_i=Y_1\cdots Y_i$. With entropy and mutual information as in [information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information),

   $$
     \mathsf I(Y_i;Z_i)
       =\mathsf H(Z_i)-\mathsf H(Z_i\mid Y_i)
       =\mathsf H(Z_i)-\mathsf H(Z_{i-1}).
   $$

   Indeed, conditional on $Y_i=y$, the law of $Z_i$ is the law of $Z_{i-1}$ translated on the right by $y$. As $Z_0$ is constant, summing over $i$ gives

   $$
       \sum_{i=1}^N\mathsf I(Y_i;Z_i)
           =\mathsf H(Z_N)\le h(B^N).
   $$

   The last bound holds since $Z_N\in B^N$ and the entropy of a law $(p_z)$ is at most $\log\sum_{p_z>0}p_z(1/p_z)$ by concavity of $\log$. Choose $i$ with $\mathsf I(Y_i;Z_i)\le h(B^N)/N$. The proxy $\tau/2$ and part 3 of [entropy](../19_paths/4_linearization.md#19_paths/4_linearization::lem::entropy) give

   $$
       \mathbb E\|\mathbb E(d(Y_i)\mid Z_i)\|^2
             \le\tau\mathsf I(Y_i;Z_i)\le \frac{\tau h(B^N)}{N}.
   $$

2. **Inserting the prefix.**
   Write $D=d(Y_i)$ and $T=C(U_{Z_{i-1}}-I)$. Since $\mathbb E D=0$ and $U_{Z_i}=U_{Z_{i-1}}U_{Y_i}$,

   $$
      \begin{aligned}
       \mathbb E\|D\|^2
          &=\mathbb E\langle CU_{Y_i}w,D\rangle\\
          &=\mathbb E\langle CU_{Z_i}w,\mathbb E(D\mid Z_i)\rangle
             -\mathbb E\langle U_{Y_i}w,T^*D\rangle\\
          &\le \sqrt{\tau h(B^N)/N}
                +\big(\mathbb E\|T^*D\|^2\big)^{1/2}.
      \end{aligned}
   $$

   The inequality uses Cauchy–Schwarz and the norm bounds on $C,w$. For every realization of the prefix,

   $$
     T=\sum_{k=1}^{i-1} C(U_{Y_k}-I)U_{Y_{k+1}\cdots Y_{i-1}},
     \qquad \|T\|_2\le (i-1)\varepsilon ,
   $$

   by telescoping from the left and invariance under right multiplication by an orthogonal matrix. An empty product acts as the identity and the empty sum is zero. Conditional on $Z_{i-1}$ the map $T^*$ is fixed and $Y_i$ still has law $\mu$. The second moment bound of [tilt](#20_conjugates/1_tilt::lem::tilt) now yields

   $$
       \mathbb E(\|T^*D\|^2\mid Z_{i-1})
          \le(\tau/2)\|T^*\|_2^2\le(\tau/2)N^2\varepsilon^2 .
   $$

   Consequently $\mathbb E_\mu\|d\|^2\le d_0$.

3. **Selecting the subset.**
   Take $\Omega'$ to consist of the $y\in\Omega$ with $\|d(y)\|\le 2\sqrt{d_0}$. If $d_0>0$, Markov's inequality gives $\mu(\Omega')\ge3/4$. For $d_0=0$ this mass is one. The size bound follows from [tilt](#20_conjugates/1_tilt::lem::tilt) with $K=1$, and the triangle inequality applied to $d(y)-d(z)$ gives the diameter bound. $\blacksquare$
