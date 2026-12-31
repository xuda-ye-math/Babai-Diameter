---
namespace: 4_caps/1_moments
imports: []
---

# Two even moments and a spherical cap

All Hilbert spaces here are finite dimensional, with no bound on dimension. Inner products are linear in the second argument. We write $\|Z\|_{L^p}=(\mathbb E|Z|^p)^{1/p}$ for a scalar random variable. We will compare two even moments of the inner product of independent samples. A small gap between the norms forces many samples into two opposite spherical caps.

---

<a id="4_caps/1_moments::def::slot_projection"></a>`def::slot_projection`

**Definition (Swapping corresponding tensor slots).**
Let $E$ be a complex Hilbert space and $m\ge 1$ an integer. A symmetric tensor in $E^{\otimes m}$ is one fixed by all permutations of its slots. For a unit vector $w$, put $P_w=ww^*$.

On two copies of $E^{\otimes m}$ let $S_i$ exchange their $i$th slots. Put

$$
\mathcal S=\prod_{i=1}^m \frac{I+S_i}{2} .
$$

This is an orthogonal projection because the factors are commuting orthogonal projections.

---

<a id="4_caps/1_moments::lem::symmetric_tensor"></a>`lem::symmetric_tensor` << [def::slot_projection](#4_caps/1_moments::def::slot_projection)

**Lemma (Exponential moments in a common direction).**
Let $m\to\infty$ and let $\psi\in E^{\otimes m}$ be symmetric unit tensors, with $E$ allowed to vary. Suppose $\|\mathcal S(\psi\otimes\psi)\|^2\ge e^{-o(m)}$. For each fixed $0<z<1/2$ put $B_w=(1-z)I+zP_w$. Then

$$
  \liminf_{m\to\infty}\frac1m\log\sup_{\|w\|=1}
          \langle\psi,B_w^{\otimes m}\psi\rangle\ge2z+2\log(1-z).
$$

**Proof.**

1. **A random contraction.**
   Let $g_1,\ldots,g_m$ be independent standard complex Gaussian vectors, each with law $\nu$. In an orthonormal basis the entries are independent with density $\pi^{-1}e^{-|z|^2}$ on $\mathbb C$. The law is invariant under unitary changes of basis since the joint density depends only on the norm. In polar coordinates the squared modulus of each entry is exponential of mean one.

   Contract the first $i$ slots of $\psi$ by $g_1^*\otimes\cdots\otimes g_i^*$. Write the resulting tensor as $\sqrt{Q_i}\,\psi_i$ with $\psi_i$ of norm one, so $Q_0=1$ and $Q_m=|\langle g_1\otimes\cdots\otimes g_m,\psi\rangle|^2$. At $Q_i=0$ use any fixed unit tensor, since all further contractions then vanish.

   For $0\le i<m$ write $\psi_i=\sum_k u_k\otimes e_k$ with $(e_k)$ an orthonormal basis of the last $m-i-1$ slots. Then $D_i=\sum_k u_k u_k^*$ is positive semidefinite of trace one. It satisfies $\langle\psi_i,(A\otimes I)\psi_i\rangle=\operatorname{tr}(D_i A)$ for every matrix $A$ on the next slot. With $\mathcal F_i$ the information in the first $i$ samples we have

   $$
   Q_{i+1}=Q_i g_{i+1}^*D_i g_{i+1}.
   $$

   Conditionally on $\mathcal F_i$, the last factor is a convex combination of independent mean-one exponentials with weights the eigenvalues of $D_i$. Its variance is $\operatorname{tr}D_i^2$ since each exponential has variance one. Thus $Q_i$ is a nonnegative martingale and

   $$
   \mathbb E(Q_{i+1}^2\mid\mathcal F_i)=Q_i^2(1+\operatorname{tr}D_i^2),
   \qquad \mathbb E Q_i^3\le 6^i .
   $$

   The cubic bound follows by conditioning and convexity, since the third moment of an exponential of mean one is six. Set $a_i=2^{-i}\mathbb E Q_i^2$. These numbers decrease weakly from one because $\operatorname{tr}D_i^2\le1$. This estimate holds for any unit tensor.

   For a single Gaussian vector $g$, the matrix $\mathbb E(gg^*)^{\otimes 2}$ equals $I+S$ with $S$ the swap. Indeed its entry at row $(p,q)$ and column $(s,t)$ is $\delta_{ps}\delta_{qt}+\delta_{pt}\delta_{qs}$ by independence, circular symmetry and the fourth absolute moment two. Applying this identity in every slot gives

   $$
   a_m=\langle\psi\otimes\psi,\mathcal S(\psi\otimes\psi)\rangle
       =\|\mathcal S(\psi\otimes\psi)\|^2 .
   $$

2. **An early observation of high purity.**
   Put $j=\lceil\sqrt{m(1-\log a_m)}\rceil$. Then $j=o(m)$ and $-\log a_m=o(j)$. Since $\sum_{i<j}\log(a_i/a_{i+1})\le-\log a_m$, there is an $r<j$ for which $a_{r+1}/a_r=1-o(1)$. Under the probability law with density $Q_r^2/\mathbb E Q_r^2$ relative to $\nu^{\otimes r}$, the mean of $1-\operatorname{tr}D_r^2$ is $\tau=2(1-a_{r+1}/a_r)=o(1)$. By Markov's inequality the event $E_r=\{1-\operatorname{tr}D_r^2\le\sqrt\tau+1/m\}$ has probability $1-o(1)$ under that law.

   Now use the probability law $\mathbb P$ of density $Q_m$ relative to $\nu^{\otimes m}$. Its first $r$ coordinates have density $Q_r$. By Cauchy–Schwarz,

   $$
   \mathbb P(E_r)=\mathbb E Q_r\mathbf1_{E_r}
   \ \ge\ \frac{(\mathbb E Q_r^2\mathbf1_{E_r})^2}{\mathbb E Q_r^3}
   \ \ge\ (1-o(1))(2/3)^r a_r^2\ \ge\ e^{-o(m)}.
   $$

3. **A direction chosen from the first slots.**
   Write $n=m-r$ and $T_w=\sum_{i>r}|\langle w,g_i\rangle|^2$. For a fixed unit $w$,

   $$
       \mathbb E_\nu gg^*e^{z|\langle w,g\rangle|^2}=(1-z)^{-2} B_w .
   $$

   Indeed the entry along $w$ is $\int_0^\infty x e^{-(1-z)x}\,\mathrm dx=(1-z)^{-2}$, the other diagonal entries are $(1-z)^{-1}$ and the off-diagonal entries vanish. Differentiating at zero gives $\mathbb E_\nu gg^*|\langle w,g\rangle|^2=I+P_w$.

   On $E_r$ choose the top eigenline of $D_r$, with projection $P_w$. Its eigenvalue is at least $\operatorname{tr}D_r^2=1-o(1)$, so the line is unique for large $m$ and its projection is measurable. Elsewhere take a fixed line. Under $\mathbb P$ the conditional density of the tail given $\mathcal F_r$ is $Q_m/Q_r$, the squared contraction of $\psi_r$ against the last $n$ vectors. By symmetry of these slots and $\mathbb E_\nu gg^*=I$, on $E_r$ we have

   $$
     \mathbb E_{\mathbb P}(T_w\mid\mathcal F_r)
         =n\operatorname{tr}(D_r(I+P_w))\ge n(2-o(1)).
   $$

   Conditional Jensen and the lower bound on $\mathbb P(E_r)$ give

   <a id="4_caps/1_moments::ineq::adaptive_test"></a>`ineq::adaptive_test`
   $$
     \left(\mathbb E_{\mathbb P} e^{zT_w/2}\right)^2
        \ge \mathbb P(E_r)^2 e^{zn(2-o(1))}\ge e^{2zm-o(m)} .
   $$

4. **A fixed direction.**
   Contracting $\psi$ against the tail alone gives a tensor $u$ on the first $r$ slots. The tail law $\mathbb P_{\rm tail}$ has density $\|u\|^2$ relative to $\nu^{\otimes n}$ since each integrated slot gives $I$. Thus relative to $\mu=\nu^{\otimes r}\otimes\mathbb P_{\rm tail}$ the density of $\mathbb P$ is

   $$
       Q_m/\|u\|^2=|\langle g_1\otimes\cdots\otimes g_r,u/\|u\|\rangle|^2
       \quad\text{almost surely}.
   $$

   For each nonzero $u$ its second moment over the first $r$ samples is at most $2^r$ by step 1, also for $r=0$. Under $\mu$ the chosen line is independent of the tail. Cauchy–Schwarz gives

   $$
      \left(\mathbb E_{\mathbb P} e^{zT_w/2}\right)^2
          \le 2^r\mathbb E_\mu e^{zT_w}
          \le 2^r\sup_{\|v\|=1}\mathbb E_{\mathbb P_{\rm tail}} e^{zT_v}.
   $$

   For a fixed $v$, integrate the first $r$ slots to $I$ and use the identity in step 3 on each remaining slot. Since $I\preceq (1-z)^{-1}B_v$,

   $$
     \begin{aligned}
       \mathbb E_{\mathbb P_{\rm tail}} e^{zT_v}
          &=(1-z)^{-2n}\langle\psi,(I^{\otimes r}\otimes B_v^{\otimes n})\psi\rangle\\
          &\le (1-z)^{-2n-r}\langle\psi,B_v^{\otimes m}\psi\rangle .
     \end{aligned}
   $$

   Compare with [adaptive_test](#4_caps/1_moments::ineq::adaptive_test), take logarithms and divide by $m$. Since $r=o(m)$, the claimed lower bound follows. $\blacksquare$

---

<a id="4_caps/1_moments::lem::two_moments"></a>`lem::two_moments`

**Lemma (Two even moments).**
For every $0<\eta<1/10$ there are constants $c_\eta>0$ and $m_\eta$ with the following property. Let $v,v'$ be independent samples from the same distribution on a real unit sphere, let $Z=\langle v,v'\rangle$, and let $m\ge m_\eta$ be even. If $0<t\le1$ and

$$
\|Z\|_{L^{2m}}\le t,\qquad \|Z\|_{L^m}\ge(1-c_\eta)t,
$$

there is a real unit vector $w$ such that

$$
\Pr\{|\langle w,v\rangle|^2>(1-\eta)t\}>e^{-m}.
$$

**Proof.**

1. **Symmetrization.**
   Suppose the assertion fails for some fixed $\eta$. For every integer $k\ge2$ choose a counterexample with $c_\eta=1/k$ and $m_\eta=2k$. Then $\|Z\|_{L^m}\ge (1-o(1))t$, and the probability in the conclusion is at most $e^{-m}$ for every real unit vector $w$. In the complexification of the real space put

   $$
   p=\mathbb E Z^m=\|\mathbb E v^{\otimes m}\|^2\ge t^m e^{-o(m)},\qquad
   \psi=p^{-1/2}\mathbb E v^{\otimes m},\qquad \Psi=\mathbb E v^{\otimes 2m}.
   $$

   The formula for $p$ follows from independence, evenness of $m$ and $(1-1/k)^m=e^{-o(m)}$. The symmetric tensor $\Psi$ is fixed by the projection $\mathcal S$ of [slot_projection](#4_caps/1_moments::def::slot_projection). Since $\psi$ has real coordinates,

   $$
   \langle\psi\otimes\psi,\Psi\rangle
     =\mathbb E\langle\psi,v^{\otimes m}\rangle^2
     \ge \big(\mathbb E\langle\psi,v^{\otimes m}\rangle\big)^2=p .
   $$

   By Cauchy–Schwarz, $\|\mathcal S(\psi\otimes\psi)\|^2\ge p^2/\|\Psi\|^2\ge e^{-o(m)}$, using $\|\Psi\|^2=\mathbb E Z^{2m}\le t^{2m}$.

2. **Bounds in a fixed direction.**
   Put $z=\eta/4$, $B_w=(1-z)I+zP_w$ for a complex unit $w$ and $F=\{|\langle w,v\rangle|^2>(1-\eta)t\}$. The squared modulus is a weighted mean of squared real inner products with the normalized nonzero real and imaginary parts of $w$. Thus $\Pr(F)\le2e^{-m}$.

   Set $A=(B_w^{1/2})^{\otimes m}$ and let $F'$ be the corresponding event for $v'$. Outside $F\cup F'$ we have $|\langle v,P_w v'\rangle|\le(1-\eta)t$. Independence and Minkowski's inequality with $\|Z\|_{L^m}\le t$ give

   $$
    \begin{aligned}
     \|A\mathbb E\mathbf1_{F^c}v^{\otimes m}\|^2
       &\le\mathbb E\mathbf1_{F^c}\mathbf1_{(F')^c}|\langle v,B_w v'\rangle|^m\\
       &\le\|(1-z)|Z|+z(1-\eta)t\|_{L^m}^m\le (1-z\eta)^m t^m .
    \end{aligned}
   $$

   Since $A$ is a contraction, Cauchy–Schwarz gives

   $$
      \|A\mathbb E\mathbf1_F v^{\otimes m}\|^2
       \le\|\mathbb E\mathbf1_F v^{\otimes m}\|^2
       \le\Pr(F)\|Z\|_{L^{2m}}^m\le2e^{-m}t^m .
   $$

   Adding the norms and dividing by $\sqrt p$ gives $\limsup m^{-1}\log\sup_w\|A\psi\|^2\le\log(1-z\eta)$, since $1-z\eta>e^{-1}$. But $\|A\psi\|^2=\langle\psi,B_w^{\otimes m}\psi\rangle$, contradicting [symmetric_tensor](#4_caps/1_moments::lem::symmetric_tensor) because

   $$
      2z+2\log(1-z)\ge-z^2/(1-z)>-z\eta\ge\log(1-z\eta).
   $$

   The first inequality follows by summing the logarithmic series from degree two. $\blacksquare$
