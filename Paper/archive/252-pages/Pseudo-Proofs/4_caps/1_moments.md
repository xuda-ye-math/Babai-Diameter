---
namespace: 4_caps/1_moments
imports: []
---

# Two even moments and a spherical cap

All Hilbert spaces here are finite dimensional, with no bound on dimension. Inner products are linear in the second argument. We write $\|Z\|_{L^p}=(\mathbb E|Z|^p)^{1/p}$ for a scalar random variable. We will compare two even moments of the inner product of independent samples. A small gap between the norms forces many samples into two opposite spherical caps.

---

<a id="4_caps/1_moments::def::slot_projection"></a>`def::slot_projection`

**Definition (Counting tensor slots).**
Let $E$ be a complex Hilbert space and $m\ge 1$ an integer. A symmetric tensor in $E^{\otimes m}$ is one fixed by all permutations of its slots. For a unit vector $w$, put $P_w=ww^*$. For $0<\delta<1$, let $\Pi_w$ be the projection in $E^{\otimes m}$ obtained by summing the tensor products of $m$ factors, each $P_w$ or $I-P_w$, in which at most $\delta m$ factors are $I-P_w$. The summands are mutually orthogonal.

On two copies of $E^{\otimes m}$ let $S_i$ exchange their $i$th slots. Put

$$
\mathcal S=\prod_{i=1}^m \frac{I+S_i}{2} .
$$

This is an orthogonal projection because the factors are commuting orthogonal projections.

---

<a id="4_caps/1_moments::lem::symmetric_tensor"></a>`lem::symmetric_tensor` << [def::slot_projection](#4_caps/1_moments::def::slot_projection)

**Lemma (Detecting a common direction).**
For fixed $0<\delta<1$ and $b>0$, there is no sequence of symmetric unit tensors $\psi\in E^{\otimes m}$, with $m\to\infty$ and possibly varying $E$, satisfying both

$$
\|\mathcal S(\psi\otimes\psi)\|^2\ge e^{-o(m)},
\qquad
\sup_{\|w\|=1}\|\Pi_w\psi\|^2\le e^{-bm}.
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
   Suppose both estimates of the lemma hold. Put $j=\lceil\sqrt{m(1-\log a_m)}\rceil$. Then $j=o(m)$ and $-\log a_m=o(j)$. Since $\sum_{i<j}\log(a_i/a_{i+1})\le-\log a_m$, there is an $r<j$ for which $a_{r+1}/a_r=1-o(1)$. Under the probability law with density $Q_r^2/\mathbb E Q_r^2$ relative to $\nu^{\otimes r}$, the expectation of $1-\operatorname{tr}D_r^2$ is $2(1-a_{r+1}/a_r)$. Consequently the event

   $$
   E_r=\{\operatorname{tr}D_r^2\ge1-\delta/8\}
   $$

   has probability $1-o(1)$ under that law.

   Now use the probability law $\mathbb P$ of density $Q_m$ relative to $\nu^{\otimes m}$. Its first $r$ coordinates have density $Q_r$. By Cauchy–Schwarz,

   $$
   \mathbb P(E_r)=\mathbb E Q_r\mathbf1_{E_r}
   \ \ge\ \frac{(\mathbb E Q_r^2\mathbf1_{E_r})^2}{\mathbb E Q_r^3}
   \ \ge\ (1-o(1))(2/3)^r a_r^2\ \ge\ e^{-o(m)}.
   $$

3. **A test chosen using the first slots.**
   Put $n=m-r$ and, for any unit $w$, let

   $$
   T_w=\frac{1}{n}\sum_{i=r+1}^m \mathbf1_{\{|\langle w,g_i\rangle|^2\ge1\}},
   \qquad b_0=(2-\delta/4)/e .
   $$

   On $E_r$ choose $w$ on the top eigenline of $D_r$. Its eigenvalue is at least $\operatorname{tr}D_r^2\ge1-\delta/8$, so this line is unique. The tests depend only on its projection, a measurable function of $D_r$. Off $E_r$ use any fixed direction. The single-slot integral for passing the test is

   $$
   \mathbb E\,gg^*\mathbf1_{\{|\langle w,g\rangle|^2\ge1\}}=(I+P_w)/e .
   $$

   Indeed the diagonal entry on $w$ is $\int_1^\infty x e^{-x}\,\mathrm dx=2/e$, the other diagonal entries are $1/e$, and the off-diagonal entries vanish. Conditional on the first $r$ samples under $\mathbb P$, the last $n$ have density $Q_m/Q_r$ relative to $\nu^{\otimes n}$. This is the squared absolute contraction of $\psi_r$ against those samples. The tensor $\psi_r$ is symmetric in its remaining slots almost surely. Integrating the other slots gives $I$ in each of them. Thus on $E_r$

   $$
   \mathbb E_{\mathbb P}(T_w\mid\mathcal F_r)
      =\operatorname{tr}\big(D_r(I+P_w)\big)/e
      \ge (2-\delta/8)/e .
   $$

   Since $T_w\le b_0+\mathbf1_{\{T_w\ge b_0\}}$, this implies

   <a id="4_caps/1_moments::ineq::adaptive_test"></a>`ineq::adaptive_test`
   $$
   \mathbb P\{T_{w(g_1,\ldots,g_r)}\ge b_0\}
       \ge \frac{\delta}{8e}\mathbb P(E_r)\ge e^{-o(m)} .
   $$

4. **A test fixed independently.**
   Let $\mathbb P_{\rm tail}$ denote the law of the last $n$ coordinates under $\mathbb P$. For fixed $w$, the passing and failing integral matrices are $(I+P_w)/e$ and $I-(I+P_w)/e$. Both are diagonal with respect to $\mathbb Cw\oplus w^\perp$.

   Thus the joint test outcomes can be sampled by first choosing a pattern of the two orthogonal subspaces in all $m$ slots, with probability the squared norm of the corresponding projection of $\psi$. Given the pattern, use independent Bernoulli probabilities $2/e$ on $\mathbb Cw$ and $1/e$ on $w^\perp$ in the last $n$ slots. This follows by expanding the tensor product of the integral matrices for every specified sequence of outcomes, with $I$ on the first $r$ slots.

   Patterns with fewer than $\delta n/2$ slots in $w^\perp$ in the last $n$ have at most $\delta m$ such slots in total for large $m$. Their combined probability is bounded by $\|\Pi_w\psi\|^2$. For all remaining patterns the conditional mean of $T_w$ is at most $(2-\delta/2)/e$. The probability that $T_w$ exceeds this mean by at least $\delta/(4e)$ is at most $\exp(-2n(\delta/(4e))^2)$.

   For any Bernoulli variable the logarithm of the moment generating function after centering has value and derivative zero at zero, and second derivative at most $1/4$ since it is a Bernoulli variance under exponential weighting. Multiplying the resulting bounds $e^{s^2/8}$ and using the exponential Markov inequality at $s=4\delta/(4e)$ gives this estimate. For some $b_1>0$ depending only on $b,\delta$, we have

   $$
   \sup_w\mathbb P_{\rm tail}\{T_w\ge b_0\}\le e^{-bm}+\exp(-2n(\delta/(4e))^2)
       \le e^{-b_1m}.
   $$

5. **The cost of dependence.**
   Contract $\psi$ against the last $n$ samples to get $u$ in the first $r$ slots. Integrating $Q_m$ over the first $r$ Gaussians gives $\|u\|^2$ since $\mathbb E gg^*=I$. This is the density of $\mathbb P_{\rm tail}$ relative to $\nu^{\otimes n}$. In particular $u\ne0$ almost surely under $\mathbb P_{\rm tail}$. Given such a tail the conditional law of the first $r$ Gaussians has density

   $$
       Q_m/\|u\|^2=|\langle g_1\otimes\cdots\otimes g_r,u/\|u\|\rangle|^2
   $$

   relative to $\nu^{\otimes r}$. The second moment recursion for unit tensors bounds the integral of the square of this density by $2^r$, including the case of the empty prefix $r=0$.

   Hence the full density of $\mathbb P$ relative to $\nu^{\otimes r}\otimes\mathbb P_{\rm tail}$ has $L^2$ norm at most $2^{r/2}$. Under this product law the chosen direction is independent of the tail. Cauchy–Schwarz therefore bounds the probability in [adaptive_test](#4_caps/1_moments::ineq::adaptive_test) by $2^{r/2}e^{-b_1m/2}$. Since $r=o(m)$ this is a contradiction. $\blacksquare$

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
   Put $\delta=\eta/10$. For any complex unit $w$, write $B=(I+P_w)/2$ and $F=\{|\langle w,v\rangle|^2>(1-\eta)t\}$. If $F$ holds, the real threshold is exceeded for at least one normalized nonzero real or imaginary part of $w$, since the squared modulus is the weighted mean of those real squares. Thus $\Pr(F)\le2e^{-m}$. The eigenvalues of $B$ are one on $w$ and $1/2$ on $w^\perp$, so $\Pi_w\preceq 2^{\delta m}B^{\otimes m}$. For $F'$ the corresponding event for $v'$, we get

   $$
   \begin{aligned}
   \|\Pi_w\mathbb E\mathbf1_{F^c}v^{\otimes m}\|^2
    &\le 2^{\delta m}\mathbb E\mathbf1_{F^c}\mathbf1_{(F')^c}|\langle v,Bv'\rangle|^m\\
    &\le 2^{\delta m}\left\|(|Z|+(1-\eta)t)/2\right\|_{L^m}^m\\
    &\le 2^{\delta m}(1-\eta/2)^m t^m
     \le e^{-2\eta m/5}t^m .
   \end{aligned}
   $$

   Here we used $|\langle v,P_wv'\rangle|\le(1-\eta)t$ on $F^c\cap(F')^c$, Minkowski's inequality with $\|Z\|_{L^m}\le t$ and $\delta\log 2-\eta/2\le-2\eta/5$. Before projection the other piece satisfies, by Cauchy–Schwarz,

   $$
   \|\mathbb E\mathbf1_F v^{\otimes m}\|^2
   \le \big(\Pr(F)\Pr(F')\big)^{1/2}\|Z\|_{L^{2m}}^m\le 2e^{-m}t^m .
   $$

   Adding the norms and dividing by $\sqrt p$ gives $\sup_w\|\Pi_w\psi\|^2\le e^{-\eta m/4}$ for large $m$. This contradicts [symmetric_tensor](#4_caps/1_moments::lem::symmetric_tensor). $\blacksquare$
