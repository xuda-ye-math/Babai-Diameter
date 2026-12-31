---
namespace: 19_paths/4_linearization
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - 1_increments.md
  - 2_bridge.md
  - 3_rank.md
---

# Linearization on arbitrarily small scales

The true second derivative controls bounded deterministic perturbations. For random directions, a sharper estimate uses the trace of a local Gaussian derivative on a neighborhood. We compare an empirical average of derivatives with the true derivative by conditioning on the observations. All probability and entropy expressions use natural logarithms.

---

<a id="19_paths/4_linearization::def::subgaussian"></a>`def::subgaussian`

**Definition (Directions and variance proxies).**
A centered real random vector $d$ has subgaussian variance proxy $q>0$ if

$$
     \mathbb E\exp\langle h,d\rangle\le\exp(q\|h\|^2/2)
                     \qquad\text{for every real vector }h.
$$

If $A$ is a fixed linear map and $\|A\|\le b$ for some $b>0$, then $Ad$ has proxy $b^2 q$ by testing against $A^*h$.

---

<a id="19_paths/4_linearization::def::observation"></a>`def::observation` << [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Definition (Information from an observation).**
For finite laws $\mu,\nu$ with $\mu$ supported on the support of $\nu$, use

$$
           D(\mu\Vert\nu)=\sum_{\mu_i>0}\mu_i\log(\mu_i/\nu_i).
$$

For positive densities $p,r$ use $D(p\Vert r)=\int p(y)\log(p(y)/r(y))\,dy$. Let $X$ be a finite random variable with probabilities $p_x>0$ on its support. An observation $Y$ is either finite or, given $X=x$, has a nonsingular Gaussian law on a common real Euclidean space. Write $p(y\mid x)$ for its conditional mass or density, $p(y)=\sum_x p_x p(y\mid x)$, and $p(x\mid y)=p_xp(y\mid x)/p(y)$ for $p(y)>0$. Put

$$
      \mathsf I(X;Y)=\mathbb E_Y D\big(p(\cdot\mid Y)\Vert(p_x)_x\big),
$$

where the first law in $D$ is the conditional law of $X$. For finite $Y$ this is the mutual information of [information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), as expanding the logarithm of $p(y\mid x)/p(y)$ gives $\mathsf H(Y)-\mathsf H(Y\mid X)$.

---

<a id="19_paths/4_linearization::lem::entropy"></a>`lem::entropy` << [def::subgaussian](#19_paths/4_linearization::def::subgaussian), [def::observation](#19_paths/4_linearization::def::observation), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Bounds by relative entropy).**
Use a finite input $X$ and an observation $Y$ as in [observation](#19_paths/4_linearization::def::observation).

1. For finite laws $\mu,\nu$ as in [observation](#19_paths/4_linearization::def::observation) and any real function $g$ on their finite space,

   $$
      \mathbb E_\mu g\le D(\mu\Vert\nu)+\log\mathbb E_\nu e^g .
   $$

   Equality holds exactly when $\mu$ has density $e^g/\mathbb E_\nu e^g$ relative to $\nu$.
2. Let $r$ be any positive reference law on the finite output set or any nonsingular Gaussian reference law in the continuous case. Then

   $$
    \mathsf I(X;Y)
        = \mathbb E_X D(p(\cdot\mid X)\Vert r)-D(p(\cdot)\Vert r)
        \le \mathbb E_X D(p(\cdot\mid X)\Vert r),
   $$

   where both divergences on the right concern laws of $Y$.
3. If $d=d(X)$ is centered with proxy $q$, then

   $$
      \mathbb E dd^*\preceq qI,\qquad
      \mathbb E\|\mathbb E(d\mid Y)\|^2\le 2q\mathsf I(X;Y).
   $$

**Proof.**

1. **Changing measure.**
   Relative entropy is nonnegative, since the expectation of $u\log u$ for the likelihood ratio $u$ under the second law is at least $(\mathbb E u)\log(\mathbb E u)=0$ by convexity. Equality requires $u=1$ almost surely by strict convexity. Apply this to $\mu$ and the law with density $e^g/\mathbb E_\nu e^g$ relative to $\nu$ and expand.

2. **Reference law.**
   Under the joint law,

   $$
        \log\frac{p(Y\mid X)}{r(Y)}
        =\log\frac{p(X\mid Y)}{p_X}+\log\frac{p(Y)}{r(Y)},
   $$

   with $p_X$ denoting $p_x$ evaluated at $X=x$. Take expectations and use the definition of [observation](#19_paths/4_linearization::def::observation) and nonnegativity of the last expected logarithm from the same convexity argument. The integrals exist in the Gaussian case since the logarithms of the densities and of their finite mixture grow at most quadratically, using any one positive-weight component for a lower bound on the mixture.

3. **Covariance and posterior mean.**
   For any fixed $h$ compare second derivatives at zero of $\mathbb E e^{t\langle h,d\rangle}$ and $e^{q t^2\|h\|^2/2}$. The functions agree at zero and the second majorizes the first by [subgaussian](#19_paths/4_linearization::def::subgaussian), so $\mathbb E\langle h,d\rangle^2\le q\|h\|^2$. For fixed $y$ let $m_y=\mathbb E(d\mid Y=y)$. Apply part 1 to the conditional law of $X$ relative to its marginal with $g(x)=\langle h,d(x)\rangle$. Then

   $$
       \langle h,m_y\rangle\le D\big(p(\cdot\mid y)\Vert(p_x)_x\big)
                              +q\|h\|^2/2.
   $$

   Take $h=m_y/q$ and average over $Y$ to obtain the second bound. $\blacksquare$

---

<a id="19_paths/4_linearization::lem::matrix"></a>`lem::matrix` << [def::subgaussian](#19_paths/4_linearization::def::subgaussian), [def::observation](#19_paths/4_linearization::def::observation), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (A matrix depending on an observation).**
Let $d=d(X)$ have subgaussian proxy $1/N$ with $N>0$ for a finite input $X$. Let $H=H(Y)$ be a measurable real matrix depending only on an observation $Y$, with $\|H\|\le4$. Then

$$
  \mathbb E\|Hd\|^2\le\frac{64}{N}
            \left(\mathsf I(X;Y)+\mathbb E\|H\|_2^2/32\right).
$$

**Proof.**
For a fixed matrix $A$ with $\|A\|\le4$ let $s_\nu$ be its singular values and introduce an independent standard Gaussian $Z$ in its output space. The Gaussian moment formula, [subgaussian](#19_paths/4_linearization::def::subgaussian) and orthogonal diagonalization give

$$
 \begin{aligned}
  \mathbb E_X e^{N\|Ad\|^2/64}
    &=\mathbb E_{X,Z}\exp\big(\sqrt{N/32}\langle A^*Z,d\rangle\big)\\
    &\le\mathbb E_Z e^{\|A^*Z\|^2/64}
      =\prod_\nu(1-s_\nu^2/32)^{-1/2}
      \le e^{\|A\|_2^2/32}.
 \end{aligned}
$$

Indeed each factor comes from the one-dimensional Gaussian integral, and $-\log(1-t)\le 2t$ for $0\le t\le1/2$, including $t=s_\nu^2/32$. For fixed $y$ use $A=H(y)$ and apply part 1 of [entropy](#19_paths/4_linearization::lem::entropy) to the conditional law of $X$ given $y$ relative to its marginal, with $g(x)=N\|A d(x)\|^2/64$. The preceding estimate bounds the logarithmic moment under the marginal. Integrating over $y$ gives the claim by [observation](#19_paths/4_linearization::def::observation). $\blacksquare$

---

<a id="19_paths/4_linearization::lem::direction"></a>`lem::direction` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [19_paths/2_bridge::def::heat](2_bridge.md#19_paths/2_bridge::def::heat), [19_paths/2_bridge::def::local](2_bridge.md#19_paths/2_bridge::def::local), [19_paths/3_rank::def::step](3_rank.md#19_paths/3_rank::def::step), [def::subgaussian](#19_paths/4_linearization::def::subgaussian), [def::observation](#19_paths/4_linearization::def::observation), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (One step in a random direction).**
Let $\widehat B$ be a step at $w$. Suppose $0<s\le R^{.4}$, $a\in E$ is fixed with $\|a-w\|\le 100R^{.001}s$, and $A$ is a deterministic linear map of norm at most $R^{.001}$. Let $d$ be a centered finitely supported random vector in $E$ with $\|d\|\le100$ and subgaussian proxy $R^{45}/J$. Put $d'=Ad$. Then

$$
 \|\widehat B(a+s d')-\widehat B(a)-sD\widehat B(w)d'\|_{L^2}
                                                  \le s R^{-200},
$$

where the $L^2$ norm is the square root of the expectation of the squared Euclidean norm.

**Proof.**

1. **Reduction to the derivative of the Gaussian average.**
   Fix $0\le u\le1$ and put $x=a+us d'$. Every such point satisfies $\|x-w\|\le 200R^{.001}s<R$. For the local map $B$ the inverse difference formula of [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus) gives

   $$
    \begin{aligned}
    (DB(x)-DB(w))d'
       &=(1+\epsilon)\epsilon(T_x+\epsilon I)^{-1}(T_x-T_w)b,\\
    b&=(T_w+\epsilon I)^{-1}d'.
    \end{aligned}
   $$

   The outer matrix $(1+\epsilon)\epsilon(T_x+\epsilon I)^{-1}$ has norm at most two. The vector $b$ is a deterministic linear image of $d$ by a matrix of norm at most $\epsilon^{-1}R^{.001}$. By [subgaussian](#19_paths/4_linearization::def::subgaussian) and [local](2_bridge.md#19_paths/2_bridge::def::local) its proxy can be taken as

   $$
       N^{-1}=R^{46}/J
       \qquad\text{since}\qquad
       R^{45+.002}\epsilon^{-2}\le R^{45+.002+.02}\le R^{46}.
   $$

2. **Observation of the inverse point.**
   Let the finite input be $d$ itself. Conditionally on $d$ draw $n_s=\lceil R^{500}\rceil$ independent vectors $Y_l$ of law $\mathcal N(y(x),tI)$, and let $Y$ denote their tuple. Use as reference the product Gaussian with the same covariances and mean $y(a)$ in each coordinate. For two Gaussian laws of covariance $tI$ with means $v_1,v_2$, the log density ratio at a sample $y$ is $(\|y-v_2\|^2-\|y-v_1\|^2)/(2t)$. Its expectation under the first law is $\|v_1-v_2\|^2/(2t)$.

   The logarithms add for products. Thus part 2 of [entropy](#19_paths/4_linearization::lem::entropy) gives

   $$
    \begin{aligned}
      \mathsf I(d;Y)
          &\le\frac{n_s}{2t}\mathbb E\|y(x)-y(a)\|^2\\
          &\le\frac{2n_s}{t\epsilon^2}s^2\mathbb E\|d'\|^2\\
          &\ll J R^{500+.8+.002+.02-2300}\le JR^{-1790}.
    \end{aligned}
   $$

   Here we used the bound on $Dy$ from [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus) and $t^{-1}\le2JR^{-2300}$ from [local](2_bridge.md#19_paths/2_bridge::def::local).

3. **Second moment of an empirical derivative.**
   With $V_0$ the unsmoothed map of [heat](2_bridge.md#19_paths/2_bridge::def::heat) for this local map, put

   $$
           H(Y)=\frac1{n_s}\sum_{l=1}^{n_s} DV_0(Y_l)-T_w .
   $$

   Set the derivative equal to zero on its exceptional null set, which is harmless under every conditional Gaussian by [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus). The matrix $H$ depends only on $Y$ and $\|H\|\le2c\le4$. Moreover,

   $$
      \mathbb E(H\mid d)=T_x-T_w,\qquad
      \mathbb E\big(\|DV_0(Y_l)\|_2^2\mid d\big)
          \le c\operatorname{tr}T_x
   $$

   by the expectation formula for $DG_t$ in [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus) and $0\preceq DV_0\preceq cI$. Conditional independence makes the centered cross terms in the squared Hilbert–Schmidt norm vanish. The result is

   $$
    \begin{aligned}
      \mathbb E\|H\|_2^2
        &\le\mathbb E\|T_x-T_w\|_2^2+\frac{c}{n_s}\mathbb E\operatorname{tr}T_x\\
        &\le\frac{4c^2}{\epsilon^2t}\mathbb E\|x-w\|^2+\frac{cJR^{.03}}{n_s}\\
        &\ll J\left(R^{.02-2300+.8+.002}+R^{.03-500}\right)\ll JR^{-499}.
    \end{aligned}
   $$

   The second line uses both the derivative continuity and inverse bounds of [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus). The trace term uses [nearby](2_bridge.md#19_paths/2_bridge::lem::nearby) at the varying point $x$, which lies within $R^4$ of $w$.

4. **Returning to the actual derivative.**
   Apply [matrix](#19_paths/4_linearization::lem::matrix) to $b=b(d)$ and the observation $Y$. Since $b$ is fixed when conditioning on $d$, Jensen's inequality gives

   $$
    \begin{aligned}
      \mathbb E\|(T_x-T_w)b\|^2
        &\le\mathbb E\|H b\|^2\\
        &\le\frac{64}{N}\left(\mathsf I(d;Y)+\mathbb E\|H\|_2^2/32\right)
        \ll R^{-453}.
    \end{aligned}
   $$

   Thus $\|(DB(x)-DB(w))d'\|_{L^2}\ll R^{-453/2}$ by step 1. Use [step](3_rank.md#19_paths/3_rank::def::step) with the identity label at both $x$ and $w$ to replace these derivatives by $D\widehat B$. The additional $L^2$ error is at most $200R^{.001}e^{-JR/100}$. All estimates are uniform in $u$. The segment of inputs lies in the smooth neighborhood of the actual map. Hence

   $$
     \widehat B(a+s d')-\widehat B(a)-sD\widehat B(w)d'
        =s\int_0^1\big(D\widehat B(a+us d')-D\widehat B(w)\big)d'\,du.
   $$

   The $L^2$ triangle inequality for the integral gives the claimed bound for large $R$. $\blacksquare$

---

<a id="19_paths/4_linearization::prop::linearization"></a>`prop::linearization` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/3_rank::def::path](3_rank.md#19_paths/3_rank::def::path), [def::subgaussian](#19_paths/4_linearization::def::subgaussian)

**Proposition (Deterministic and random perturbations).**
Take any consecutive interval of a path<sup>[path](3_rank.md#19_paths/3_rank::def::path)</sup>, with initial center $w=u_l$, map $F=F_{l,n}$, and $C=DF(w)$. In particular for segment $b$ these are $w_{b-1},F_b,C_b$. Let $0<s\le R^{.4}$.

1. For $\|h\|\le100s$,

   $$
      \|F(w+h)-F(w)-Ch\|\ll s^2 R^{-1148}\sqrt J .
   $$

2. Suppose $a$ is deterministic with $\|a-w\|\le100s$. Let $d$ be centered and finitely supported with $\|d\|\le100$ and subgaussian proxy $R^{45}/J$. Then

   $$
          \|F(a+s d)-F(a)-sCd\|_{L^2}\le s R^{-95}.
   $$

   In particular the bound applies with proxy $R^5/f$.

**Proof.**

1. **Ordinary Taylor bound.**
   The segment from $w$ to $w+h$ lies in the smooth ball of [intervals](3_rank.md#19_paths/3_rank::lem::intervals) as $100s<R^4$. The error equals

   $$
         \int_0^1(1-u)D^2 F(w+uh)[h,h]\,du .
   $$

   The Hilbert–Schmidt bound of [intervals](3_rank.md#19_paths/3_rank::lem::intervals) with one argument fixed dominates the operator norm in the other, giving at most $\|h\|^2 R^{-1148}\sqrt J/2$.

2. **Propagation of random errors.**
   Use the deterministic iterates $a_k=F_{l,k}(a)$ and random vectors $d_k=DF_{l,k}(w)d$ for $l\le k\le n$. At step $k>l$, [intervals](3_rank.md#19_paths/3_rank::lem::intervals) gives

   $$
      \|a_{k-1}-u_{k-1}\|\le100R^{.001}s,\qquad
      \|DF_{l,k-1}(w)\|\le R^{.001}.
   $$

   By the chain rule $d_k=D\widehat B_k(u_{k-1})d_{k-1}$. Put $q_k=a_k+s d_k$. Apply [direction](#19_paths/4_linearization::lem::direction) with $A=DF_{l,k-1}(w)$ to obtain

   $$
        \|\widehat B_k(q_{k-1})-q_k\|_{L^2}\le s R^{-200}.
   $$

   For each $k$ the suffix $F_{k,n}$ is globally $R^{.001}$-Lipschitz by [intervals](3_rank.md#19_paths/3_rank::lem::intervals). The telescoping identity

   $$
       F(a+sd)-F(a)-sCd
          =\sum_{k=l+1}^n
              \left(F_{k,n}(\widehat B_k(q_{k-1}))-F_{k,n}(q_k)\right)
   $$

   bounds the $L^2$ norm by $R^{.02+.001}s R^{-200}\le sR^{-95}$ since there are at most $R^{.02}$ steps. This includes the empty interval. The smaller proxy $R^5/f$ suffices by $J\le .001 f$ from [increment](1_increments.md#19_paths/1_increments::as::increment). Every one-step error was estimated after integrating the derivative difference with a factor $s$, so the argument is uniform down to arbitrarily small positive $s$. $\blacksquare$
