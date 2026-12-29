---
namespace: 19_paths/3_rank
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../10_scales/1_parameters.md
  - 1_increments.md
  - 2_bridge.md
---

# Equivariant paths and projections of small rank

At each eligible center<sup>[comparison](1_increments.md#19_paths/1_increments::def::comparison)</sup> we combine the rotations of a local map<sup>[local](2_bridge.md#19_paths/2_bridge::def::local)</sup> and extend the result equivariantly. We choose a projection for each segment using its actual derivative. We estimate singular values by comparison with a product of positive semidefinite factors evaluated at the same centers. Write $[A,B]_{\rm add}=AB-BA$ for the additive commutator of two operators.

---

<a id="19_paths/3_rank::def::step"></a>`def::step` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [19_paths/2_bridge::def::local](2_bridge.md#19_paths/2_bridge::def::local), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (One equivariant step).**
A step at an eligible $w$ consists of an admissible choice and local map $B$ from [local](2_bridge.md#19_paths/2_bridge::def::local) and a map $\widehat B:E\to\operatorname{conv}\{U_g w:g\in Q\}$ with the following properties.

1. It is equivariant under $Q$ and globally Lipschitz with constant at most $1+\epsilon\xi+R^{-.9}$.
2. It is smooth where $\min_{g\in Q}\|x-U_g w\|<R^{1152}$. Whenever $\|x-U_gw\|<R^{1152}$, it satisfies

   $$
    \begin{aligned}
     \|\widehat B(x)-B_g(x)\|+
         \|D\widehat B(x)-DB_g(x)\|_2 &\le e^{-JR/100},\\
     \sup_{\|a\|\le1}\|D^2\widehat B(x)[a,\cdot]\|_2
                                      &\le R^{-1149}\sqrt J .
    \end{aligned}
   $$

The second Hilbert–Schmidt norm is that of the linear map in the remaining argument once the first vector is fixed.

---

<a id="19_paths/3_rank::lem::extension"></a>`lem::extension` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [19_paths/2_bridge::def::local](2_bridge.md#19_paths/2_bridge::def::local), [def::step](#19_paths/3_rank::def::step), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Existence of an equivariant step).**
At every eligible center a step exists. Every step has $\|\widehat B(w)-w\|\le R^{1152}$.

**Proof.**

1. **A smooth average on a neighborhood of the orbit.**
   Choose a local map by [selection](2_bridge.md#19_paths/2_bridge::lem::selection). Write $\widetilde w_g=U_gw$. Fix a smooth function $\psi:[0,\infty)\to[0,1]$ which is one on $[0,1/4]$ and zero on $[1,\infty)$. For instance use $\psi(t)=\vartheta(1-t)/(\vartheta(1-t)+\vartheta(t-1/4))$ with $\vartheta(s)=e^{-1/s}$ for $s>0$ and zero otherwise. On the open set where the denominator $\Xi$ below is positive, put

   $$
    \chi_g(x)=\psi(\|x-\widetilde w_g\|^2/T^2),\quad
    \Xi=\sum_g\chi_g,\quad \lambda_g=\chi_g/\Xi,\quad
    B^\#(x)=\sum_g\lambda_g(x) B_g(x).
   $$

   The group permutes the weights by $\lambda_{hg}(U_hx)=\lambda_g(x)$ and $B_{hg}(U_hx)=U_h B_g(x)$, so $B^\#$ is equivariant. Its values belong to the convex hull of the orbit of $w$ because each point of $\mathcal K$ is a convex combination of translates of $w^\circ$, itself an average of translates of $w$.

   Suppose $\|x-\widetilde w_j\|\le T/3$. The labels $g\in jS_0$ all have $\chi_g=1$ since their centers are within $\rho$ of $\widetilde w_j$. Thus $\Xi\ge n_0$. Every label with $\|x-\widetilde w_g\|\le T$ satisfies $\ell_w(j^{-1}g)\le 2T$ and hence $\ell_v(j^{-1}g)\le4T$ by [increment](1_increments.md#19_paths/1_increments::as::increment). All such labels lie in $jD_+$, of size $n_0 e^J$. This bound includes all labels that can contribute a derivative of a weight.

   By the chain rule $\|D\chi_g\|\ll 1/T$ and $\|D^2\chi_g\|\ll1/T^2$, with the bilinear operator norm for scalar Hessians. Differentiating $\chi_g=\Xi\lambda_g$ and using $\sum_g\lambda_g=1$ gives

   $$
    \begin{aligned}
    \sum_g\|D\lambda_g\|
       &\le\Xi^{-1}\left(\sum_g\|D\chi_g\|+\|D\Xi\|\right)\ll e^J/T,\\
    \sum_g\|D^2\lambda_g\|
       &\le\Xi^{-1}\left(\sum_g\|D^2\chi_g\|+\|D^2\Xi\|
                         +2\|D\Xi\|\sum_g\|D\lambda_g\|\right)
         \ll e^{2J}/T^2.
    \end{aligned}
   $$

2. **Matrix estimates on the neighborhood.**
   Keep $\|x-\widetilde w_j\|\le T/3$, write $\Delta_g=B_g-B_j$, and use $u\otimes l$ for the map $b\mapsto l(b)u$ with $l$ a linear functional. Its Hilbert–Schmidt norm equals $\|u\|\|l\|$. By [rotation](2_bridge.md#19_paths/2_bridge::lem::rotation), on all relevant labels $\|\Delta_g(x)\|+\|D\Delta_g(x)\|_2\le e^{-JR/8}$. Thus

   $$
    DB^\#-DB_j=\sum_g\big(\lambda_g D\Delta_g+\Delta_g\otimes D\lambda_g\big),
    \qquad
    \|B^\#-B_j\|+\|DB^\#-DB_j\|_2\le e^{-JR/100}
   $$

   by step 1, absorbing the factor $1+O(e^J/T)$ for large $R$. For a unit vector $a$ the derivative in direction $a$ of $DB^\#$ is

   $$
     D^2B^\#[a,\cdot]
        =\sum_g\left(
          \lambda_g D^2B_g[a,\cdot]
          +(D\lambda_g\,a)D\Delta_g
          +(D\Delta_g\,a)\otimes D\lambda_g
          +\Delta_g\otimes D^2\lambda_g[a,\cdot]
         \right).
   $$

   We subtracted the terms involving $B_j,DB_j$ using $\sum_g D\lambda_g=\sum_g D^2\lambda_g=0$. By taking directional difference quotients in the Hilbert–Schmidt estimate of [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus) and rotating, we get

   $$
     \|D^2B_g[a,\cdot]\|_2\le 4c/(\epsilon^2\sqrt t)
               \ll R^{-1150+.02}\sqrt J
   $$

   by [local](2_bridge.md#19_paths/2_bridge::def::local). This controls the convex average of the first terms. The second terms use $\|D\Delta_g\|_2$, and the last two use the rank-one norm formula. Their combined cost is $O(e^{-JR/8}(e^J/T+e^{2J}/T^2))$ by step 1. This proves the second derivative bound of [step](#19_paths/3_rank::def::step) for $B^\#$ on the whole neighborhood.

3. **Lipschitz extension.**
   Restrict $B^\#$ to the closed set $\min_g\|x-\widetilde w_g\|\le R^{1152}$. For two points of this set at distance at most $T/5$, the whole segment lies within $R^{1152}+T/5\le T/3$ of a single center. The first derivative bound of step 2 and [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus) give a Lipschitz factor at most $b=1+\epsilon\xi+R^{-.9}$. At each point of the closed set, using a nearest center $\widetilde w_j$, we have

   $$
    \|B^\#(x)-x\|
      \le e^{-JR/100}+(2+\epsilon\xi)\|x-\widetilde w_j\|+\|B(w)-w\|
      \ll R^{1152}
   $$

   by [selection](2_bridge.md#19_paths/2_bridge::lem::selection). For two points at greater distance the triangle inequality gives factor $1+O(R^{1152}/T)\le b$.

   We give the extension argument for this same constant. Translate a new input to zero. Given finitely many existing input-output pairs $(x_i,y_i)$, minimize

   $$
               \max_i\big(\|y-y_i\|^2-b^2\|x_i\|^2\big)
   $$

   in $y$. The maximum is continuous and coercive for a nonempty list. At a minimizer $y$, the convex hull of the $y_i$ attaining the maximum contains $y$. Otherwise let $p$ be the nearest point in that hull. By the projection inequality of [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus), each active squared distance has derivative $2\langle y-y_i,p-y\rangle\le-2\|p-y\|^2<0$ toward $p$. For sufficiently small motion the inactive values stay strictly below the old maximum, a contradiction.

   Write $y=\sum_i\alpha_i y_i$ with convex weights supported on active indices. The minimum equals the weighted average of those active values and hence is

   $$
    \begin{aligned}
     \tfrac12\sum_{i,k}\alpha_i\alpha_k\|y_i-y_k\|^2
                   -b^2\sum_i\alpha_i\|x_i\|^2
     &\le \tfrac{b^2}2\sum_{i,k}\alpha_i\alpha_k\|x_i-x_k\|^2
                   -b^2\sum_i\alpha_i\|x_i\|^2\\
     &=-b^2\Big\|\sum_i\alpha_i x_i\Big\|^2\le0.
    \end{aligned}
   $$

   Thus the closed balls of admissible values, one per old input, have the finite intersection property. Intersecting with one such compact ball shows they have a common point. Extend one point at a time to include a countable dense set, then extend by continuity to a map $B_0$ on $E$ with Lipschitz constant at most $b$.

4. **Preserving the smooth portion.**
   Put $K_0=\operatorname{conv}\{U_gw:g\in Q\}$ and define

   $$
        \widehat B(x)=\Pi_{K_0}
          \left(\frac1{|Q|}\sum_{g\in Q}U_g^* B_0(U_g x)\right).
   $$

   The average is equivariant by reindexing, and projection commutes with $Q$ by uniqueness and invariance of $K_0$. Both operations preserve the Lipschitz upper bound by orthogonality and [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus). The closed set of step 3 is invariant. There $B_0=B^\#$, which is equivariant and already valued in $K_0$, so $\widehat B=B^\#$ on that set. In its stated open neighborhood in [step](#19_paths/3_rank::def::step), all the smoothness and derivative bounds follow. Finally [selection](2_bridge.md#19_paths/2_bridge::lem::selection) and the value estimate in [step](#19_paths/3_rank::def::step) give the motion bound for every step. $\blacksquare$

---

<a id="19_paths/3_rank::def::path"></a>`def::path` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [19_paths/2_bridge::def::local](2_bridge.md#19_paths/2_bridge::def::local), [def::step](#19_paths/3_rank::def::step), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Segments, derivatives and spectral projections).**
Start with $u_0=v$. At the beginning of step $k\ge1$, take $w=u_{k-1}$, required to be eligible, choose a step<sup>[step](#19_paths/3_rank::def::step)</sup> there and put

$$
   u_k=\widehat B_k(u_{k-1}),\qquad
   \mathcal A_k=D\widehat B_k(u_{k-1}),\qquad \mathcal A_k^0=DB^{(k)}(u_{k-1}).
$$

Here $B^{(k)}$ denotes the local map before combining rotations, and $\epsilon_k$ is its regularization parameter. A path consists of $2m$ consecutive segments of these steps. Put $k_0=0$ and end segment $b$ at the first $k_b>k_{b-1}$ for which

$$
                   \sum_{k=k_{b-1}+1}^{k_b}\epsilon_k\ge\log R .
$$

All choices of maps, base points and segment boundaries remain fixed when evaluating compositions at other inputs. For $0\le l\le n\le k_{2m}$ write

$$
   F_{l,n}=\widehat B_n\circ\cdots\circ \widehat B_{l+1},\qquad
   F_b=F_{k_{b-1},k_b},\qquad w_b=u_{k_b},\qquad w_0=v .
$$

An empty composition or product is the identity. The first step acts first, so in an operator product its factor is rightmost. In particular $w_b=F_b(w_{b-1})$. Each step is smooth in a neighborhood of its actual input. By continuity and the chain rule,

$$
 C_b=DF_b(w_{b-1})=\mathcal A_{k_b}\cdots \mathcal A_{k_{b-1}+1},\qquad
 C_b^0=\mathcal A_{k_b}^0\cdots \mathcal A_{k_{b-1}+1}^0 .
$$

The comparison product $C_b^0$ uses the very same points $u_{k-1}$.

For each $b$, choose $\theta_b\in[R^{-350},2R^{-350}]$ minimizing the number of eigenvalues of $C_b C_b^*$ within distance $R^{-870}$ of $\theta_b$, with multiplicity. The count takes finitely many integer values. Let $\Pi_b$ project orthogonally onto the sum of the eigenspaces of $C_b C_b^*$ with eigenvalues greater than $\theta_b$. Include these choices in the path data.

---

<a id="19_paths/3_rank::lem::intervals"></a>`lem::intervals` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/1_increments::def::comparison](1_increments.md#19_paths/1_increments::def::comparison), [19_paths/2_bridge::def::local](2_bridge.md#19_paths/2_bridge::def::local), [def::step](#19_paths/3_rank::def::step), [def::path](#19_paths/3_rank::def::path), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Motion and derivatives on every interval).**
Paths exist. For every path,

$$
        k_{2m}\le R^{.02},\qquad
        \sum_{k=1}^{k_{2m}}\|u_k-u_{k-1}\|\le R^{1153}.
$$

On every interval of steps $l+1,\ldots,n$, the product of the Lipschitz bounds $1+\epsilon_k\xi+R^{-.9}$ is at most $R^{.001}$. In particular, $F_{l,n}$ is equivariant and globally $R^{.001}$-Lipschitz, and $\ell_{u_n}(g)\le R^{.001}\ell_{u_l}(g)$ for all $g\in Q$. The comparison factors $\mathcal A_k^0$ satisfy the same product bound in operator norm.

Every $F_{l,n}$ is smooth on an open neighborhood of the closed ball $\|x-u_l\|\le R^4$. On that ball,

$$
 \|DF_{l,n}(x)\|\le R^{.001},\qquad
 \sup_{\|a\|\le1}\|D^2F_{l,n}(x)[a,\cdot]\|_2\le R^{-1148}\sqrt J .
$$

**Proof.**

1. **Prefixes of the construction.**
   For any prefix already constructed, a completed segment has sum of $\epsilon_k$ between $\log R$ and $\log R+1$ by the first crossing rule in [path](#19_paths/3_rank::def::path). An unfinished segment has sum less than $\log R$. Each $\epsilon_k\ge R^{-.01}$ by [local](2_bridge.md#19_paths/2_bridge::def::local), so the total number of steps so far is at most

   $$
                  2m(R^{.01}\log R+1)\le R^{.02}.
   $$

   Every factor in the Lipschitz upper bound is at least one. Thus on every subinterval of this prefix the product is bounded by

   $$
    \exp\big(2m\xi(\log R+1)+R^{.02-.9}\big)\le R^{.001}
   $$

   since $m\xi=10^{-5}$. This also bounds products of comparison factors by [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus). Equivariance of every step gives $U_g u_n=F_{l,n}(U_g u_l)$, proving the displacement estimate. Each step moves its actual input by at most $R^{1152}$ by [extension](#19_paths/3_rank::lem::extension), giving total motion at most $R^{1152.02}\le T$.

   The initial center $v$ is eligible. The prefix estimates give $\|u_n-v\|\le T$ and, for $h\in S_0$,

   $$
                 \ell_{u_n}(h)\le R^{.001}\ell_v(h)
                              \le R^{1134.001}\le\rho .
   $$

   Thus the next center satisfies [comparison](1_increments.md#19_paths/1_increments::def::comparison), and [extension](#19_paths/3_rank::lem::extension) supplies another step whenever needed. Each segment must end by the lower bound on $\epsilon_k$. This proves existence up to all $2m$ segments and the uniform estimates.

2. **The smooth domain.**
   If $\|x-u_l\|<2R^4$, set $x_j=F_{l,j}(x)$ for $l\le j\le n$. Each $x_j$ is within $2R^{4.001}<R^{1152}$ of $u_j$. Hence every derivative used in the chain rule is on the smooth part of [step](#19_paths/3_rank::def::step). The first derivative bound follows from the Lipschitz bound.

   For a fixed unit vector $a$, the second derivative in the remaining variable is the sum over $l<k\le n$ of the operators

   $$
    DF_{k,n}(x_k)\,
     D^2\widehat B_k(x_{k-1})
       [DF_{l,k-1}(x)a,\cdot]\, DF_{l,k-1}(x).
   $$

   Indeed the product rule differentiates one factor at a time, and the derivative of its input in direction $a$ is $DF_{l,k-1}(x)a$. Each summand has Hilbert–Schmidt norm at most $R^{.003}R^{-1149}\sqrt J$ by [step](#19_paths/3_rank::def::step) and the first derivative bound on the two prefixes and the suffix. With at most $R^{.02}$ terms this gives the assertion, also valid for the empty sum. $\blacksquare$

---

<a id="19_paths/3_rank::lem::singular"></a>`lem::singular` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [19_paths/2_bridge::def::local](2_bridge.md#19_paths/2_bridge::def::local), [def::step](#19_paths/3_rank::def::step), [def::path](#19_paths/3_rank::def::path), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Rank estimate by exterior powers).**
For each segment of any path,

$$
   \|C_b-C_b^0\|_2\le e^{-JR/200},\qquad
   \|C_b^0\|_1\le JR^{.03},
$$

where $\|\cdot\|_1$ is the trace norm<sup>[information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)</sup>. The number of singular values of $C_b$ at least $R^{-200}$ is $O(J/\log R)$.

**Proof.**
Write $l=k_{b-1}$, $n=k_b$. Replace the factors of the product one by one in the order of the steps to get

$$
 C_b-C_b^0
   =\sum_{k=l+1}^{n}
      \mathcal A_n\cdots\mathcal A_{k+1}
      (\mathcal A_k-\mathcal A_k^0)
      \mathcal A_{k-1}^0\cdots\mathcal A_{l+1}^0 .
$$

Each difference in parentheses has Hilbert–Schmidt norm at most $e^{-JR/100}$ by [step](#19_paths/3_rank::def::step) at the actual input, using the identity label. The prefix and suffix products each have operator norm at most $R^{.001}$ by [intervals](#19_paths/3_rank::lem::intervals). Thus the error is at most $R^{.022}e^{-JR/100}\le e^{-JR/200}$.

For step $k$, let $T^{(k)}$ denote the positive semidefinite $T_{u_{k-1}}$ from its local map. By [calculus](2_bridge.md#19_paths/2_bridge::lem::calculus) and [local](2_bridge.md#19_paths/2_bridge::def::local),

$$
  \mathcal A_k^0=a_{\epsilon_k}(T^{(k)}),\qquad
  a_\epsilon(\lambda)=\frac{(1+\epsilon)\lambda}{\lambda+\epsilon},
  \qquad \operatorname{tr} T^{(k)}\le 50000J/\log R .
$$

At the first index $k=k_{b-1}+1$, $\|\mathcal A_k^0\|_1=\operatorname{tr} \mathcal A_k^0\le 2R^{.01}\operatorname{tr} T^{(k)}$. Multiplying by the remaining product of norm at most $R^{.001}$ gives $\|C_b^0\|_1\le JR^{.03}$. Here $\|AB\|_1\le\|A\|\|B\|_1$ follows by writing $B$ as a sum of rank-one terms in a singular value decomposition.

Let $p$ be the number of singular values of $C_b^0$ at least $R^{-201}$. Suppose $p>0$. For any operator, the norm of its $p$th exterior power is the product of its $p$ largest singular values. Indeed, in the orthonormal exterior bases from a singular value decomposition, its matrix is diagonal with products indexed by $p$-element subsets. The function $a_\epsilon$ is increasing and concave on $[0,\infty)$, since its derivative is $(1+\epsilon)\epsilon/(\lambda+\epsilon)^2$. With $\lambda_1\ge\cdots\ge\lambda_p$ the largest eigenvalues of $T^{(k)}$, the arithmetic-geometric mean inequality and Jensen give

$$
 \begin{aligned}
  \|\textstyle\bigwedge^p \mathcal A_k^0\|^{1/p}
    &=\left(\prod_{i=1}^p a_{\epsilon_k}(\lambda_i)\right)^{1/p}\\
    &\le a_{\epsilon_k}\left(\frac1p\sum_{i=1}^p\lambda_i\right)
       \le a_{\epsilon_k}\left(\frac{50000J}{p\log R}\right).
 \end{aligned}
$$

If $50000J/(p\log R)\le e^{-500}$, the last bound is at most $\exp(-499\epsilon_k)$, since

$$
 \log a_\epsilon(e^{-500})=\log(1+\epsilon)-\log(1+e^{500}\epsilon)
                          \le\epsilon-500\epsilon .
$$

Indeed $\log(1+\epsilon)\le\epsilon$, and the second logarithm is concave on $[0,1]$ with endpoint values $0$ and $\log(1+e^{500})>500$, so it is at least $500\epsilon$. Exterior powers preserve products, so multiplying through the segment gives

$$
   R^{-201}\le\|\textstyle\bigwedge^p C_b^0\|^{1/p}
       \le\exp\left(-499\sum_{k=k_{b-1}+1}^{k_b}\epsilon_k\right)
       \le R^{-499},
$$

a contradiction. Thus $p\ll J/\log R$, including $p=0$.

On the orthogonal complement of the leading $p$ right singular vectors of $C_b^0$, the norm of $C_b$ is at most $R^{-201}+e^{-JR/200}<R^{-200}$. If the right singular vectors of $C_b$ with singular values at least $R^{-200}$ spanned a space of dimension greater than $p$, that space would intersect this complement nontrivially. This proves the count for the actual derivative. $\blacksquare$

---

<a id="19_paths/3_rank::prop::paths"></a>`prop::paths` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [def::path](#19_paths/3_rank::def::path), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Proposition (Equivariant paths and one projection per segment).**
Under [increment](1_increments.md#19_paths/1_increments::as::increment) the following hold.

1. There is a path with $2m$ segments. Every path has $w_0=v$, total motion at most $R^{1153}$ and exactly equivariant compositions with Lipschitz constant at most $R^{.001}$ on all consecutive intervals.
2. For every path, its segment projections satisfy

   $$
      \operatorname{rank}\Pi_b\ll J/\log R,\qquad
      \|(I-\Pi_b)C_b\|_2\le R^{-87}\sqrt J .
   $$

   For $R,m$ chosen as in [scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), the numerical condition $1\le m\le R^{.001}$ holds eventually and the rank bound is $O(f/(j\ell))$.
3. Suppose $g\in Q$ has displacement at most $R$ at the start of segment $b$ or at any earlier step center, including $v$. Then

   $$
     \|[C_b,U_g]_{\rm add}\|_2\le R^{-1140}\sqrt J,\qquad
     \|[\Pi_b,U_g]_{\rm add}\|_2\le R^{-250}\sqrt J .
   $$

   For every such $g$,

   $$
    \|L_g\Pi_b\|_2\le R^{-85}\sqrt f
       \quad\Longrightarrow\quad
    \|L_g C_b\|_2+\|C_b L_g\|_2\le R^{-80}\sqrt f .
   $$

**Proof.**

1. **Path bounds.**
   These follow from [intervals](#19_paths/3_rank::lem::intervals), with $w_0=v$ by [path](#19_paths/3_rank::def::path). The total movement of the segment endpoints is bounded by the sum of the individual step lengths.

2. **Selecting the spectral threshold.**
   Write $C=C_b$, $C^0=C_b^0$, $D=CC^*$, and let $p$ count the singular values of $C$ at least $R^{-200}$. By [singular](#19_paths/3_rank::lem::singular), $p\ll J/\log R$. An eigenvalue of $D$ within $R^{-870}$ of any candidate threshold of [path](#19_paths/3_rank::def::path) is at least $R^{-350}-R^{-870}>R^{-400}$. Hence at most $p$ eigenvalues can occur. Each contributes to the count for a set of thresholds of length at most $2R^{-870}$. Averaging over length $R^{-350}$ shows that the minimizing threshold has at most $2pR^{-520}$ eigenvalues in its closed strip.

   For $\Pi=\Pi_b$ this gives $\operatorname{rank}\Pi\le p$ by the location of the threshold. Also $\|(I-\Pi)C\|\le\sqrt2 R^{-175}$ by the spectrum of $(I-\Pi)D(I-\Pi)$. Write $\beta=e^{-JR/200}$, so $\|C-C^0\|_2\le\beta$ by [singular](#19_paths/3_rank::lem::singular). Since $\|H\|_2^2\le\|H\|\|H\|_1$ by the singular values, we obtain

   $$
     \begin{aligned}
      \|(I-\Pi)C\|_2^2
       &\le 2\beta^2+2\|(I-\Pi)C^0\|_2^2\\
       &\le 2\beta^2+2(\sqrt2 R^{-175}+\beta)\|C^0\|_1\\
       &\le 2\beta^2+2(\sqrt2 R^{-175}+\beta)JR^{.03}\le JR^{-174}.
     \end{aligned}
   $$

   This uses the trace norm only for the comparison product. For the specified global scales, [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) gives $\log R\sim j\ell$ and $m=o(\log R)$, so $m\le R^{.001}$ eventually. Now $J\le .001 f$ gives the asserted rank estimate in those parameters.

3. **Commutators and the derivative bound.**
   By [intervals](#19_paths/3_rank::lem::intervals), $\ell_{w_{b-1}}(g)\le R^{1.001}$, so the whole segment of the line from $w_{b-1}$ to $U_g w_{b-1}$ lies in the smooth ball there. Differentiate the exact equivariance identity for $F_b$ at $w_{b-1}$. With $C,\Pi,D$ as in step 2, integrate the second derivative bound from [intervals](#19_paths/3_rank::lem::intervals) along that line to obtain

   $$
     \begin{aligned}
      \|[C,U_g]_{\rm add}\|_2
       &=\|DF_b(U_g w_{b-1})-DF_b(w_{b-1})\|_2\\
       &\le R^{1.001} R^{-1148}\sqrt J\le R^{-1140}\sqrt J .
     \end{aligned}
   $$

   The commutator of $C^*$ has the same norm because the difference $C^*-U_g C^* U_g^*$ is the adjoint of $C-U_g C U_g^*$. Thus

   $$
    \|[D,U_g]_{\rm add}\|_2
        \le 2\|C\|\|[C,U_g]_{\rm add}\|_2
        \le 2R^{.001-1140}\sqrt J .
   $$

   In an orthonormal eigenbasis of $D$, write $\lambda_i$ for the eigenvalues and $q_i=\mathbf1_{\{\lambda_i>\theta_b\}}$ for the diagonal entries of $\Pi$. The squared commutator norm for $\Pi$ sums $|q_i-q_j|^2|(U_g)_{ij}|^2$ over all $i,j$. Rows or columns indexed in the strip cost at most $4pR^{-520}$ in total by unitarity and step 2. Outside them, a nonzero summand requires $|\lambda_i-\lambda_j|\ge R^{-870}$. Consequently

   $$
      \|[\Pi,U_g]_{\rm add}\|_2^2
       \le 4pR^{-520}+R^{1740}\|[D,U_g]_{\rm add}\|_2^2
       \le 4pR^{-520}+4R^{1740+.002-2280}J
       \le JR^{-500}.
   $$

   The same threshold works for all the indicated labels because we chose it using only the spectrum of $C_b C_b^*$. They include the case $p=0$.

   If $\|L_g\Pi\|_2\le R^{-85}\sqrt f$, split the output of $C$ using $\Pi$ and $I-\Pi$. Since $\|L_g\|\le2$, we get

   $$
    \begin{aligned}
     \|L_g C\|_2
      &\le\|L_g\Pi\|_2\|C\|+2\|(I-\Pi)C\|_2
          \le R^{.001-85}\sqrt f+2R^{-87}\sqrt J,\\
     \|C L_g\|_2
      &\le\|L_g C\|_2+\|[C,U_g]_{\rm add}\|_2
          \le\|L_g C\|_2+R^{-1140}\sqrt J .
    \end{aligned}
   $$

   Their sum is at most $R^{-80}\sqrt f$ by $J\le .001 f$. $\blacksquare$

---

<a id="19_paths/3_rank::def::separation"></a>`def::separation` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [def::path](#19_paths/3_rank::def::path), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Separation up to phase).**
A segment $b$ separates if, on the complexification, for every $1\ne g\in D_{R^{1/8}}$ and every $\zeta\in\mathbb C$ with $|\zeta|=1$,

$$
                 \|(U_g-\zeta I)\Pi_b\|_2>R^{-90}\sqrt f .
$$

A path separates if it has a separating segment. Thus failure of separation gives, for each segment separately, a nonidentity label and a unit phase for which the norm is at most $R^{-90}\sqrt f$.

---

<a id="19_paths/3_rank::def::pair"></a>`def::pair` << [19_paths/1_increments::as::increment](1_increments.md#19_paths/1_increments::as::increment), [def::path](#19_paths/3_rank::def::path), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Inputs to two consecutive segments).**
For $0\le i<m$ write the three consecutive centers of the pair of segments $2i+1,2i+2$ as

$$
                z_i=w_{2i},\qquad z'_i=w_{2i+1},\qquad z_{i+1}=w_{2i+2}.
$$

For $0<s\le R^{.335}$ a label $g$ is admissible for this pair at scale $s$ if

$$
             \ell_{z_i}(g)\le s,\qquad
             \max_{b\in\{2i+1,2i+2\}}\|L_g\Pi_b\|_2\le R^{-85}\sqrt f.
$$

Then part 3 of [paths](#19_paths/3_rank::prop::paths) applies to $g$ in both segments, since $z_i$ is at or before each start.
