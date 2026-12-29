---
namespace: 20_conjugates/2_pairs
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../19_paths/1_increments.md
  - ../19_paths/3_rank.md
  - ../19_paths/4_linearization.md
  - 1_tilt.md
---

# Conjugates after two successive segments

Assume the displacement increment bounds<sup>[increment](../19_paths/1_increments.md#19_paths/1_increments::as::increment)</sup> and fix a path<sup>[path](../19_paths/3_rank.md#19_paths/3_rank::def::path)</sup>. We use $g^u=ugu^{-1}$ and $L_g=U_g-I$. Given $x$ and a set of labels $y$, we seek a large subset on which the conjugates $y^{-1}xy$ have nearly the same effect at the end of a pair of segments. The required precision is relative to the initial displacement scale, which can be arbitrarily small.

---

<a id="20_conjugates/2_pairs::lem::expansion"></a>`lem::expansion` << [19_paths/1_increments::as::increment](../19_paths/1_increments.md#19_paths/1_increments::as::increment), [19_paths/3_rank::def::path](../19_paths/3_rank.md#19_paths/3_rank::def::path), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (A common law for one segment).**
For a segment $b$ let $w=w_{b-1}$, $w'=w_b$ and $C=C_b$. Let $\Omega$ and $\mathcal F$ be finite nonempty sets, $k=|\mathcal F|$, and $g_u:\Omega\to Q$ functions with

$$
     \ell_w(g_u(y))\le s\quad(u\in\mathcal F,\ y\in\Omega),
     \qquad 0<s\le R^{.4}.
$$

Put $\tau=R^4/f$. There is a probability law $\mu$ on $\Omega$ such that every $S\subseteq\Omega$ of $\mu$-mass at least $1/2$ satisfies $h(S)\ge h(\Omega)-k/\tau-\log2$. Under this law put

$$
         v_u(y)=s^{-1}L_{g_u(y)}w,\qquad d_u=v_u-\mathbb E_\mu v_u .
$$

For each $u$ there is a fixed vector $A_u$ and an error $e_u(y)$ such that

$$
     \begin{aligned}
        L_{g_u(y)}w'&=A_u+sCd_u(y)+e_u(y),\\
        \|A_u\|&\le R^{.001}s,\qquad
        \|e_u\|_{L^2(\mu)}\le sR^{-95},\\
        \mathbb E_\mu\|T d_u\|^2&\le(\tau/2)\|T\|_2^2
                        \qquad\text{for every fixed linear map }T:E\to E .
     \end{aligned}
$$

**Proof.**
The vectors $v_u$ have norms at most one. Apply [tilt](1_tilt.md#20_conjugates/1_tilt::lem::tilt) to them together with $K=k$. This supplies the asserted mass and second moment bounds. Write $\bar v_u=\mathbb E_\mu v_u$. We have $\|\bar v_u\|\le1$, $\|d_u\|\le2$, and $d_u$ is centered with subgaussian proxy $\tau/2\le R^5/f$.

By part 1 of [paths](../19_paths/3_rank.md#19_paths/3_rank::prop::paths), $F_b$ is equivariant and $R^{.001}$-Lipschitz. Thus

$$
    L_{g_u(y)}w'=F_b(w+s\bar v_u+s d_u(y))-F_b(w),\qquad
    \|F_b(w+s\bar v_u)-F_b(w)\|\le R^{.001}s .
$$

Set $A_u=F_b(w+s\bar v_u)-F_b(w)$. Apply part 2 of [linearization](../19_paths/4_linearization.md#19_paths/4_linearization::prop::linearization) at the deterministic input $w+s\bar v_u$ with direction $d_u$ and scale $s$. The linear term uses the derivative $C$ at $w$. The resulting error has the stated root mean square bound. $\blacksquare$

---

<a id="20_conjugates/2_pairs::prop::contract"></a>`prop::contract` << [19_paths/1_increments::as::increment](../19_paths/1_increments.md#19_paths/1_increments::as::increment), [19_paths/3_rank::def::path](../19_paths/3_rank.md#19_paths/3_rank::def::path), [19_paths/3_rank::def::pair](../19_paths/3_rank.md#19_paths/3_rank::def::pair), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Proposition (Simultaneous contraction of left differences).**
Fix an integer $0\le i<m$, a scale $0<s\le R^{.335}$ and a set $\mathcal F\subseteq Q$ with $1\le|\mathcal F|\le R^{.002}$. Let $x\in Q$ and $\varnothing\ne Y_0\subseteq Q$. Assume that for every $u\in\mathcal F$ and $y\in Y_0$ both $x^u$ and $y^u$ are admissible at scale $s$ for the pair<sup>[pair](../19_paths/3_rank.md#19_paths/3_rank::def::pair)</sup> of segments $2i+1,2i+2$. Write

$$
              q_y=y^{-1}xy,\qquad N=\lceil R^{30}\rceil .
$$

When $f>R^4$, assume also $h(Y_0^N)\le1.001 f$, with $Y_0^N$ the set of products of exactly $N$ elements of $Y_0$. Then for sufficiently large $R$ there is a nonempty $Y_1\subseteq Y_0$ with

$$
    h(Y_1)\ge h(Y_0)-f/R^2,\qquad
    \ell_{z_{i+1}}\big((q_{y'}^{-1}q_y)^u\big)\le sR^{-3}
         \quad(u\in\mathcal F,\ y,y'\in Y_1).
$$

If $f\le R^4$ one can take $Y_1=Y_0$. The subset may depend on the entire given $\mathcal F$.

**Proof.**

1. **The two derivatives.**
   Write $z=z_i$, $z'=z'_i$, $z''=z_{i+1}$ and use

   $$
     F_-=F_{2i+1},\qquad F_+=F_{2i+2},\qquad
     C_-=DF_-(z),\qquad C_+=DF_+(z'),\qquad \alpha=R^{.001}.
   $$

   By part 1 of [paths](../19_paths/3_rank.md#19_paths/3_rank::prop::paths), the two maps are equivariant and $\alpha$-Lipschitz. Thus $\|C_\pm\|\le\alpha$, and

   $$
        \ell_{z'}(g)\le\alpha\ell_z(g),\qquad
        \ell_{z''}(g)\le\alpha\ell_{z'}(g)\qquad(g\in Q)
   $$

   by comparing each input to its translate. Since $z$ is at or before both segment starts, admissibility<sup>[pair](../19_paths/3_rank.md#19_paths/3_rank::def::pair)</sup> and part 3 of [paths](../19_paths/3_rank.md#19_paths/3_rank::prop::paths) give, for $g=x^u$ or $g=y^u$,

   $$
                \|L_g C_\pm\|_2+\|C_\pm L_g\|_2\le R^{-80}\sqrt f .
   $$

2. **Direct comparison when $f\le R^4$.**
   Fix $u,y$ and set $a=x^u$ and $c=y^u$, so $q_y^u=c^{-1}ac$. Since $(ca)^{-1}ac=a^{-1}q_y^u$, orthogonality and equivariance give

   $$
      \ell_{z'}(a^{-1}q_y^u)
       =\|U_{ac}z'-U_{ca}z'\|
       =\|F_-(U_{ac}z)-F_-(U_{ca}z)\|.
   $$

   Both inputs are within $2s$ of $z$ by subadditivity<sup>[displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)</sup>. In their Taylor expansions at $z$, the difference of the linear terms satisfies

   $$
      \begin{aligned}
        \|C_-(U_{ac}-U_{ca})z\|
          &=\|C_-(L_aL_c-L_cL_a)z\|\\
          &\le \|C_-L_a\|_2\|L_cz\|+\|C_-L_c\|_2\|L_az\|\\
          &\le 2sR^{-80}\sqrt f .
      \end{aligned}
   $$

   By part 1 of [linearization](../19_paths/4_linearization.md#19_paths/4_linearization::prop::linearization), the two remainders together cost $O(s^2R^{-1148}\sqrt J)$. Here $J\le .001f$ by [increment](../19_paths/1_increments.md#19_paths/1_increments::as::increment). Since $\sqrt f\le R^2$ and $s\le R^{.335}$,

   $$
       \ell_{z'}(a^{-1}q_y^u)\le 3sR^{-78},\qquad
       \ell_{z''}(a^{-1}q_y^u)\le 3\alpha sR^{-78}.
   $$

   For $y,y'\in Y_0$ the element $(a^{-1}q_{y'}^u)^{-1}(a^{-1}q_y^u)$ is $(q_{y'}^{-1}q_y)^u$. Its displacement at $z''$ is at most $6\alpha sR^{-78}\le sR^{-3}$ by inversion invariance and subadditivity. This proves the assertion with all of $Y_0$ in this range.

3. **The first segment when $f>R^4$.**
   Henceforth let $f>R^4$, $\tau=R^4/f$ and $k=|\mathcal F|$. Apply [expansion](#20_conjugates/2_pairs::lem::expansion) to $F_-$ with $\Omega=Y_0$ and $g_u(y)=y^u$, using admissibility at scale $s$. We obtain a common law $\mu$ and

   $$
      L_{y^u}z'=A_u+sC_-d_u(y)+e_u(y),\qquad
      \|A_u\|\le \alpha s,\qquad \|e_u\|_{L^2(\mu)}\le sR^{-95}.
   $$

   For each $u$ and $a=x^u$, the second moment estimate in [expansion](#20_conjugates/2_pairs::lem::expansion) and step 1 give

   $$
     \|L_a C_- d_u\|_{L^2(\mu)}
       \le \sqrt{\tau/2}\|L_a C_-\|_2
       \le \sqrt\tau R^{-80}\sqrt f=R^{-78}.
   $$

   Put $c_u=L_a z'+L_a A_u$. Then $\|c_u\|\le3\alpha s$ because $\ell_{z'}(a)\le\alpha s$ and $\|L_a\|\le2$. Using $q_y^u=(y^u)^{-1}a y^u$ yields

   $$
      \begin{aligned}
       L_{q_y^u}z'
          &=U_{y^u}^*\big(L_a z'+L_a L_{y^u}z'\big)
            =U_{y^u}^* c_u+\xi_u(y),\\
       \xi_u(y)&=U_{y^u}^*\big(s L_a C_-d_u(y)+ L_a e_u(y)\big),\\
       \|\xi_u\|_{L^2(\mu)}
          &\le sR^{-78}+2sR^{-95}\le 2sR^{-78}.
      \end{aligned}
   $$

   Let $\Omega_0$ consist of the labels $y$ with $\|\xi_u(y)\|\le sR^{-60}$ for every $u\in\mathcal F$. Applying Markov's inequality to squared norms and summing over the list gives

   $$
       1-\mu(\Omega_0)\le 4kR^{-36}<\tfrac12,\qquad
       h(\Omega_0)\ge h(Y_0)-k/\tau-\log2 ,
   $$

   where the size estimate is from [expansion](#20_conjugates/2_pairs::lem::expansion).

4. **The inverse action on each fixed vector.**
   Starting with $\Omega_0$, restrict the current nonempty subset of labels once for each $u\in\mathcal F$. For this $u$ transport the labels by the injection $y\mapsto(y^u)^{-1}$. Use [column](1_tilt.md#20_conjugates/1_tilt::lem::column) on the transported subset with

   $$
     B=\{(y^u)^{-1}:y\in Y_0\},\quad
     C=C_+/\alpha,\quad w=c_u/(3\alpha s),\quad
     \varepsilon=R^{-80}\sqrt f
   $$

   and the same $\tau,N$. Both $\|C\|$ and $\|w\|$ are at most one. Since $L_{g^{-1}}=-L_g U_g^*$, step 1 gives $\|C L_b\|_2\le\varepsilon$ for every $b\in B$. Also $B^N=\{(g^u)^{-1}:g\in Y_0^N\}$ by reversing the order of the factors. Hence $h(B^N)\le1.001 f$ and the parameter in [column](1_tilt.md#20_conjugates/1_tilt::lem::column) satisfies

   $$
      d_0\le N R^{-78}+\sqrt{1.001 R^4/N}
        \le 2R^{-48}+\sqrt{1.001}\,R^{-13}
        \le 3R^{-13}.
   $$

   Transport the selected subset back to the original labels. Its logarithmic size has decreased by at most $1/\tau+\log2$. For every pair $y,y'$ in it the column estimate gives

   $$
      \|C_+(U_{y^u}^*-U_{(y')^u}^*)c_u\|
           \le 12\alpha^2 s\sqrt{d_0}.
   $$

   The bounds for $\xi_u$ on $\Omega_0$ then imply

   $$
      \|C_+ L_{q_y^u}z'-C_+ L_{q_{y'}^u}z'\|
         \le 12\alpha^2 s\sqrt{3R^{-13}}+2\alpha sR^{-60}
         \le sR^{-5}.
   $$

   This diameter bound persists under every further restriction. Thus the final nonempty subset $\Omega_*$ satisfies it for all $u\in\mathcal F$, and $h(\Omega_*)\ge h(\Omega_0)-k(1/\tau+\log2)$.

5. **The second segment.**
   For all $u,y$ in the remaining sets, subadditivity gives

   $$
          \ell_{z'}(q_y^u)\le\ell_{z'}(x^u)+2\ell_{z'}(y^u)
                      \le3\alpha s .
   $$

   Use [expansion](#20_conjugates/2_pairs::lem::expansion) afresh on $\Omega_*$ for $F_+$, with $g_u(y)=q_y^u$ and scale $s'=4\alpha s$. This is allowed because $0<s'\le 4R^{.336}<R^{.34}$. With the new law $\mu'$,

   $$
      L_{q_y^u}z''=A'_u+s'C_+d'_u(y)+e'_u(y),\qquad
      \|e'_u\|_{L^2(\mu')}\le s'R^{-95}.
   $$

   The centered linear term is small pointwise. Indeed, for each $y\in\Omega_*$,

   $$
       s'C_+d'_u(y)
           =\sum_{t\in\Omega_*}\mu'(t)
              \big(C_+L_{q_y^u}z'-C_+L_{q_t^u}z'\big),
       \qquad \|s'C_+d'_u(y)\|\le sR^{-5}
   $$

   by step 4. Let $Y_1$ consist of those $y\in\Omega_*$ with $\|e'_u(y)\|\le sR^{-5}$ for every $u$. The total exceptional mass is at most $k(s'R^{-95}/(sR^{-5}))^2=16k\alpha^2R^{-180}<1/2$. Thus $Y_1$ is nonempty and $h(Y_1)\ge h(\Omega_*)-k/\tau-\log2$.

   For $y,y'\in Y_1$ the two vectors $L_{q_y^u}z''$ and $L_{q_{y'}^u}z''$ are each within $2sR^{-5}$ of $A'_u$. Applying the orthogonal map $U_{q_{y'}^u}^*$ to their difference gives

   $$
        \ell_{z''}\big((q_{y'}^{-1}q_y)^u\big)
         =\|L_{q_y^u}z''-L_{q_{y'}^u}z''\|
         \le4sR^{-5}\le sR^{-3}.
   $$

   Summing the losses from the two applications of [expansion](#20_conjugates/2_pairs::lem::expansion) and the $k$ applications of [column](1_tilt.md#20_conjugates/1_tilt::lem::column), and using $k\ge1$ and $f/R^4>1$, gives

   $$
       \begin{aligned}
       h(Y_0)-h(Y_1)
          &\le 2(k/\tau+\log2)+k(1/\tau+\log2)\\
          &\le 3k(f/R^4+\log2)\le 6R^{.002} f/R^4\le f/R^2 .
       \end{aligned}
   $$

   All estimates used only the given list $\mathcal F$ and hold uniformly for arbitrarily small $s$. In particular, let $r_i=R^{1/3-i}$ and $s=(1+2b_0)r_i$ for a nonnegative $b_0$ with $1+2b_0\le R^{.335-1/3}$. Then $s\le R^{.335}$ at every level, and both cases give

   $$
           sR^{-3}=(1+2b_0)R^{-2}r_{i+1}\le r_{i+1}.
           \qquad\blacksquare
   $$
