---
namespace: 18_phases/8_powers
imports:
  - 1_data.md
  - 6_window.md
  - ../17_shifts/7_detection.md
  - 7_module.md
  - 2_sampling.md
---

# Integral inversion for a cyclic prime power

We use the polynomial $G(Z)=(1-Z)\prod_{k=1}^{T_*}(1-Z^k)$ to obtain a common denominator for phase differences on a prime power orbit. The inversion is a sum over orders of roots of unity, with integral coefficients. Thus it applies to circle values with a controlled additive error.

---

<a id="18_phases/8_powers::def::power_indices"></a>`def::power_indices` << [18_phases/6_window::def::common_polynomial](6_window.md#18_phases/6_window::def::common_polynomial)

**Definition (Common power and multiplicities).**
For each prime $p$ let $v_p(k)$ be the exponent of $p$ in $k$ and define

$$
 \begin{aligned}
    b_p&=\lfloor\log_p T_*\rfloor,\qquad
    H_p=1+p^{b_p}+\sum_{k=1}^{T_*}p^{v_p(k)},\\
    c_p&=\begin{cases}
       \lceil\log_p H_p\rceil & p\le2T_*+3,\\
       0 &p>2T_*+3 ,
     \end{cases}
         \qquad L_*=\prod_p p^{c_p}.
 \end{aligned}
$$

---

<a id="18_phases/8_powers::lem::power_size"></a>`lem::power_size` << [def::power_indices](#18_phases/8_powers::def::power_indices)

**Lemma (Cost of a common power).**
One has $c_p\ge b_p$ for every prime and $\log L_*=O(T_*)$. Over $\mathbb F_p$ the multiplicity of the root one in $(1-Z^{p^{b_p}})G(Z)$ is $H_p$. When $p>2T_*+3$, $H_p=T_*+2$ and $2H_p-1<p$.

**Proof.**

The multiplicity of one in $1-Z^k$ over $\mathbb F_p$ is $p^{v_p(k)}$, by factoring off that power using Frobenius. This gives the multiplicity and, for $p>2T_*+3$, the assertion on $H_p$. The inequality $c_p\ge b_p$ follows from $H_p\ge p^{b_p}$ for small primes and $b_p=0$ for large ones. Moreover

$$
  \sum_{k\le T_*}p^{v_p(k)}
     =T_*+\sum_{j=1}^{b_p}(p^j-p^{j-1})\lfloor T_*/p^j\rfloor
     \le T_*(1+\log_2 T_*).
$$

Thus $c_p\log p\le\log(pH_p)=O(\log(2T_*))$ for $p\le2T_*+3$. There are $O(x/\log(2x))$ primes up to $x\ge2$. Indeed the product of the primes in $(m,2m]$ divides $\binom{2m}{m}\le4^m$. Taking $m$ to be successive powers of two gives $\sum_{p\le x}\log p=O(x)$, which bounds the count above $\sqrt x$, and the other primes number at most $\sqrt x$. This proves the bound on $L_*$. $\blacksquare$

---

<a id="18_phases/8_powers::def::local_closure"></a>`def::local_closure` << [18_phases/1_data::as::phase_data](1_data.md#18_phases/1_data::as::phase_data), [17_shifts/7_detection::def::primary_part](../17_shifts/7_detection.md#17_shifts/7_detection::def::primary_part), [def::power_indices](#18_phases/8_powers::def::power_indices)

**Definition (Local normal subgroups).**
For fixed $O$ and $p\le R$ define

$$
 \begin{aligned}
        \mathcal S_O&=\bigcup_\ell (A_\ell)_O,\\
        C_{p,O}(a)&=\langle h (u_b)^{p^a} h^{-1}:
                       b\in\mathcal S_O,\ h\in P_O,\ u_b= (b)_p\rangle
                                               \quad(a\ge0).
 \end{aligned}
$$

Here $(b)_p$ is the cyclic $p$-part of the permutation $b$. In generating $C_{p,O}(a)$ we may restrict $h$ to words of length at most $R^4$ from the images of $S$. Indeed the first equality of successive generated subgroups gives normality, and the number of strict increases is at most $\log_2|P_O|\le R\log_2 R$.

---

<a id="18_phases/8_powers::lem::phase_denominator"></a>`lem::phase_denominator` << [def::local_closure](#18_phases/8_powers::def::local_closure), [18_phases/7_module::def::local_errors](7_module.md#18_phases/7_module::def::local_errors), [18_phases/1_data::as::correction](1_data.md#18_phases/1_data::as::correction), [18_phases/6_window::def::common_polynomial](6_window.md#18_phases/6_window::def::common_polynomial)

**Lemma (A common denominator for phase differences).**
Fix $O$, $p\le R$, and write $n=\lfloor\log_p R\rfloor$, $M=p^n$, $b_*=b_p$. Suppose $b_*<n$. There is a power $D_p$ of $p$, divisible by $m_p$ and with $\log D_p=o(K)$ uniformly, with the following property.

Let $u$ be the cyclic $p$-part of $h b h^{-1}$ for $b\in\mathcal S_O$ and $h$ of $S$ length at most $R^4$ on $O$. For every $c\in\mathcal C$,

$$
             \big\|D_p(\alpha_c|_O)(u^{p^{b_*}}-1)\big\|_\infty
                           \le X^{-49}.
$$

**Proof.**

1. **When $p>\deg G$.**
   Write $\alpha=\alpha_c|_O$. We have $u^M=1$ by cycle lengths. By [prime_relations](7_module.md#18_phases/7_module::lem::prime_relations), for each integer $j$,

   $$
                     \alpha G(u^j)=z_j+\epsilon_j,
           \qquad z_j\in J_{p,O},\quad \|\epsilon_j\|_\infty\le2X^{-50}.
   $$

   When $p>\deg G$, each positive degree in $G$ is coprime to $M$. Since $G(0)=1$ and $G(1)=0$, summing the operators for $0\le j<M$ gives

   $$
                         M-\sum_{j=0}^{M-1}u^j.
   $$

   Multiply the summed relation by $m_p(u-1)$. This kills all the $z_j$ and the geometric sum, so $D_p=M m_p$ works with error at most $4D_p X^{-50}$. Here $b_*=0$ and $\log D_p=o(K)$ by [phase_increments](2_sampling.md#18_phases/2_sampling::lem::phase_increments).

2. **An identity for $p\le\deg G$.**
   Set $d_*=p^{b_*+1}>T_*$ and

   $$
           I_k(Z)=\sum_{j=0}^{d_*-1}\sum_{i=0}^{j-1}Z^{ki},
                 \qquad I(Z)=I_1(Z)\prod_{k=1}^{T_*} I_k(Z).
   $$

   At any primitive $d_*$th root $\xi$,

   $$
         (1-\xi^k) I_k(\xi)=\sum_{j=0}^{d_*-1}(1-\xi^{kj})=d_*
                              \qquad (1\le k\le T_*).
   $$

   Hence $I(\xi)G(\xi)=d_*^{T_*+1}$. At any root of order dividing $p^{b_*}$ one has $G(\xi)=0$ by the factor with index $p^{b_*}$.

   For $0\le r\le n$ put $R_r(Z)=\sum_{i=0}^{M/p^r-1} Z^{ip^r}$, and for $r>b_*$ put $v_r=p^{r-b_*-1}$. The following congruence holds modulo $Z^M-1$ in the integer polynomial ring.

   $$
       \sum_{r=b_*+1}^{n}p^r R_r(Z)I(Z^{v_r})G(Z^{v_r})
              \equiv d_*^{T_*+1}\big(M-p^{b_*}R_{b_*}(Z)\big).
   $$

   At a root of order $p^s$, the terms with $r<s$ vanish by $R_r$, and those with $r>s$ vanish by $G$. For $s>b_*$ the single term at $r=s$ gives $M d_*^{T_*+1}$. For $s\le b_*$ both sides vanish. Equality at all roots and monic division prove the congruence.

3. **Estimating all orders together.**
   Substitute $u$ into this identity and apply it to $\alpha$. For each $G(u^{v_r})$ use the phase relation in step 1. Multiply by $m_p(u^{p^{b_*}}-1)$. The terms from $J_{p,O}$ disappear, as does the term containing $R_{b_*}$. We get the claimed inequality with

   $$
                      D_p=M m_p d_*^{T_*+1},
   $$

   since the error is bounded by

   $$
                     4m_p n M d_*^{2T_*+2}X^{-50}\le X^{-49}.
   $$

   Indeed $\|I\|_1\le d_*^{2T_*+2}$, the coefficient sum of $p^rR_r$ is $M$, and permutation actions preserve the maximum circle distance. Also $d_*\le p T_*\le(T_*+1)^3$, $n\le W'/\log 2$, and $T_*\log(2T_*)=o(K)$. Together with $\log m_p=O((W')^2\log(2W'))=o(K)$ these estimates give both the error bound and $\log D_p=o(K)$. $\blacksquare$

---

<a id="18_phases/8_powers::lem::rounded_module"></a>`lem::rounded_module` << [def::local_closure](#18_phases/8_powers::def::local_closure), [18_phases/7_module::def::local_errors](7_module.md#18_phases/7_module::def::local_errors), [18_phases/7_module::def::merged_points](7_module.md#18_phases/7_module::def::merged_points), [18_phases/1_data::as::correction](1_data.md#18_phases/1_data::as::correction), [18_phases/6_window::def::common_polynomial](6_window.md#18_phases/6_window::def::common_polynomial)

**Lemma (A rounded module for one local action).**
Keep the setting of [phase_denominator](#18_phases/8_powers::lem::phase_denominator), including $b_p<n$. There is a finite abelian $p$-group $V\le\mathbb T^O$, invariant under $P_O$, with $J_{p,O}\le V$ and $\log_p |V|\le R^4$, with the following properties.

1. For $b\in\mathcal S_O$ and $u$ any $P_O$-conjugate of $(b)_p$,

   $$
                          V(1-u^{p^{b_p}})G(u)\subseteq J_{p,O}.
   $$

2. Within $C_{p,O}(b_p)$ the kernel on $V$ is contained in the kernel on the merged points $\bar O$. If $J_{p,O}=0$ the kernels coincide.

**Proof.**

1. **Constructing the module.**
   Write $D=D_p$ and $C_*=C_{p,O}(b_p)$. Fix a basepoint in each $C_*$-orbit and denote the basepoint of the orbit of $y$ by $y_0$. Use generators of $C_*$ with conjugators of length at most $R^4$, as in [local_closure](#18_phases/8_powers::def::local_closure). These generators are exactly the powers used in [phase_denominator](#18_phases/8_powers::lem::phase_denominator). The same phase bound holds for inverse steps by changing the starting point. A path from $y_0$ to $y$ of length at most $R$ gives

   $$
                    \|D(\alpha_c(y)-\alpha_c(y_0))\|_{\mathbb T}
                           \le R X^{-49}.
   $$

   Choose $v_c(y)$ in the grid $(D^{-1}\mathbb Z)/\mathbb Z$ with

   $$
                 \|\alpha_c(y)-\alpha_c(y_0)-v_c(y)\|_{\mathbb T}
                              \le R X^{-49}.
   $$

   Such a choice follows by dividing a nearest-integer approximation by $D$.

   Set $J=J_{p,O}$ and

   $$
                      V=J+\langle v_c h:c\in\mathcal C,\ h\in P_O\rangle .
   $$

   This is invariant and lies in the same grid on all coordinates, since $m_p\mid D$ and $m_p J=0$. In particular $\log_2|V|\le R\log_2 D<R^4$ for large $X$, using $\log D=o(K)$ and $\log K=o(W')$. The subgroup is generated modulo $J$ by translates with $|h|_S\le R^4$ on $O$. Indeed every strict increase of the generated subgroup at successive radii doubles its order and equality gives invariance.

   First take $u=(h b h^{-1})_p$ with a conjugator of this length. From [prime_relations](7_module.md#18_phases/7_module::lem::prime_relations) at $j=1$, multiply by $1-u^{p^{b_p}}$. The error is at most $4X^{-50}$ and the resulting exact error-group element is in $J$ by invariance. This extra factor kills the function $y\mapsto\alpha_c(y_0)$ since $u^{p^{b_p}}\in C_*$. Hence

   $$
                    v_c(1-u^{p^{b_p}})G(u)\in J .
   $$

   Indeed the distance from the specified element of $J$ is at most $4X^{-50}+2R X^{-49}\|G\|_1<1/D$, and both functions take values in the grid.

   For any polynomial $Q$ and $u_0=(b)_p$, we have $(v_c h)Q(u_0)=v_c Q(h u_0 h^{-1})h$. Thus the relation for short conjugators proves the inclusion for all of $V$ at $u_0$, by the generating assertion and invariance of $J$. Invariance of $V$ and $J$ under $P_O$ now extends it to every conjugate.

2. **Comparing the kernels.**
   Let $k\in C_*$ act trivially on $V$. Each conjugate $h k h^{-1}$ with $h\in P_O$ acts trivially on every $v_c$ and lies in $C_*$ by normality. Hence $h k y$ and $h y$ have the same basepoint and

   $$
                 \|\alpha_c(h k y)-\alpha_c(h y)\|_{\mathbb T}
                            \le 2R X^{-49}\le X^{-20}.
   $$

   The points $y,ky$ lie in the same $P$-orbit and satisfy the edge condition for all $c$ and all $h$, because every action on $O$ from $P$ is represented in $P_O$. Thus $k$ fixes every merged point.

   Conversely, suppose $k\in C_*$ fixes every merged point. Then $h k y$ and $h y$ lie in the same component by equivariance, so their phase difference is at most $R X^{-20}$. They still have the same basepoint. It follows that the grid values $v_c(h k y)$ and $v_c(h y)$ differ by at most $R X^{-20}+2R X^{-49}<1/D$, hence agree. This proves that $k$ fixes every translate $v_c h$. When $J=0$, these generate $V$, giving the reverse inclusion. $\blacksquare$
