---
namespace: 18_phases/7_module
imports:
  - 1_data.md
  - 2_sampling.md
  - 3_characters.md
  - 6_window.md
  - ../17_shifts/7_detection.md
---

# A common phase group and a common quotient of the point set

We combine the short kernels in the genuine group. Since each element of their normal closure is still short, we can obtain a single equivariant collection of exact characters on it. We also merge points using the entire permutation group, testing only the given short witnesses.

---

<a id="18_phases/7_module::def::common_kernel"></a>`def::common_kernel` << [18_phases/1_data::as::phase_data](1_data.md#18_phases/1_data::as::phase_data), [18_phases/3_characters::def::axis_module](3_characters.md#18_phases/3_characters::def::axis_module)

**Definition (Common kernel).**
Write $U_\ell\le C$ for the short kernel of the axis $\ell$ and set

$$
           U^+=\langle u^g:u\in U_\ell,\ \ell\text{ any axis},\ g\in H\rangle
                         \le C,
$$

where $u^g=gug^{-1}$ in $H$. The subgroup is normal in $H$.

---

<a id="18_phases/7_module::lem::common_characters"></a>`lem::common_characters` << [def::common_kernel](#18_phases/7_module::def::common_kernel), [18_phases/1_data::def::axis_words](1_data.md#18_phases/1_data::def::axis_words), [18_phases/2_sampling::def::phase_module](2_sampling.md#18_phases/2_sampling::def::phase_module)

**Lemma (Equivariant exact phases).**
Every element of $U^+$ has $Y$ length at most $X^{46}$. There is an injective homomorphism $\lambda^+:U^+\to\mathbb T^\Omega$ such that

$$
 \begin{aligned}
      &\|\lambda^+(u)-\alpha_u\|_\infty\le X^{-73}\qquad(u\in U^+),\\
      &\lambda^+(ug)=\lambda^+(u)g
                      \qquad(u\in U^+,\ g\text{ a marked }S\text{ word}),
 \end{aligned}
$$

where the norm is maximum circle distance to zero, and $ug$ on the left denotes the right action by the inverse lift. The image has the support bound for $P$.

**Proof.**

1. **Length of every element.**
   Each $U_\ell$ has all elements of $Y$ length at most $X^{43}$ by [axis_kernel](3_characters.md#18_phases/3_characters::lem::axis_kernel). In forming $U^+$ it suffices to take conjugators of length at most $l=\lceil2X\rceil$ since the generated subgroups can strictly increase at most $\log_2|H|$ times and equality at a step gives normality. Among the conjugate subgroups so obtained, at most $l$ suffice to generate $U^+$ by strict increases in order. As they are all contained in the abelian group $C$, each element is a sum of one member from each selected subgroup. Its length is at most $l(X^{43}+2l)<X^{46}$.

2. **Correcting the phases.**
   For each point $y$ the circle value $\alpha_{u+v}(y)-\alpha_u(y)-\alpha_v(y)$ has a real lift $\Delta_y(u,v)$ of absolute value at most $X^{-74}$ for all $u,v\in U^+$. This follows from the scalar approximations and the model product error on these elements. By associativity,

   $$
       \Delta_y(u,v)+\Delta_y(u+v,w)
                  =\Delta_y(u,v+w)+\Delta_y(v,w),
   $$

   since the discrepancy is integral of absolute value less than one. Define $f_y(u)=\mathbb E_{w\in U^+}\Delta_y(u,w)$ using uniform measure. Averaging gives

   $$
              \Delta_y(u,v)=f_y(u)+f_y(v)-f_y(u+v).
   $$

   Hence $\lambda^+(u)(y)=\alpha_u(y)+f_y(u)$ modulo one is an additive character with the required approximation.

   For a letter $g$, conjugation by the block permuting approximation to $\pi(\widetilde g)^{-1}$ gives $\|\alpha_{ug}(y)-\alpha_u(gy)\|_{\mathbb T}=O(X^{-75})$ uniformly in $u,y$. The corresponding corrected characters of $U^+$ differ by less than $1/3$ everywhere, hence are identical, since a nontrivial finite subgroup of the circle contains a point at distance at least $1/3$ from zero. Iterate the equality to obtain equivariance for arbitrary words.

3. **Support.**
   For $0\ne u\in U^+$ the trace gap gives

   $$
            \mathbb E_y |\mathbf e(\lambda^+(u)(y))-1|^2\ge2\gamma-o(1)
   $$

   by the scalar approximation and the error bound. Each summand is at most four, so the image of $u$ is nonzero on mass at least $\gamma/4$. This proves injectivity and the support bound. $\blacksquare$

---

<a id="18_phases/7_module::def::local_errors"></a>`def::local_errors` << [def::common_kernel](#18_phases/7_module::def::common_kernel), [18_phases/2_sampling::def::phase_module](2_sampling.md#18_phases/2_sampling::def::phase_module)

**Definition (Error groups for individual primes).**
Write $\mathcal U=\lambda^+(U^+)$ using [common_characters](#18_phases/7_module::lem::common_characters). Let $\mathcal U_p$ be its $p$-primary subgroup and define

$$
            J_p=[\mathcal U_p,P],\qquad J_{p,O}=J_p|_O
                                   \le\mathbb T^O .
$$

Use the powers $m_p$ from [phase_increments](2_sampling.md#18_phases/2_sampling::lem::phase_increments) for $G=P$ and $U=\mathcal U$. Thus $J_{p,O}$ is $P_O$-invariant and killed by $m_p$, and the image of $P_O$ on $J_{p,O}$ is a $p$-group. Indeed its action is induced by the action of $P$ on the invariant subgroup $J_p\subseteq\mathcal U_p$.

Set $D_{\mathcal U}$ equal to the exponent of the image of $P$ on $\mathcal U$. We have $\log D_{\mathcal U}=O(W')$.

---

<a id="18_phases/7_module::lem::prime_relations"></a>`lem::prime_relations` << [def::local_errors](#18_phases/7_module::def::local_errors), [18_phases/1_data::as::correction](1_data.md#18_phases/1_data::as::correction), [18_phases/6_window::def::common_polynomial](6_window.md#18_phases/6_window::def::common_polynomial), [17_shifts/7_detection::def::primary_part](../17_shifts/7_detection.md#17_shifts/7_detection::def::primary_part)

**Lemma (A pointwise estimate on each prime power).**
Fix $O$, a prime $p$, $c\in\mathcal C$, and an element $b$ of $(A_\ell)_O$ in some axis. Take $g=h b h^{-1}$ in $P_O$, where $h$ is represented by an $S$ word of length at most $R^4$, and let $u=g_p$. For every integer $j$ there is $z_j\in J_{p,O}$ with

$$
             \big\|(\alpha_c|_O)G(u^j)-z_j\big\|_\infty
                                     \le 2X^{-50}.
$$

**Proof.**

1. **Realizing a local element and its powers.**
   Choose at most $\log_2|(A_\ell)_O|\le R\log_2 R$ axis letters generating $(A_\ell)_O$. Since it is abelian of exponent at most $R^{C_0}$, $b$ has an axis representative $b'$ of length at most $R^{C_0+2}$. Lift $h$ by its given word $h'$ and put $g'=h'b'(h')^{-1}$ as a marked word. Choose

   $$
                   0\le m<\operatorname{ord}(g)\le R^{C_0},
                      \qquad g^m=u^j .
   $$

   This single power realizes the required permutation on the whole of $O$.

   Writing $F(Z)=\sum_i f_i Z^i$, consider the element of $C$

   $$
       v=\sum_i f_i c(g')^{mi}
          =\big((c h')F((b')^m)\big)(h')^{-1}.
   $$

   Here every action is by a marked word in the true group. Since $c h'$ is one of the seeds, [axis_annihilator](6_window.md#18_phases/6_window::lem::axis_annihilator) and normality give $v\in U^+$.

2. **Reading the short witnesses.**
   The full expansion uses at most $2^{T_*}$ signed conjugates by words of $Y$ length $R^{O(1)}(1+\deg F)$. Thus all literal lengths are $X^{o(1)}$, including every intermediate product. The product error and block scalar and permutation approximations, applied once for each conjugate, give

   $$
                 \|\alpha_c F((g')^m)-\lambda^+(v)\|_\infty
                   \le X^{-73}+O(2^{T_*}X^{-75})<X^{-50}.
   $$

   Indeed each factor has scalar phases at the permuted points to operator error $O(X^{-75})$, as in [phase_sum](3_characters.md#18_phases/3_characters::lem::phase_sum), and [common_characters](#18_phases/7_module::lem::common_characters) controls the remaining error at $v$.

   Restrict to $O$ and multiply by $1-u^j$ in the integral group ring. This doubles the error at most. The global permutation of $g'$ has a cyclic $p$-part whose $j$th power restricts to $u^j$. Therefore $(\lambda^+(v)|_O)(1-u^j)$ lies in $J_{p,O}$ by part 2 of [phase_increments](2_sampling.md#18_phases/2_sampling::lem::phase_increments). This proves the assertion. $\blacksquare$

---

<a id="18_phases/7_module::def::merged_points"></a>`def::merged_points` << [18_phases/1_data::as::phase_data](1_data.md#18_phases/1_data::as::phase_data)

**Definition (Merging points).**
Join two points $y,z$ in the same $P$-orbit by an edge if

$$
           \|\alpha_c(gy)-\alpha_c(gz)\|_{\mathbb T}\le X^{-20}
                  \quad (g\in P,\ c\in\mathcal C).
$$

Use the connected components as new points $\bar\Omega$ with the induced probability. The construction is $P$-equivariant by definition of the edges. Write $\bar P$ for the new permutation image, $\bar x$ for the image of $x\in P$ and $\bar O$ for the new set coming from $O$. Components have at most $R$ points, so the edge inequality holds within any one component with $R X^{-20}$ on the right.

---

<a id="18_phases/7_module::lem::merged_support"></a>`lem::merged_support` << [def::merged_points](#18_phases/7_module::def::merged_points), [18_phases/1_data::def::axis_words](1_data.md#18_phases/1_data::def::axis_words)

**Lemma (Support and derived length after merging).**
If $1\ne x\in P$ and $|x|_S\le X^{3000}$, then $\bar x$ moves mass at least $\gamma/4$ on $\bar\Omega$. Moreover $\operatorname{dl}\bar P=\operatorname{dl}P$.

**Proof.**

1. **A witness for the moved mass.**
   Choose a marked word giving $x$. Its lift $\widetilde x$ has $Y$ length at most $X^{3000}R^{C_0}<X^{3900}$, and $\sigma(\widetilde x)=x$. Thus some $c\in\mathcal C$ gives $[\widetilde x,c]\ne1$. This commutator and all its prefixes are in the model. The squared Hilbert–Schmidt distance of its model from the identity, divided by $d$, is at least $2\gamma$. Replacing the two matrices by the given block and scalar approximations changes that quantity by $o(1)$ by unitarity and the operator error.

   The resulting quantity is $\mathbb E_y|\mathbf e(\alpha_c(xy))-\mathbf e(\alpha_c(y))|^2$, as is seen by taking the additive matrix commutator on each block and multiplying by the two inverse unitaries. Where $xy$ and $y$ lie in the same component the integrand is at most $(2\pi R X^{-20})^2$. Elsewhere it is at most four. This proves the stated lower bound on the moved mass.

2. **Generators in the kernel.**
   Let $j=\operatorname{dl}\bar P$. By [pair_images](2_sampling.md#18_phases/2_sampling::lem::pair_images), $j\le\operatorname{dl}P=O(W')$, and $\log|P|\le\log(|\Omega|!)\le X^5$ since $|\Omega|\le d\le X^3$.

   Starting at $S$, take pairwise commutators of the present generators and conjugate by words of length at most $\lceil2X^5\rceil$ at every step. This generates the next derived subgroup, since the normal closure of these commutators gives it, and the generated subgroups stabilize by this radius by doubling in order. Thus $P^{(j)}$ has generators of length $O(4^j X^5)<X^7$. Their images in $\bar P$ are trivial. The support assertion makes each generator trivial as well, proving equality of the lengths. $\blacksquare$
