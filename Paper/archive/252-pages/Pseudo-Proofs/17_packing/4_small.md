---
namespace: 17_packing/4_small
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../3_sections/1_setup.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/2_quotients.md
  - ../12_states/1_state.md
  - 3_bounds.md
---

# Small coefficients and the finest projection bound

For a commuting table the diagonal of the given projection defines a probability measure on joint eigenvectors. Normalizing the squared moduli in each nonzero row gives a reversible transition matrix. This puts the eigenvalue vectors near a space of dimension linear in the rank. We use the density upper bound on the original state when changing the measure.

---

<a id="17_packing/4_small::lem::commuting_table"></a>`lem::commuting_table` << [17_packing/3_bounds::as::window](3_bounds.md#17_packing/3_bounds::as::window), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Small coefficients on a commuting table).**
Assume [window](3_bounds.md#17_packing/3_bounds::as::window). Let $\omega$ be a state with

$$
         \omega\preceq C R^{200}\Pi/f,\qquad
         |\operatorname{tr}(\omega U_x)|\le W^{-40}
                               \quad(1\ne x\in D_{R^{.01}})
$$

for fixed $C$. If $\varnothing\ne Y_0\subseteq D_{R^{.004}}$ is pairwise commuting, then

$$
                          h(Y_0)\ll\ell(1+dW^{-78}).
$$

**Proof.**

1. **A reversible kernel.**
   Simultaneously diagonalize the commuting unitaries $U_y$ for $y\in Y_0$, and let $\chi_i(y)$ be the eigenvalue in position $i$. In this basis put

   $$
           p_i=\Pi_{ii},\qquad \pi_i=p_i/d,\qquad q_i=\omega_{ii}.
   $$

   Both $\pi$ and $q$ are probabilities, with $q_i\le C R^{200}(d/f)\pi_i$. Where $p_i=0$ the whole row and column of $\Pi$ vanish, since $\sum_j|\Pi_{ij}|^2=p_i$ by $\Pi^2=\Pi$. Also $q_i=0$ there. Omit these indices and set

   $$
                           K_{ij}=|\Pi_{ij}|^2/p_i .
   $$

   The row sums are one and $\pi_i K_{ij}=\pi_j K_{ji}$, giving stationarity and self-adjointness on $L^2(\pi)$. The operator is positive semidefinite since the matrix $(|\Pi_{ij}|^2)_{ij}$ is the Gram matrix of $\Pi e_i\otimes\overline{\Pi e_i}$. It is a contraction by Jensen's inequality and stationarity. Its trace is $\sum_i p_i=d$, so the spectral subspace $F$ for $[1/2,1]$ has dimension at most $2d$.

2. **Eigenvalue vectors.**
   For $\chi(y)=(\chi_i(y))_i$ the quadratic form for $I-K$ is

   $$
     \begin{aligned}
       \langle\chi(y),(I-K)\chi(y)\rangle_\pi
        &=\frac{1}{2d}\sum_{i,j}|\Pi_{ij}|^2
                                   |\chi_i(y)-\chi_j(y)|^2\\
        &=\frac{\|\Pi U_y-U_y\Pi\|_2^2}{2d}
          \ll R^{-498}f/d
     \end{aligned}
   $$

   by [window](3_bounds.md#17_packing/3_bounds::as::window). The squared distance in $L^2(\pi)$ to $F$ is at most twice this expression, by the spectral bound on $F^\perp$. Map $F$ to $L^2(q)$ by restricting functions to the support of $q$. In this space the squared distance of $\chi(y)$ to the image is at most

   $$
                     O\left(R^{200}\frac d f R^{-498}\frac f d\right)
                          =O(R^{-298}) .
   $$

   In particular the image is nonzero, since the vectors have norm one in $L^2(q)$. For distinct $y,z\in Y_0$ the displacement product rule<sup>[displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement)</sup> gives $1\ne y^{-1}z\in D_{2R^{.004}}\subseteq D_{R^{.01}}$ for large $W$. Thus

   $$
            |\langle\chi(y),\chi(z)\rangle_q|
              =|\operatorname{tr}(\omega U_{y^{-1}z})|\le W^{-40}.
   $$

   Project orthogonally in $L^2(q)$ onto the image of $F$ and normalize. Each of these two operations changes a vector by $O(R^{-149})$, the second by the reverse triangle inequality. By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) the resulting unit vectors have pairwise inner product moduli at most $\zeta=W^{-39}$ for all sufficiently large indices.

3. **Counting by tensor powers.**
   Put $l=\lceil20e d\zeta^2\rceil$. Take the $l$-fold tensor power of each resulting vector. These tensors lie in the symmetric power, of dimension at most

   $$
       D_l=\binom{2d+l-1}{l}\le\left(\frac{e(2d+l)}l\right)^l,
       \qquad D_l\zeta^{2l}\le(1/10+e\zeta^2)^l<1/2.
   $$

   Indeed, each coefficient of a symmetric tensor depends only on the multiplicities of the $2d$ basis indices, which sum to $l$. Inserting $2d-1$ separators into a row of $l$ marks gives the binomial count. The estimate uses $l!\ge(l/e)^l$, obtained by comparing $\sum_{i=1}^l\log i$ to $\int_1^l\log x\,dx$. Write $N=|Y_0|$ and let $A$ be the Gram matrix of the tensors. Since $\operatorname{rank}A\le D_l$, Cauchy–Schwarz on the nonzero eigenvalues gives

   $$
       N^2=(\operatorname{tr} A)^2
            \le D_l\operatorname{tr}(A^2)
            \le D_l(N+N^2\zeta^{2l}).
   $$

   Hence $N\le2D_l$. Since $d/l\le1/(20e\zeta^2)$, including when $l=1$, we have $\log D_l=O(l\ell)$. This proves the lemma. $\blacksquare$

---

<a id="17_packing/4_small::lem::commuting_reduction"></a>`lem::commuting_reduction` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Reduction to a commuting table).**
Let $(V_s)$ be increasing balls in a finite group. Let $\varnothing\ne E\subseteq V_1$ have $t=\operatorname{dl}\langle E^{-1}E\rangle<\infty$ and put $s_i=100^{i+1}$ for $0\le i\le t$. Suppose that on any subset of $V_{s_t}$ successive intersections with centralizers of elements of $V_{s_t}$ give at most $M_0$ strict decreases. Let $b_0$ be the largest log size of a nonempty pairwise commuting subset of $V_{s_t}$. Then

$$
                  h(E)\le\big(1+t(M_0+M_0^2)\big)b_0 .
$$

**Proof.**
If $t=0$, then $|E|=1$. Otherwise start with $E$ and retain a subset at each step. Process $i=t-1,t-2,\ldots,0$ in this order. For the current subset $E'$ put $\Gamma=\langle(E')^{-1}E'\rangle$. On entering step $i$ we require

$$
                   \Gamma^{(i+1)}\cap V_{s_{i+1}}\subseteq Z(\Gamma).
$$

This holds initially by the definition of $t$. Fix the current group throughout this step and write $U_a=\Gamma^{(i)}\cap V_{a s_i}$.

1. **Central commutators.**
   Choose at most $M_0$ tests $x_j\in U_1$ detecting centralization of $U_1$ on $V_2$. Choose at most $M_0$ tests $z_l\in U_4$ detecting centralization of $U_4$ on $V_{10s_i}$. To make each choice, successively add a test removing some remaining candidate until no further such test exists. Both test sets and candidate sets lie in $V_{s_t}$.

   For $a_0\in E'$ translate to $Y=a_0^{-1}E'\subseteq\Gamma\cap V_2$. Then $Y^{-1}Y=(E')^{-1}E'\subseteq V_2$. For $y\in Y$ record every $[x_j^y,z_l]$. Both arguments are in $\Gamma^{(i)}$ by normality. Each commutator has radius at most $2(s_i+4)+8s_i\le s_{i+1}$ and thus is central in $\Gamma$ by the entry condition. For each coordinate the possible values form a commuting table, so a largest class loses at most $M_0^2 b_0$ in log size.

2. **Differences of conjugates.**
   Fix $y_0$ in this class. Each

   $$
                          c_j(y)=(x_j^{y_0})^{-1}x_j^y
   $$

   centralizes all $z_l$ by the equal commutators. It lies in $\Gamma^{(i)}$ and has radius at most $2(s_i+4)\le4s_i$. Hence it belongs to $U_4$ and centralizes $U_4$ by the second set of tests. Each coordinate of the list $(c_j(y))_j$ therefore has commuting values. Retaining a largest class of this second list costs at most $M_0 b_0$.

3. **Passing to the next group.**
   For any two surviving elements $y,y'$ the equalities $x_j^y=x_j^{y'}$ give $y^{-1}y'\in V_2$ centralizing all $x_j$, hence centralizing $U_1$. Take the corresponding subset $E''$ of $E'$ by undoing the translation. Its group $\Gamma'=\langle(E'')^{-1}E''\rangle$ centralizes $U_1$. Since $\Gamma'\le\Gamma$,

   $$
             (\Gamma')^{(i)}\cap V_{s_i}\subseteq U_1\cap\Gamma'
                                                \subseteq Z(\Gamma').
   $$

   This gives the entry condition for the next step. After step zero the surviving left differences all belong to the center of the final group, since $V_2\subseteq V_{s_0}$. Translating this last subset by the inverse of one member therefore gives a commuting table in $V_{s_t}$ of the same size. Its log size is at most $b_0$. Adding the losses over the $t$ steps proves the bound. $\blacksquare$

---

<a id="17_packing/4_small::prop::small_loss"></a>`prop::small_loss` << [17_packing/3_bounds::as::window](3_bounds.md#17_packing/3_bounds::as::window), [17_packing/3_bounds::def::loss](3_bounds.md#17_packing/3_bounds::def::loss), [12_states/1_state::def::passage](../12_states/1_state.md#12_states/1_state::def::passage), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Proposition (Loss under small coefficients).**
Assume [window](3_bounds.md#17_packing/3_bounds::as::window) and let $\omega$ be a state with

$$
         \omega\preceq C R^{200}\Pi/f,\qquad
         |\operatorname{tr}(\omega U_x)|\le W^{-40}
                               \qquad(1\ne x\in D_{R^{.01}})
$$

for fixed $C$. Uniformly for nonempty $T\subseteq D_{R^{.003}}$ and $L=\langle T\rangle$,

$$
                  h(T)-h(\rho_L(T))\le\kappa(T)=o(f/W).
$$

**Proof.**
Use [reduction](3_bounds.md#17_packing/3_bounds::lem::reduction) to obtain $E\subseteq T$ with $t=\operatorname{dl}\langle E^{-1}E\rangle\le10^7\ell$. For [commuting_reduction](#17_packing/4_small::lem::commuting_reduction) take $V_s=D_{R^{.003}s}$, increasing balls by [displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement). By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack),

$$
       s_t=100^{t+1}\le W^{O(1)}=R^{o(1)},\qquad
       V_{s_t}\subseteq D_{R^{.004}}
$$

eventually. Thus the chain bound holds with $M_0=M=O(W)$ by [reduction](3_bounds.md#17_packing/3_bounds::lem::reduction) and [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit). Apply [commuting_table](#17_packing/4_small::lem::commuting_table) to every commuting subset in the required ball. The result of [commuting_reduction](#17_packing/4_small::lem::commuting_reduction) is

$$
         h(E)\ll(1+W^2\ell)\ell(1+dW^{-78})=o(f/W).
$$

Indeed $d\ll f$ by [window](3_bounds.md#17_packing/3_bounds::as::window), and after division by $f/W$ the right-hand bound is $O(W^3\ell^2/f+W^{-75}\ell^2)=o(1)$ since $f\ge b_*$ and [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) holds. Substituting into [reduction](3_bounds.md#17_packing/3_bounds::lem::reduction) and using [loss](3_bounds.md#17_packing/3_bounds::def::loss) proves the claim. $\blacksquare$
