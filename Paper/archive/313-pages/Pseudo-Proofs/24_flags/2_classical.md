---
namespace: 24_flags/2_classical
imports:
  - 1_data.md
---

# Obtaining rank bounds from one classical coordinate

A product of a few conjugates of a noncentral matrix can be made into a prescribed elementary matrix on a three-dimensional subspace. In small characteristic we shorten conjugators by taking a linear span. In large characteristic a unipotent element, or a family of commutators involving its powers, allows interpolation in many parameters while keeping each parameter degree small.

---

<a id="24_flags/2_classical::lem::elementary"></a>`lem::elementary` << [24_flags/1_data::def::flag_data](1_data.md#24_flags/1_data::def::flag_data)

**Lemma (Elementary matrices on three indices).**
In an active coordinate let $T=T_i$ have natural dimension $n$, and let $Y$ be a lift of a nonidentity element to the natural matrix cover. There is a copy of $\mathrm{SL}_3$ over the prime field in the cover in which each of

$$
                     I\pm E_{12},\qquad I+E_{23},\qquad I+E_{31}
$$

is a product of at most eight conjugates of $Y$ or $Y^{-1}$ by elements of the cover, with equally many positive and negative signs. Here $E_{ij}$ is a matrix unit. In the linear case the copy acts on three basis vectors, fixing the rest. In the form-preserving cases it acts also by inverse transpose on the three dual basis vectors of hyperbolic pairs.

**Proof.**

1. **The linear group.** In the linear case choose an elementary shear $s$ not commuting with $Y$, since commuting with every off-diagonal matrix unit forces a matrix to be scalar. The element $u=[Y,s]$ has

   $$
                        0<\operatorname{rank}(u-I)\le2 .
   $$

   Choose $e\in\ker(u-I)$ outside $\operatorname{im}(u-I)$, possible since $n\ge6$. There is a linear functional $f$ vanishing on $e$ with $fu^{-1}\ne f$, since the nonzero image of $u^{-1}-I$ equals the image of $u-I$. Direct multiplication gives

   $$
                        [u,I+ef]=I+e(fu^{-1}-f).
   $$

   This is a nonidentity shear. A change of basis makes it any of the displayed shears, and the determinant of that basis change can be adjusted on a spare coordinate.

2. **Elementary isometries.** For a preserved form write $\langle x,y\rangle$ with the first entry conjugate linear, using trivial conjugation except in the unitary case. Write $\langle y,x\rangle=\epsilon\overline{\langle x,y\rangle}$ with $\epsilon=-1$ in the symplectic case and $\epsilon=1$ otherwise. Use the polar form in the orthogonal case, requiring singular vectors to have quadratic value zero. All vectors are singular in the symplectic case. For orthogonal independent singular vectors $e,v$ put

   $$
                 R(e,v)x=x+v\langle e,x\rangle-\epsilon e\langle v,x\rangle .
   $$

   This lies in the cover. Indeed, take $e=e_1,\ v=f_2$ in hyperbolic coordinates with $\langle e_i,f_j\rangle=\delta_{ij}$. It acts as $I-E_{12}$ on the first half and by inverse conjugate transpose on the other. This action preserves the quadratic form as well in the orthogonal case. The special linear subgroup on the two halves belongs to the cover, since in the orthogonal case its elementary generators are commutators of such generators on three indices.

   For the coordinate choice, a totally singular independent list can be extended by hyperbolic partners. Pair the first vector to one and the others to zero by nondegeneracy. Add a multiple of the first vector to make this partner singular, using the surjective trace from the quadratic field extension in the unitary case. The trace is a nonzero linear map over the fixed field, since the polynomial $t+t^q$ does not vanish everywhere on $\mathbb F_{q^2}$. Split off this plane and continue.

   A space containing a hyperbolic plane is spanned by singular vectors. Each vector perpendicular to the plane becomes singular after addition of a vector of the plane with the required opposite value, by the same calculation.

   If $Y$ commuted with all $R(e,v)$ it would preserve their two-dimensional difference images $\langle e,v\rangle_{\rm span}$. Each singular line is the intersection of two such planes, since intersecting a maximal totally singular subspace with the perpendicular of a given vector loses at most one dimension. Thus all singular lines would be eigenlines. Independent orthogonal singular vectors have the same eigenvalue, by considering their sum. Any two remaining singular lines have a common perpendicular singular line distinct from both. The spanning assertion would force $Y$ to be scalar.

3. **Obtaining a shear.** Choose $s=R(e_0,v_0)$ with $u=[Y,s]\ne I$. Now $\operatorname{rank}(u-I)\le4$. In its kernel we can choose a hyperbolic pair $e,f$. Indeed each of the two paired totally singular halves of dimension at least ten meets the kernel in codimension at most four, so their intersections have a nonzero pairing. The complement $L=\langle e,f\rangle_{\rm span}^{\perp}$ is preserved by $u$, and $u$ acts nontrivially there. Choose a singular $v\in L$ with $w=uv-v\ne0$. Multiplication of $R(e,uv)R(e,v)^{-1}$ gives

   $$
           a=[u,R(e,v)],\qquad
           ax=x+w\langle e,x\rangle-\epsilon e\langle w,x\rangle
                              +c e\langle e,x\rangle
   $$

   for a scalar $c$. Take a singular $t\in L\cap w^\perp$ independent of $w$. There is a singular $z\in L\cap t^\perp$ with $\langle z,w\rangle\ne0$. Indeed, split off a hyperbolic pair containing $t$ to see that $(L\cap t^\perp)/\langle t\rangle_{\rm span}$ is nondegenerate and spanned by singular vectors. The image of $w$ is nonzero. There is ample dimension in each of these choices, since taking perpendiculars to three vectors in the original totally singular half loses at most three dimensions.

   Put $b=R(t,z)$, so $b$ fixes $e,f$ and $bw=w-\epsilon t\langle z,w\rangle$. Conjugating $a$ by $b$ replaces $w$ by $bw$ with unchanged $c$. The nonzero difference $bw-w$ is singular and perpendicular to $w$, so direct substitution yields

   $$
                           [b,a]=R(e,bw-w).
   $$

   In hyperbolic coordinates this is the desired shear on the first half and its dual on the second. Signed permutations and scalings of the first half give the required choices, correcting the determinant on a spare index. Finally $[Y,s]$ uses two conjugates of opposite signs. Each subsequent commutator with a fixed matrix doubles their number and preserves sign balance, giving at most eight. $\blacksquare$

---

<a id="24_flags/2_classical::lem::small_characteristic"></a>`lem::small_characteristic` << [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round)

**Lemma (A characteristic power).**
In one round with $p\le X^{10}$ there is $v\in\mathcal W(y)$ with $\ell(v)+1\le X^{30} L_0$. Neither short kernel centrality nor the model is needed for this conclusion.

**Proof.**

1. **Detecting the required power.** Choose $i$ with $\pi_i(y)\ne1$, and let $n=n_i$. On the natural matrix cover put

   $$
                   J(L)=\operatorname{tr}L\operatorname{tr}(L^{-1})
                        =\operatorname{tr}(\operatorname{Ad} L).
   $$

   Here $\operatorname{Ad}$ acts on all matrices by conjugation. If the projective image has $p$-power order, then a $p$-power of $L$ is scalar. All eigenvalues coincide, so $J(L)=n^2$ in characteristic $p$.

   Use [elementary](#24_flags/2_classical::lem::elementary). In the linear case multiply $I+E_{12}$ by $I\pm E_{21}$, the latter available by conjugation. Both the product and its inverse have trace $n\pm1$. In the form-preserving case multiply the three displayed shears in order. On the first half the trace increases by $\pm1$, and the inverse has unchanged trace because the reversed order has no three-term cycle. On the other half these changes are interchanged. Thus again both full traces are $n\pm1$. At least one sign gives $(n\pm1)^2\ne n^2$ since the two differences are $1+2n$ and $1-2n$.

2. **Shortening conjugators.** Fix the resulting sequence of at most 24 signed conjugates. For each position take the augmented vector

   $$
             \big(\operatorname{Ad}(gY^{\pm1}g^{-1}),1\big)
   $$

   in dimension $n^4+1$, with $Y$ lifting $\pi_i(y)$. The conjugation action on the first coordinate factors through $T_i$. The orbit under words of length at most $n^4$ in the inner letters spans the full orbit by stabilization of successive spans. For a list of these vectors $(A_j,c_j)$ the expression

   $$
                    \operatorname{tr}\Big(\prod_j A_j\Big)-n^2\prod_j c_j
   $$

   is multilinear. Since it is nonzero for one list, it is nonzero for some list using at most $n^4$ letters in each conjugator. Lift the conjugators to words in $\mathcal A_i$. The product $z\in P$ of the corresponding conjugates of $y^{\pm1}$ has $\ell(z)\le24(\ell(y)+2n^4X^3)$, and its projection at $i$ has order other than a power of $p$.

   Take $p^a$ the least power of $p$ at least $m$ and set $v=z^{p^a}$. Its projection remains nonidentity. Since $p^a\le pm$, the length bound follows. In each representation,

   $$
           r_E(v)=\operatorname{rank}((z-I)^{p^a}\mid E)
                      \le\rho_E(z)\le24\rho_E(y)
   $$

   by [rank_descent](1_data.md#24_flags/1_data::lem::rank_descent) and subadditivity of rank of differences from the identity on products. $\blacksquare$

---

<a id="24_flags/2_classical::def::directions"></a>`def::directions` << [24_flags/1_data::def::flag_data](1_data.md#24_flags/1_data::def::flag_data)

**Definition (Matrix groups for interpolation).**
Assume $p>X^{10}$ and fix an active coordinate of natural dimension $n$. Work over an algebraic closure of the natural field. In the span argument a rational vector, matrix or scalar means one defined over the original finite scalar field. Let $\mathcal G$ be $\mathrm{SL}_n$ in both linear and unitary cases, $\mathrm{Sp}_n$ in the symplectic case and $\mathrm{SO}_n$ in the orthogonal case.

The space $\mathfrak g$ of tangent matrices at $I$ consists of the trace-zero matrices for $\mathrm{SL}_n$, and of the skew-adjoint matrices for the other two groups. Indeed these are the linear terms of the defining equations, and local coordinates will also be given below. For matrices put $\operatorname{ad}_A(B)=AB-BA$.

---

<a id="24_flags/2_classical::lem::span"></a>`lem::span` << [def::directions](#24_flags/2_classical::def::directions)

**Lemma (Spanning by finite conjugation).**
For $0\ne A\in\mathfrak g$, the conjugates of $A$ by the finite natural cover span $\mathfrak g$ over the algebraic closure. A basis can be taken using at most $n^2$ inner generating letters per conjugator.

**Proof.**
Let $\mathcal M$ be the span. If a polynomial family of matrices preserves $\mathcal M$ by conjugation on the prime field and the conjugation polynomial has degree less than $p$, its coefficients preserve $\mathcal M$ by interpolation. In particular its derivative at $I$ gives stability under the corresponding $\operatorname{ad}$.

1. **Linear and unitary cases.**
   For the linear group the families $I+tR$, with $R$ a rational rank-one square-zero matrix, suffice. Their directions span the trace-zero matrices by the matrix units off the diagonal and the matrices $(e_i+e_j)(e_i^*-e_j^*)$. Here $e_i^*$ are the dual basis vectors. In the unitary case use an orthonormal basis, a nonzero $\theta$ with $\overline\theta=-\theta$, and isotropic vectors $v$. The matrices

   $$
                            I+t\theta v\overline v^{\mathsf T}
   $$

   belong to the special unitary group for $t$ in the fixed field. An orthonormal basis exists by diagonalization and surjectivity of the norm, which follows from cyclicity of the finite multiplicative group. To diagonalize, a nondegenerate Hermitian space has a vector of nonzero norm, since evaluation on all $x+a y$ would otherwise annihilate every pairing by varying $a$. Split off such vectors in turn.

   For $v=e_i+c e_j$ with $c^{q+1}=-1$, where the fixed field has order $q$, the direction divided by $\theta$ is

   $$
                      E_{ii}-E_{jj}+c E_{ji}-c^{-1}E_{ij}.
   $$

   The functions $1,c,c^{-1}$ are linearly independent on these $q+1>2$ scalars. The directions therefore span all trace-zero matrices. In both cases the conjugation polynomials have degree at most two. It follows that $\mathcal M$ is stable under brackets with every trace-zero matrix.

   The nonzero trace-zero matrix $A$ cannot be scalar since $p>n$. If $A_{ji}\ne0$ for $i\ne j$, then $\operatorname{ad}_{E_{ij}}^2(A)=-2A_{ji}E_{ij}$. For a diagonal nonscalar $A$ a single bracket with a suitable $E_{ij}$ suffices. From $E_{ij}$ we obtain $E_{ii}-E_{jj}$ by bracketing with $E_{ji}$. Bracketing with this diagonal gives all off-diagonal units incident to $i$ or $j$, since $2$ is invertible. Further brackets give all remaining units off the diagonal and all diagonal differences.

2. **Symplectic case.**
   Use $I+tR_u$ where $R_u x=u\langle u,x\rangle$, first with rational vectors $u$. Identifying matrices with bilinear forms via the nondegenerate form, these directions span all symmetric forms, by using basis vectors and their pairwise sums. This is the symplectic tangent space. Thus $\mathcal M$ is stable under all these brackets over the algebraic closure. We have

   $$
                 \operatorname{ad}_{R_u}^2(A)=-2\langle u,Au\rangle R_u .
   $$

   The symmetric form $(u,v)\mapsto\langle u,Av\rangle$ is nonzero, so some $u_0$ has nonzero diagonal value. For arbitrary $u$, the diagonal value at $u+t u_0$ is nonzero for all but finitely many scalars $t$. Interpolating the matrix $R_{u+t u_0}$ at zero gives $R_u\in\mathcal M$, as required.

3. **Orthogonal case.**
   Identify $a\wedge b$ with $x\mapsto a\langle b,x\rangle-b\langle a,x\rangle$. For rational singular $e$ and rational $b\perp e$ put $R=e\wedge b$. Then $R^3=0$ and

   $$
                        I+tR+t^2R^2/2
   $$

   is an additive one-parameter group of isometries with determinant one. For rational $t$ it lies in $\Omega$. To see this, complete $e$ to a hyperbolic pair and add a multiple of $e$ to $b$ to make it perpendicular to the pair. Negation on that plane and the identity on its complement give a special isometry sending $R$ to $-R$. Its commutators with the additive group yield the whole group since $2$ is invertible. Interpolation in degree at most four gives stability under $\operatorname{ad}_R$.

   The set of directions giving this stability is a linear subspace closed under the matrix Lie bracket, by the Jacobi identity. Take a rational hyperbolic basis $e_i,f_i$ on the hyperbolic part, and an orthogonal basis on its orthogonal complement. The directions already include all basis wedges involving one hyperbolic vector, except $e_i\wedge f_i$. The wedges

   $$
         (e_i+e_j)\wedge(f_i-f_j),\qquad
         (e_i+f_j)\wedge(f_i-e_j)
   $$

   supply the differences and sums of the missing terms for $i\ne j$. The bracket of $e_i\wedge b$ with $f_i\wedge c$ supplies, up to sign, $b\wedge c$ for two distinct vectors in the orthogonal complement basis. Hence the whole orthogonal tangent space stabilizes $\mathcal M$ by brackets.

   Over the algebraic closure take an orthonormal basis and write $J_{ij}=E_{ij}-E_{ji}$. On the basis $J_{ab}$ for $a<b$, the map $-\operatorname{ad}_{J_{ij}}^2$ projects onto the coordinates with exactly one of $a,b$ in $\{i,j\}$. This follows by multiplying the matrix units. These projections distinguish any two distinct pairs by taking one index in their symmetric difference and one outside their union. Products of the projections and their complements can thus isolate one nonzero coordinate of $A$. From one $J_{ab}$ all follow by bracketing, since $\operatorname{ad}_{J_{ij}}(J_{jk})=J_{ik}$ for distinct indices.

In every case the orbit spans the whole space. Successive word spans under the inner generators stabilize within $n^2$ steps. Scalars in the natural cover do not affect conjugation. $\blacksquare$

---

<a id="24_flags/2_classical::lem::substitution"></a>`lem::substitution` << [def::directions](#24_flags/2_classical::def::directions)

**Lemma (Substitution by a curve).**
Suppose $\mathcal C(t)\in\mathcal G$ and $\mathcal C(t)^{-1}$ are polynomial in $t$ of degree at most $2n$, with $\mathcal C(0)=I$ and $\mathcal C'(0)\ne0$. There are at most $n^2$ conjugators $g_j$ of inner letter length at most $n^2$ such that

$$
           B(t_1,\ldots,t_a)=\prod_{j=1}^a g_j \mathcal C(t_j)g_j^{-1}
$$

has the following property. If a polynomial of degree at most $D$ in the entries of a tuple of elements of $\mathcal G$ and their inverses is nonzero somewhere on that tuple space, then upon substituting independent copies of $B$ it remains a nonzero polynomial of degree at most $2nD$ in each parameter.

**Proof.**

1. **Local coordinates.** Choose conjugators by [span](#24_flags/2_classical::lem::span) so that the derivatives at zero form a basis of $\mathfrak g$. For $\mathrm{SL}_n$ take all entries except the bottom right one as coordinates near $I$, solving the determinant equation for the last entry when its cofactor is nonzero. For the groups preserving a bilinear form use

   $$
           Z=(g-I)(g+I)^{-1},\qquad g=(I+Z)(I-Z)^{-1}.
   $$

   These are inverse rational maps on the indicated sets of invertibility. The adjoint of $Z$ is $-Z$, and conversely such a $Z$ gives an isometry of determinant one since $\det(I+Z)=\det(I-Z)$. The linear term of the coordinate change at $I$ is division by two on the tangent space. Thus in either chart the map $B$, centered at $I$, has an invertible linear term. Its formal power series inverse is obtained one homogeneous term at a time by solving with that linear term.

   If the substituted polynomial vanished identically, the formal inverse in each variable group would make the rational expression in chart coordinates identically zero as a series at the identity. Its denominators have nonzero constant terms, so its numerator would be the zero polynomial. Hence the original function would vanish at every tuple in the charts.

2. **Paths from the identity.** For completeness each group element is joined to $I$ by a rational matrix function of one parameter, defined at $0,1$, with the prescribed values at these parameters. For $\mathrm{SL}_n$ write it as a product of elementary shears and multiply each shear parameter by the variable. Row elimination gives this factorization, since in two coordinates

   $$
          (I+a E_{12})(I-a^{-1}E_{21})(I+a E_{12})
                       =\begin{pmatrix}0&a\\-a^{-1}&0\end{pmatrix}
   $$

   and products of these matrices give reciprocal diagonal scalings.

   In the symplectic case use transvections $I+tR_u$. If two nonzero vectors $v,w$ pair nontrivially, a transvection in direction $w-v$ sends $v$ to $w$. Otherwise use an intermediate vector pairing nontrivially with both, available over the infinite field. After a first vector $e$ has been fixed, two possible partners with $\langle e,v\rangle=\langle e,w\rangle=1$ can be matched by the same construction in this affine hyperplane. Both forbidden pairing conditions cut out proper affine hyperplanes, and the directions of the transvections now lie in $e^\perp$. Induction on the orthogonal complement of the pair gives the factorization.

   In the special orthogonal case match consecutive vectors of an orthonormal basis by reflections. For $v,w$ of the same nonzero norm, at least one of $v-w,v+w$ is nonsingular. Its reflection sends $v$ to $w$ or $-w$, and in the latter case reflection in $w$ finishes. Continuing in the perpendicular gives an even number of reflections by determinant one. In each consecutive pair of reflections in directions $a,b$, replace $b$ by $(1-t)a+t b$. The reflection is rational in the direction with only the norm in the denominator, and each pair is the identity at zero.

   Along such paths to an arbitrary tuple, the charts are valid except for finitely many parameter values because they are valid at zero. The rational function must vanish identically along the paths, hence at one as well, a contradiction. Finally each parameter occurs in just one factor of $B$ and just one factor of its inverse, giving the degree bound. $\blacksquare$

---

<a id="24_flags/2_classical::lem::unipotent_words"></a>`lem::unipotent_words` << [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round), [def::directions](#24_flags/2_classical::def::directions)

**Lemma (A word or a commutator with unipotent powers).**
In one round take $p>X^{10}$ and an index $i$ with $\pi_i(y)\ne1$. Suppose one of the following holds.

- There is $x\in P$ with $\ell(x)\le X^{2000}L_0$ such that $\pi_i(x)$ is a nonidentity $p$-element.
- There are $s,b\in P$ with lengths at most $X^{2000}L_0$ and a $p$-element $u\in T_i$ such that

  $$
      \pi_i([s^j,b])=[u^j,\pi_i(b)]\quad(j\in\mathbb Z),
           \qquad [u,\pi_i(b)]\ne1 .
  $$

Then some $v\in\mathcal W(y)$ satisfies $\ell(v)+1\le X^{2200}L_0$.

**Proof.**

1. **A polynomial curve.** Write $n=n_i$. In the first case put $u=\pi_i(x)$. Choose a unipotent lift $I+N$ of $u$ in the natural cover by taking the $p$-part of any lift. Set

   $$
                   F(t)=\sum_{j=0}^{n-1}\binom{t}{j}N^j .
   $$

   This is a polynomial matrix of determinant one and gives the integer powers of $I+N$ on the prime field. Its inverse is $F(-t)$ and in the symplectic and orthogonal cases it preserves the form, by interpolation in degree at most $2(n-1)<p$. In the first case take $\mathcal C=F$. In the second case lift $\pi_i(b)$ to $B_0$ in the natural cover and use

   $$
                     \mathcal C(t)=F(t)B_0 F(-t)B_0^{-1}.
   $$

   The derivative of $F$ at zero is $\log(I+N)$, given by the finite sum $\sum_{j=1}^{n-1}(-1)^{j-1}N^j/j$. This matrix is nonzero. In the second case the derivative of $\mathcal C$ is its difference from its conjugate by $B_0$. If the difference vanished, $B_0$ would commute with $I+N$ by the inverse truncated exponential, contradicting the commutator hypothesis. The two finite series are inverse by the usual polynomial identities modulo degree $n$ with denominators prime to $p$. Hence [substitution](#24_flags/2_classical::lem::substitution) applies.

2. **A nonzero word.** Choose three products of conjugates of $y^{\pm1}$ which at the indicated coordinate give the three elementary matrices with positive signs in [elementary](#24_flags/2_classical::lem::elementary). Initially allow arbitrary inner conjugators there. Starting with these three words $a_0,b_0,c_0$, take

   $$
           a_{j+1}=[a_j,b_j],\qquad b_{j+1}=[b_j,c_j],
                                     \qquad c_{j+1}=[c_j,a_j].
   $$

   On the three-dimensional space each round again yields the edges of a directed triangle, with coefficients $\pm1$. This follows from $[I+sE_{ij},I+tE_{jk}]=I+stE_{ik}$ on three distinct indices and inversion when the order is reversed. Thus after $m$ rounds $a_m$ is nonscalar there.

3. **Finite specialization.** Treat the at most 24 initial conjugating positions as independent matrix variables in $\mathcal G$, using the same variable whenever a position recurs. Use a fixed lift of $\pi_i(y)$. A linear functional on matrices vanishing on scalars and nonzero at the exhibited $a_m$ gives a polynomial in the conjugators and their inverses of degree at most $D=16\cdot4^m$.

   Indeed the expanded word has at most $8\cdot4^m$ conjugated factors. By substitution we obtain a nonzero polynomial of degree at most $2nD<p$ in each parameter. Successive univariate interpolation supplies a nonzero value with all parameters integers between $0$ and $2nD$.

   Use the corresponding products of curve values in the coordinate. Every curve factor at an integer $j$ is realized projectively by $x^j$ or $[s^j,b]$. Lift the fixed conjugators of that curve by words in $\mathcal A_i$. Only the resulting conjugation action is needed, so scalar choices of lifts have no effect. There are at most $n^2$ factors per initial conjugator. Each costs at most

   $$
              2n^2 X^3 + 2(2nD+1)X^{2000}L_0
   $$

   in $\ell$. Since $D=X^{o(1)}$, the resulting $v=a_m$ lies in $P$ with $\pi_i(v)\ne1$ and $\ell(v)+1\le X^{2200}L_0$.

4. **The rank bound.** Finally take $F_j=\langle a_j,b_j,c_j\rangle$ for these actual words. We have $F_{j+1}\le F_j'$ and $e_{F_0}(M)\le24 r_M(y)$ on each layer, by bounding the three difference images by the sum of the individual ranks of their factors. Hence [rank_descent](1_data.md#24_flags/1_data::lem::rank_descent) gives $r_E(v)\le72\rho_E(y)$ simultaneously. $\blacksquare$
