---
namespace: 10_scales/3_soluble_depth
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../3_sections/1_setup.md
  - ../9_shifts/1_soluble.md
  - 1_parameters.md
---

# Derived length from a local volume bound

We work in sections of the original classical group. A small ball controls the number of generators in the first part of a derived series. To control the rest we use the natural linear cover, first for groups of prime power order and then for the common kernel of the actions on chief factors.

---

<a id="10_scales/3_soluble_depth::lem::prime_groups"></a>`lem::prime_groups`

**Lemma (Exponent modulo an abelian subgroup).**
Let $V$ be a finite $p$-group that is a section of $\operatorname{GL}_n(q)$, where $p$ is prime and $n\ge1$. There is an abelian normal subgroup $V_0$ of $V$ such that

$$
                 \exp(V/V_0)\mid p^{\lceil\log_p n\rceil}.
$$

**Proof.**

1. **Reduction to a linear group.**
   Take a subgroup mapping onto $V$. Its Sylow $p$-subgroup $U$ still maps onto $V$, since the index of its image divides the index of $U$ and is a power of $p$. An abelian normal subgroup of $U$ maps to one of $V$, and the exponent of the resulting quotient divides the corresponding exponent for $U$.

2. **In characteristic $p$.**
   The action of $U$ on the nonzero vectors has a fixed point since the size of this set is prime to $p$. Repeating the argument on successive quotients gives a basis in which every element is upper unitriangular. For $s=\lceil\log_p n\rceil$ and $T$ strictly upper triangular,

   $$
               (I+T)^{p^s}=I+T^{p^s}=I
   $$

   since $p^s\ge n$. Take $V_0=1$.

3. **In any other characteristic.**
   Extend scalars to an algebraic closure. We show by induction on dimension that every finite-dimensional representation of a finite $p$-group over this field has a basis in which the action is monomial. This means that every group element permutes the basis lines. This is immediate in dimension one. Averaging a projection onto an invariant subspace over the group gives an invariant complement, so in the reducible case the bases on two smaller summands suffice.

   In the irreducible case let $B$ be the image. An abelian image is simultaneously diagonalizable because the orders are prime to the characteristic. Otherwise $B/Z(B)$ is a nontrivial $p$-group, so its center is nontrivial by the class equation. Lift a nonidentity element of that center to $x\in B$. The group $C=\langle x,Z(B)\rangle$ is abelian and normal, since each conjugate of $x$ differs from it by an element of $Z(B)$.

   The simultaneous eigenspaces of $C$ are permuted by $B$, and there are at least two, since $x$ is not scalar. The permutation action is transitive by irreducibility. Choose one space $E$, and let $B_E$ be its stabilizer. The action of $B_E$ on $E$ is irreducible, since a proper nonzero invariant subspace would transport to a proper nonzero invariant direct sum in the original space.

   Apply induction to the action of $B_E$ and transport the basis by representatives $g_i$ with $g_iE$ running over the spaces. If $g$ sends $g_i E$ onto $g_j E$, then $g_j^{-1}gg_i\in B_E$ acts monomially on $E$. Thus the union of the transported bases has the required property.

   The kernel of the permutation action on the $n$ basis lines is diagonal and abelian. Every cycle of a $p$-element has length a power of $p$ at most $n$, hence dividing $p^{\lceil\log_p n\rceil}$. Taking the image of the diagonal kernel as $V_0$ proves the result. $\blacksquare$

---

<a id="10_scales/3_soluble_depth::lem::local_depth"></a>`lem::local_depth` << [10_scales/1_parameters::as::scales](1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Local derived length).**
Under the scale assumptions take $u\to\infty$ with $u\le W$, and put

$$
            Z=2^{\lceil u\rceil},\qquad K=\lceil\log_2(2P)\rceil .
$$

Assume $K\le Z$, which holds in particular when $\log K=o(u)$. Let $(V_t)$ be increasing balls in a section $Q$ of $G$, and fix $a\ge0$. Suppose

$$
                    h(V_{Z^{a+2010}})\le Z.
$$

Let $\pi:H\to J$ be a surjective homomorphism from $H\le Q$ to a soluble group $J$. If the elements of $\pi(H\cap V_{Z^a})$ generate $J$, then for all sufficiently large indices

$$
                     \operatorname{dl}J<\lceil1000u\rceil.
$$

**Proof.**

1. **Generators through a fixed depth.**
   Set $j_0=\lceil1000u\rceil$, $L=2Z$ and $B=J/J^{(j_0)}$. Use the composite map $\theta:H\to B$ to define balls $V'_t=\theta(H\cap V_t)$ in $B$. They satisfy the same volume bound. The symmetric set $T=V'_{Z^a}$ contains $1$ and generates $B$.

   Starting with $T$, we construct generating sets for $B^{(i)}$ in balls of radii

   $$
      t_0=Z^a,\qquad t_{i+1}=4t_i+2L Z^a,\qquad
      t_i=Z^a\left(4^i+\frac{2L}{3}(4^i-1)\right).
   $$

   At depth $i$, the pairwise commutators of the current generators normally generate $B^{(i+1)}$ in $B$. Indeed, their normal closure is contained in $B^{(i+1)}$, and the image of $B^{(i)}$ in the quotient by this closure is abelian. The commutators belong to $V'_{4t_i}$, and conjugating by words in $T$ of length at most $L$ gives elements of $V'_{t_{i+1}}$.

   To check that these conjugators suffice, note that $4^{j_0}\le4 Z^{2000}$. In particular

   $$
       L t_i=O(Z^{a+2002})\le Z^{a+2010}
                  \qquad (0\le i\le j_0).
   $$

   Hence $h(V'_{L t_i})\le Z<L\log 2$. Apply part 2 of [short_closure](../1_foundations/1_notation.md#1_foundations/1_notation::lem::short_closure) at each construction step using $L(4t_i+2LZ^a)=L t_{i+1}$. Part 1 of the same lemma then allows fewer than $L$ generators for each $B^{(i)}$. The conjugating alphabet remains the original $T$ throughout. Since $B^{(j_0)}=1$, this bounds the number of generators in every abelian factor $B^{(i)}/B^{(i+1)}$.

2. **Action on chief factors.**
   Intersect the derived series of $B$ with an arbitrary subgroup. The resulting factors embed in the corresponding abelian factors, so each is generated by at most $L$ elements. Indeed a subgroup of an abelian group generated by $L$ elements is a quotient of a subgroup of $\mathbb Z^L$, of rank at most $L$. Lifting generators through the series gives at most $L j_0\le Z^2$ generators for each subgroup and hence for each section of $B$.

   Choose a chief series $1=B_0<\cdots<B_k=B$, with each $B_i/B_{i-1}$ minimal nontrivial normal in $B/B_{i-1}$. Each factor is abelian by solubility and minimality, then elementary abelian by considering its subgroup killed by a prime dividing its order. Its dimension over the prime field is at most $Z^2$. Let $C$ be the common kernel of conjugation on these factors. The group $B/C$ embeds in the product of the soluble linear images. Consequently [linear_depth](../9_shifts/1_soluble.md#9_shifts/1_soluble::lem::linear_depth) gives

   $$
                 \operatorname{dl}(B/C)\le40\log_2(2Z^2).
   $$

   We have $[C,C\cap B_i]\le C\cap B_{i-1}$, so the intersection series is central and $C$ is nilpotent. Every proper subgroup $A<C$ is strictly contained in its normalizer in $C$. Indeed choose the first $i$ with $C\cap B_i$ not contained in $A$. Then $[A,C\cap B_i]\le C\cap B_{i-1}\le A$, so $C\cap B_i$ normalizes $A$.

   For a Sylow subgroup $V$ of $C$, the normalizer $N_C(V)$ is self-normalizing, because $V$ is its unique Sylow subgroup for that prime. Thus $N_C(V)=C$, and $C$ is the direct product of its Sylow subgroups.

3. **Size modulo an abelian subgroup.**
   Fix such a Sylow $p$-subgroup $V$. By taking inverse images through the successive quotient maps and the natural [classical](../1_foundations/3_classical.md#1_foundations/3_classical::def::classical) cover, $V$ is a section of a linear group of dimension $n$. By [prime_groups](#10_scales/3_soluble_depth::lem::prime_groups) and $n<P$ from [slack](1_parameters.md#10_scales/1_parameters::lem::slack), there is an abelian normal subgroup $V_0$ of $V$ such that $\exp(V/V_0)$ divides $p^K$.

   Intersect $B^{(i)}$ with $V$ and take images in $V/V_0$. The resulting series has at most $j_0$ abelian layers, each generated by at most $L$ elements by the argument in step 2. Each layer has exponent dividing $p^K$, so its order is at most $p^{KL}$. It follows that

   $$
                      \log_p |V/V_0|\le K L j_0.
   $$

4. **Converting the order to depth.**
   For $D=V/V_0$ put $\gamma_1=D$ and $\gamma_{i+1}=[\gamma_i,D]$. The class equation gives a nontrivial center in each nontrivial quotient of $D$. Factoring out successive centers therefore gives a central series of length at most $\log_p|D|$, so $\gamma_{1+K L j_0}=1$.

   We recall why $[\gamma_r,\gamma_s]\le\gamma_{r+s}$. Induct on $r$ for all $s\ge1$, starting with the definition for $r=1$. For $r>1$ work modulo $\gamma_{r+s}$.

   Take $x\in\gamma_{r-1}$, $b\in D$ and $y\in\gamma_s$. By induction, $yxy^{-1}=zx$ with $z\in\gamma_{r+s-1}$ central in the quotient. Also $yby^{-1}=wb$ with $w\in\gamma_{s+1}$, and $w$ commutes with $\gamma_{r-1}$ by induction. Hence

   $$
         y[x,b]y^{-1}=[zx,wb]=w[x,b]w^{-1}=[x,b].
   $$

   These commutators generate $\gamma_r$, completing the induction. In particular $D^{(i)}\le\gamma_{2^i}$. Adding the abelian kernel $V_0$ and taking the maximum over Sylow subgroups yields

   $$
        \operatorname{dl} C\le1+\left\lceil\log_2(1+K L j_0)\right\rceil.
   $$

   This also holds if $C=1$. As $K\le Z$ and $Lj_0\le Z^2$, we conclude that

   $$
       \operatorname{dl} B
       \le 40\log_2(2Z^2)+1+\lceil\log_2(1+Z^3)\rceil
       \le 42+83\lceil u\rceil<j_0
   $$

   for large $u$. Thus $J^{(j_0-1)}=J^{(j_0)}$. As $J$ is soluble this stable term is trivial, proving the claim. $\blacksquare$

---

<a id="10_scales/3_soluble_depth::cor::initial_depth"></a>`cor::initial_depth` << [10_scales/1_parameters::as::scales](1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Corollary (Initial derived length for a large ball).**
Under the scale assumptions let $(D_v)$ be increasing balls in a section $Q$ of $G$. Suppose

$$
       f=h(D_1)\ge b_*,
       \qquad h(D_v)\le f v^{1/\ell}
                   \quad (R^{1200}\le v\le U_*).
$$

For any $B\subseteq D_{R^{1170}}$ generating a soluble group $J$, we have

$$
                    \operatorname{dl}J\le10^4\log f
$$

for all sufficiently large indices.

**Proof.**

Put $p_0=\log f$. If $p_0\ge W/10$, use $h(J)\le X<Y$ from [slack](1_parameters.md#10_scales/1_parameters::lem::slack). Case 1 of [derived_words](../3_sections/1_setup.md#3_sections/1_setup::lem::derived_words) with order parameter $Y$ gives $\operatorname{dl}J\le4W\le40p_0$.

Suppose $p_0<W/10$ and set $u=4p_0$, $Z=2^{\lceil u\rceil}$. Then $u<W$. Since $p_0\ge\sqrt{j}\ell+\log\log 2$ and $j\to\infty$, we have $\ell=o(p_0)$. Thus $K=\lceil\log_2(2P)\rceil\le Z$ eventually, since $\log K\sim\ell$ by [slack](1_parameters.md#10_scales/1_parameters::lem::slack).

Apply the growth assumption at

$$
                 v=\max\{R^{1200},R^{1170}Z^{2010}\}.
$$

Indeed $\log v=O(j\ell+p_0)=O(W)$, so $v\le U_*$ eventually. As $j\le\sqrt{\log\ell}$, we obtain

$$
 \log h(D_v)\le p_0+\frac{\log v}{\ell}
      \le p_0+O(j+p_0/\ell)=p_0+o(p_0)
      <4p_0\log2\le\log Z .
$$

The balls $V_t=D_{R^{1170}t}$ therefore satisfy $h(V_{Z^{2010}})\le Z$ and contain $B$ at radius one. Apply [local_depth](#10_scales/3_soluble_depth::lem::local_depth) with $a=0$ and the identity map on $J$. It gives $\operatorname{dl}J<\lceil4000p_0\rceil\le10^4 p_0$. $\blacksquare$
