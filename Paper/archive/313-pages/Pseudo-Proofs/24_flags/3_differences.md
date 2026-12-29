---
namespace: 24_flags/3_differences
imports:
  - 1_data.md
---

# Repeated commutators on a nilpotent orbit

For $h$ in a group put $\partial_h z=[h,z]$. Its iterates are left actions on the previous value, so $\partial_h^2 z=[h,[h,z]]$. On an abelian subgroup normalized by $h$ the operation is the additive operator $h-1$ for conjugation. We construct a word realizing a multiple of a high difference, with exact control of its action on the original spaces.

---

<a id="24_flags/3_differences::def::orbit_word"></a>`def::orbit_word`

**Definition (A symmetric difference word).**
For elements $x,y$ write

$$
        S(x,y)=x^{-1}y^2x^{-1},\qquad
        T(x,y)=S(x,y)^8 S(x^2,y^2)^{-1}.
$$

Given $z,h$, set $W_0=z$ and $W_{j+1}=T(W_j,W_j^h)$. For every symmetric subadditive length $\ell$ we have

$$
       \ell(W_{j+1})\le40(\ell(W_j)+\ell(h)),\qquad
       \ell(W_j)\le50^j(\ell(z)+\ell(h)).
$$

Indeed each copy of $S(W_j,W_j^h)$ costs at most $4\ell(W_j)+4\ell(h)$ and the squared arguments cost at most twice this. The second estimate follows by summing the geometric series.

---

<a id="24_flags/3_differences::lem::exact_log"></a>`lem::exact_log` << [def::orbit_word](#24_flags/3_differences::def::orbit_word)

**Lemma (Exact logarithm for class at most three).**
Suppose a finite $p$-group of nilpotency class at most three acts on a space of dimension $a<p$ in characteristic $p>3$. On this representation one has

$$
                      \log T(x,y)=12(\log y-\log x)
$$

for any two group elements. The logarithm is the polynomial $\sum_{j=1}^{a-1}(-1)^{j-1}(x-I)^j/j$.

**Proof.**
The assertion is immediate in dimension zero. In positive dimension the matrices are simultaneously upper unitriangular after a change of basis. Indeed in a nontrivial image take a central element of order $p$. Its nonzero fixed space is invariant and proper. Applying induction there and on the quotient gives the assertion. Products of $a$ strictly upper triangular matrices vanish. Thus the usual single-variable exponential and logarithm polynomials truncated before degree $a$ are inverse by formal substitution.

Write $A=\log x$, $B=\log y$. All left-nested fourfold matrix Lie brackets of $A,B$ are zero, where the matrix bracket here means $[U,V]_{\rm Lie}=UV-VU$. To check this, take a fourfold group commutator on $\exp(t_i U_i)$ with $U_i\in\{A,B\}$. For all $t_i$ in the prime field these are integer powers, and the group commutator is the identity.

Its entries have total degree less than $a$, since each homogeneous term of degree $j$ contains $j$ strictly upper triangular factors. Thus the identity holds polynomially. The coefficient of $t_1t_2t_3t_4$ is the corresponding fourfold Lie bracket, by retaining the term linear in each new variable at each commutator. In particular triple Lie brackets commute with $A$ and $B$.

Set $C=[A,B]_{\rm Lie}$ and $F(t)=\exp(-tA)\exp(2tB)\exp(-tA)$. Writing $\operatorname{ad}_U(V)=[U,V]_{\rm Lie}$, direct differentiation gives

$$
 \begin{aligned}
     F'F^{-1}
      &=-A+\exp(-t\operatorname{ad}_A)(2B)
             +\exp(-t\operatorname{ad}_A)\exp(2t\operatorname{ad}_B)(-A)\\
      &=2(B-A)+t^2[2B-A,C]_{\rm Lie}.
 \end{aligned}
$$

The formula for conjugation by an exponential follows by multiplying the two exponential polynomials and using the binomial expansion of left multiplication minus right multiplication. Here all Lie terms after the double bracket vanish. In the first exponential term the linear and quadratic contributions are $-2tC$ and $t^2[A,C]_{\rm Lie}$. In the last term they are $2tC$ and $2t^2[B-A,C]_{\rm Lie}$.

The two coefficients in the final derivative commute. Hence

$$
      F(t)=\exp\big(2t(B-A)+t^3[2B-A,C]_{\rm Lie}/3\big).
$$

Both sides solve the same differential equation with initial value $I$ and degree less than $a$, so comparing successive coefficients proves the equality. The logarithms at $t=1,2$ commute. Eight times the first minus the second cancels the cubic term and gives the asserted logarithm. $\blacksquare$

---

<a id="24_flags/3_differences::lem::orbit_rank"></a>`lem::orbit_rank` << [def::orbit_word](#24_flags/3_differences::def::orbit_word), [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round)

**Lemma (Rank of the difference word).**
In one round let $p>X^{10}$ and take an initial subgroup $H_0$. For $h,z\in H_0$ put

$$
              U=\langle z^{h^i}:i\in\mathbb Z\rangle,\qquad l=4m.
$$

If $U$ has class at most three, then

$$
         r_E(W_l)\le2\sum_M e_{H_0}(M)\le4\rho_E(y)
                                          \quad\text{for every }E .
$$

For any homomorphism $\phi$ from $U$ to an abelian group one has $\phi(W_l)=12^l\phi(\partial_h^l z)$ in additive notation.

**Proof.**
The abelianization of $U$ carries conjugation by $h$. On it, $T(x,y)$ is $12(y-x)$, so the abelianization gives the identity before applying any $\phi$.

Write the finite nilpotent group $U$ as the direct product $U_p\times U_{p'}$ of its Sylow $p$-subgroup and all other Sylow subgroups together. Both are characteristic and normalized by $h$. On a given $E$ the average over $U_{p'}$ splits

$$
               E=E_{\rm fix}\oplus E_a,\qquad
               E_{\rm fix}=E^{U_{p'}},\qquad E_a=[U_{p'},E].
$$

This splitting respects the flag and gives the same decomposition $M=M_0\oplus M_a$ with $M_0=M^{U_{p'}}$ on each layer, since the averaging idempotent preserves every prefix. The summands $M_a$ and $(h-I)M_0$ lie in $[H_0,M]$ and have zero intersection. Thus

$$
            \dim E_a+\sum_M r_{M_0}(h)\le\sum_M e_{H_0}(M).
$$

On $E_{\rm fix}$ only the $p$-part of each word remains. Put $A=h\mid E_{\rm fix}$. By [exact_log](#24_flags/3_differences::lem::exact_log) and conjugation equivariance,

$$
       \log(W_l\mid E_{\rm fix})=12^l(\operatorname{Ad}_A-I)^l
                                      \log(z\mid E_{\rm fix}).
$$

The logarithm has the rank of the difference from the identity since the remaining polynomial factor has constant term one. For any matrix $Z$ the product $((\operatorname{Ad}_A-I)^l Z) A^l$ is the $l$-th power of left multiplication by $A-I$ minus right multiplication by $A-I$, applied to $Z$. These two multiplications commute. Grouping the terms with at least $m$ left factors and then the remaining terms with at least $m$ right factors gives total rank at most $2\operatorname{rank}((A-I)^m)$. By [rank_descent](1_data.md#24_flags/1_data::lem::rank_descent) this is at most $2\sum_M r_{M_0}(h)$. Adding $\dim E_a$ proves the result. $\blacksquare$

---

<a id="24_flags/3_differences::def::lifted_generators"></a>`def::lifted_generators` << [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round)

**Definition (Generators with specified lifts).**
In one round with $p>X^{10}$ and an initial $H_0$, take $M\le\pi(H_0)$ with a generating set and specified lifts in $H_0$ of length at most $X^{30}L_0$. We include inverses and the identity with their lifts. Relative length in $M$ is word length in this generating set. An expression in it always lifts by the specified letters. Equalities in $M$ need not give equalities of those expressions in $H_0$.

We also allow a homomorphism $\psi:M\to M_*$ onto a group satisfying

$$
         x\in\ker\psi,\qquad |x|_{\rm rel}\le X^{1000}
                                   \quad\Longrightarrow\quad x=1 .
$$

In particular the identity homomorphism is allowed.

---

<a id="24_flags/3_differences::lem::two_tests"></a>`lem::two_tests` << [def::lifted_generators](#24_flags/3_differences::def::lifted_generators), [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round)

**Lemma (Two tests on short orbits).**
Use the lifted generators and $\psi$ above. Let $h,z\in M$ have relative length at most $X^{400}$ and put $l=4m$. Either of the following conditions suffices for a $v\in\mathcal W(y)$ with $\ell(v)+1\le X^{5000}L_0$.

- The orbit of $\psi(z)$ under $\psi(h)$ consists of pairwise commuting elements, and $\partial_h^l z\ne1$ in $M$.
- There is $D\triangleleft M_*$ with $D'\le Z(D)$, generated by images of words of relative length at most $X^{400}$. We have $\psi(z)\in D$, and $\psi(\partial_h^l z)$ is nonidentity modulo $Z(D)$.

**Proof.**
Lift $h,z$ by their expressions to $\widetilde h,\widetilde z\in H_0$. The group $U$ generated by the full orbit of $\widetilde z$ under $\widetilde h$ is generated already by

$$
                  \widetilde z^{\widetilde h^i},
                     \qquad 0\le i\le \lceil4X\rceil+2 .
$$

Indeed, the first time adding the next conjugate does not enlarge the subgroup, conjugation by $\widetilde h$ stabilizes it by finiteness. Every strict enlargement doubles the order at least, and $\log|P|\le2X$.

In the first case the pair commutators of these generators vanish under $\psi\pi$, and in the second case the triple commutators do. The corresponding expressions projecting to $M$ have relative length at most $X^{405}$, so the kernel condition on $\psi$ gives the same identities in $M$. In particular $\pi(U)$ is abelian in the first case. The specified commutators of the lifts have length at most $X^{435}L_0$ and belong to $Z(P)$ by control. Hence $U$ modulo $U\cap Z(P)$ has class at most two. Indeed the pair commutators there commute with every generator. Thus $U$ has class at most three.

Let $A$ be $\pi(U)$ in the first case and $D/Z(D)$ in the second. Write $\phi:U\to A$ for the natural homomorphism given in the first case by $\pi$ and in the second by $\psi\pi$ followed by reduction. Put $\delta=\phi(\partial_{\widetilde h}^l\widetilde z)\ne0$. By [orbit_rank](#24_flags/3_differences::lem::orbit_rank), if $12^l\delta\ne0$, then $v=W_l$ has nonidentity projection and satisfies the rank bound.

Otherwise take the largest $j<l$ with $12^j\delta\ne0$ and set

$$
                     w=(\partial_{\widetilde h}^l\widetilde z)^{12^j}.
$$

In the first case $\pi(w)$ is nonidentity of order dividing $12$. In the second, $\psi\pi(w)$ is noncentral in $D$ and its twelfth power is central there. Choose a lift $a$ of one of the given generators of $D$ with $\psi\pi([w,a])\ne1$. This commutator in $D$ has twelfth power one by the class bound. The same holds for $\pi([w,a])$ by the short kernel condition on $\psi$.

All the expressions just used, including the twelfth powers, are of relative length at most $X^{410}$. Indeed the difference word costs at most $50^l$ times the sum of the initial lengths, and $w$ costs at most $3\cdot 2^l12^l X^{400}$. Their actual lifts have length at most $X^{440}L_0$. Apply [small_orders](1_data.md#24_flags/1_data::lem::small_orders) to $w$ in the first case or $[w,a]$ in the second. The required bound follows in every case. $\blacksquare$

---

<a id="24_flags/3_differences::lem::prime_coordinates"></a>`lem::prime_coordinates` << [def::lifted_generators](#24_flags/3_differences::def::lifted_generators), [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round)

**Lemma (A nonabelian nilpotent group with prime power images).**
Use the lifted generators. Suppose $M$ is nonabelian nilpotent and every nontrivial coordinate image of $M$ is a $q_i$-group for a prime $q_i\ne p$ that may depend on the coordinate. Then there is $v\in\mathcal W(y)$ with $\ell(v)+1\le X^{5000}L_0$.

**Proof.**
Choose the last nonidentity derived group $A=M^{(j+1)}$ and put $D=M^{(j)}$. There are generating sets of $A,D$ of relative length at most $X^{11}$ by [short_series](1_data.md#24_flags/1_data::lem::short_series). Choose noncommuting $h,k$ among the generators of $D$. Their conjugations on the abelian group $A$ commute since $D'=A$. If either of the operators $(h-1)^{4m}$ and $(k-1)^{4m}$ on $A$ is nonzero, test it on a generator of $A$ and apply [two_tests](#24_flags/3_differences::lem::two_tests) with $\psi$ the identity.

Otherwise choose $a,b\ge0$ with largest sum for which

$$
                        z=\partial_h^a\partial_k^b[h,k]\ne1 .
$$

The choice exists with $a,b<4m$ by commutation of the operators. Thus $z$ belongs to the center and derived group of $\langle h,k\rangle$. By [prime_groups](1_data.md#24_flags/1_data::lem::prime_groups) its order in each coordinate is prime to $p$ and at most $X^2$. It has relative length at most $10\cdot2^{8m}X^{11}<X^{13}$. Use its indicated lift in [small_orders](1_data.md#24_flags/1_data::lem::small_orders) to finish. $\blacksquare$
