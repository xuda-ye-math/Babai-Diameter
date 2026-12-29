---
namespace: 24_flags/5_corrections
imports:
  - 1_data.md
  - 3_differences.md
  - 4_actions.md
  - ../1_foundations/1_notation.md
---

# Simultaneous correction in the soluble case

The actions on the primary summands of an abelian group can involve many primes. The aim is to kill these actions by a word in the original soluble group while retaining its image on a different abelian section. We first establish a logarithm identity over finite scalar rings, with a condition on individual operators.

---

<a id="24_flags/5_corrections::lem::additive_quotient"></a>`lem::additive_quotient`

**Lemma (An additive description of the abelianization).**
Let $d\ge2$, let $q>4d^2$ be prime and let $V$ be a finite abelian $q$-group. Suppose $G$ is a $q$-subgroup of $\operatorname{Aut}(V)$ with $(g-I)^d=0$ for all $g\in G$. For $F\le G$ put

$$
        \log x=\sum_{j=1}^{d-1}\frac{(-1)^{j-1}}j(x-I)^j,\qquad
        L_F=\langle\log x:x\in F\rangle_{\rm add}
                                      \ \subseteq\operatorname{End}(V).
$$

Then $\log F=L_F$ and the map $x\mapsto\log x$ induces an isomorphism $F/F'\to L_F/L_{F'}$ equivariant under every automorphism of $V$ normalizing $F$.

**Proof.**

1. **Polynomial identities.** For $V=0$ both groups in the assertion are trivial. Otherwise use scalars in $\mathbb Z/q^s\mathbb Z$ for $q^s=\exp V$. The exponential through degree $d-1$ and the displayed logarithm are inverse on the individual nilpotent differences, by composition in one variable modulo its $d$-th power.

   All additive subgroups of the endomorphism ring are also scalar submodules. For polynomials in central variables of degree less than $q$ in each variable, membership of all evaluations in such a submodule implies membership of every coefficient. In each variable one can invert the Vandermonde matrix on the integers from zero through the degree, since the differences are units.

   Let $x,y\in F$, $A=\log x$, $B=\log y$. Integer powers $x^t,y^u$ are the truncated exponentials of $tA,uB$. The polynomial $\log([x^t,y^u])$ has degree at most $2(d-1)^2$ in each parameter. Its integer values lie in $L_{F'}$. The coefficient of $tu$ is $AB-BA$, so bilinearity gives

   $$
                     [L_F,L_F]_{\rm Lie}\subseteq L_{F'} .
   $$

2. **Logarithmic derivative.** Put $g(t)=x\exp(tB)$ and $C(t)=\log g(t)$ using the same truncated polynomials. The polynomial $(g(t)-I)^d$ vanishes at every integer and has degree at most $d(d-1)<q$. It vanishes identically by interpolation. Thus $C(t)^d=0$ and $\exp C(t)=g(t)$ as polynomial identities, by substitution into the one-variable identities. Also $C(t)$ has degree at most $(d-1)^2$ with coefficients in $L_F$.

   Write $\operatorname{ad}_C(Z)=CZ-ZC$. With $C=C(t)$ the derivative is

   $$
              g'(t)g(t)^{-1}
                =\sum_{j=0}^{2d-2}
                     \frac{\operatorname{ad}_C^j(C')}{(j+1)!}.
   $$

   Indeed one may add the derivatives of the zero terms $C^l/l!$ for $d\le l\le2d-1$ before multiplying by $\exp(-C)$. Only $C^i C' C^j$ with $i,j<d$ need be considered. Their coefficients are

   $$
          \sum_{u=0}^j\frac{(-1)^{j-u}}{(i+u+1)!(j-u)!}
             =\frac{(-1)^j}{(i+j+1)!}\binom{i+j}{j},
   $$

   by the alternating partial sum of binomial coefficients. These are precisely the coefficients on the right.

3. **Reduction modulo the derived subgroup.** Modulo $L_{F'}$ coefficient by coefficient, the derivative expression is $C'$. On the other hand $g'g^{-1}=xBx^{-1}=\exp(\operatorname{ad}_A)B\equiv B$ modulo $L_{F'}$, expanding by left and right multiplication through degree $2d-2$. All positive degrees of $C$ are less than $q$, so this derivative comparison gives $C(1)-C(0)\equiv B$. Hence

   $$
                       \log(xy)\equiv\log x+\log y\pmod {L_{F'}} .
   $$

   The induced map $F/F'\to L_F/L_{F'}$ is surjective by additive generation. Induct on $|F|$. The trivial group starts the induction. For nontrivial $F$, its derived group is proper because $F$ is a $q$-group. Thus $|L_{F'}|=|F'|$ by induction, and surjectivity implies $|L_F|\le|F|$. The reverse inequality follows by injectivity of the logarithm. We have equality, both conclusions follow, and equivariance follows from the polynomial formula. $\blacksquare$

---

<a id="24_flags/5_corrections::lem::large_primes"></a>`lem::large_primes` << [24_flags/4_actions::def::actions](4_actions.md#24_flags/4_actions::def::actions), [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round)

**Lemma (Differences on the larger primary components).**
Use the abelian actions and suppose no $v\in\mathcal W(y)$ has $\ell(v)+1\le X^{5000} L_0$. For $q>4d^2$ every $g\in G_q$ satisfies $(g-I)^d=0$. If $h_0,z_0\in M$ and

$$
           U=\langle z_0^{h_0^i}:i\in\mathbb Z\rangle ,
$$

then for $j\ge0$ and $l\ge2dj$ one has

$$
             \theta_q(\partial_{h_0}^l z_0)\in\theta_q(U)^{(j)} .
$$

**Proof.**
By [action_tests](4_actions.md#24_flags/4_actions::lem::action_tests), $G_q$ is a $q$-group. By [short_series](1_data.md#24_flags/1_data::lem::short_series), each element is an ordered product $\prod_i s_i^{t_i}$ with at most $4X$ factors, the $s_i$ given by words of relative length at most $X^{11}$ in $M$. We know $(s_i-I)^d=0$ from the short tests. Substitute

$$
             s_i^{t_i}=\sum_{j<d}\binom{t_i}{j}(s_i-I)^j
$$

into $(\prod_i s_i^{t_i}-I)^d$. Its degree in each parameter is at most $d(d-1)$. For integers between zero and this degree the relative length is at most $4X d^2 X^{11}<X^{25}$, so the polynomial vanishes on this grid by the same tests. By interpolation over the scalar ring as in [additive_quotient](#24_flags/5_corrections::lem::additive_quotient), it vanishes identically.

On $\operatorname{End}(V_q)$ conjugation by $A=\theta_q(h_0)$ satisfies $(\operatorname{Ad}_A-I)^{2d}=0$. After right multiplication by $A^{2d}$ the operator expands using left and right multiplication by $A-I$, and each term contains at least $d$ on one side. The preceding lemma applied to each derived subgroup of $\theta_q(U)$ thus shows that $2d$ consecutive differences by $A$ send it into the next derived group. Conjugation by $A$ preserves all of them. This proves the assertion. $\blacksquare$

---

<a id="24_flags/5_corrections::lem::small_primes"></a>`lem::small_primes` << [24_flags/4_actions::def::actions](4_actions.md#24_flags/4_actions::def::actions), [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round)

**Lemma (Differences on the smaller primary components).**
Use the abelian actions and suppose no $v\in\mathcal W(y)$ has $\ell(v)+1\le X^{5000}L_0$. Let $\xi$ be a prime, $h,z\in M$ and $|h|_{\rm rel}\le X^4$. For any prime $q$ set $d_q$ equal to the largest power of $q$ not exceeding $X^2$. Put

$$
 \begin{gathered}
       Q_*=4d^2,\qquad
       a=\prod_{\substack{q\le Q_*\\ q\ {\rm prime},\ q\ne\xi}}
                       q^{\lceil\log_q d\rceil+2},\qquad
       e=\begin{cases} d_\xi^2 & \xi\le Q_*,\\1 & \xi>Q_*,\end{cases}\\
                         h_0=h^a,\qquad z_0=z^e.
 \end{gathered}
$$

Then $\xi\nmid a$, $\log a=O(d^2\log(2d))=o(K)$, $e\le X^4$, and for all primes $q\le Q_*$,

$$
                  \theta_q(\partial_{h_0}^l z_0)=1
                              \qquad(l\ge\lceil4K\rceil+10).
$$

**Proof.**
The bounds on $a,e$ follow by counting at most $4d^2$ prime factors before taking powers. Every factor in $a$ contributes $O(\log(2d))$ to its logarithm. If $q=\xi$ is among the indicated primes, $\theta_q(z_0)=1$ by [action_tests](4_actions.md#24_flags/4_actions::lem::action_tests). Here $q<p$ since $p>X^{10}$.

Fix another $q\le Q_*$. Write $\theta_q(h_0)=I+N$. By the short test $(\theta_q(h)-I)^d=0$ and the binomial theorem,

$$
                              NV_q\subseteq q^2 V_q .
$$

Indeed, putting $b=\lceil\log_q d\rceil+2$, we have $q^b\mid a$ and $v_q\binom{q^b}{i}\ge b-v_q(i)\ge2$ for $1\le i<d$. The valuation bound follows by extracting the factor $q^b/i$. Raising to a further integer power preserves the inclusion.

Write $d_q^2=q^j$. The exponent bound on $G_q$ gives $(I+N)^{q^j}=I$. In its expansion the terms with $i\ge2$ satisfy

$$
    \binom{q^j}{i}N^iV_q\subseteq q^{j+1} NV_q
             \qquad(2\le i\le q^j),
$$

because $N^iV_q\subseteq q^{2(i-1)}NV_q$ and $2(i-1)-v_q(i)\ge1$. Thus $q^jNV_q\subseteq q^{j+1}NV_q$, which forces $q^jNV_q=0$ by iteration. The invariant subgroup $T=\sum_{g\in G_q}gNV_q$ satisfies $q^jT=0$ and $T\subseteq q^2 V_q$.

For $A=I+N$ and $g\in G_q$,

$$
        [A,g]-I=(N(g-I)-(g-I)N)A^{-1}g^{-1}.
$$

The first difference therefore has its difference image in $T$. If $(g-I)V_q\subseteq q^u T$ for $u\ge0$, the new image lies in $q^{u+2}T$ since $NT\subseteq q^2 NV_q$ and $NV_q\subseteq q^2V_q$. After $l$ differences the image lies in $q^{2(l-1)}T$. Since $j\le4K/\log 2$, the stated $l$ suffices. $\blacksquare$

---

<a id="24_flags/5_corrections::lem::isolate"></a>`lem::isolate` << [24_flags/4_actions::def::actions](4_actions.md#24_flags/4_actions::def::actions), [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round)

**Lemma (Simultaneous correction).**
Use the abelian actions, again supposing no $v\in\mathcal W(y)$ has $\ell(v)+1\le X^{5000}L_0$. Put

$$
                    k=\lceil4K/m\rceil+1 .
$$

Let $U\le M$ have generators of relative length at most $X^{20}$. For $v_0\in U$ assume $\theta_q(v_0)=1$ if $q\le 4d^2$, and $\theta_q(v_0)\in\theta_q(U)^{(k)}$ otherwise. There exists $c_0\in U'$ with

$$
            |c_0|_{\rm rel}\le X^{65},\qquad \theta(v_0 c_0)=1 .
$$

**Proof.**

1. **Removing unwanted primes.** Write $S$ for the indicated generators. By [action_tests](4_actions.md#24_flags/4_actions::lem::action_tests) the $k$-th derived subgroup of $G_r$ is trivial for $r>\exp m$. This holds also for $r=p$ by the triviality of $V_p$. Fix one prime $4d^2<q\le\exp m$ with $G_q\ne1$.

   Use a full binary tree of depth $k$. Assign one distinct leaf to each prime $r\le\exp m$ other than $q$ for which $G_r\ne1$. There are enough leaves since $2^k\ge\exp m$ by $m\le\lceil K^{1/3}\rceil$. At a leaf assigned to $r$ take the set

   $$
                       S_r=\{s^{d_r^2}:s\in S\},
   $$

   where $d_r$ is the largest power of $r$ at most $X^2$. At other leaves take $S$. Every leaf generates $\theta_q(U)$ after applying $\theta_q$, since $d_r^2$ is prime to $q$. An assigned leaf has trivial action on $V_r$ by the exponent bound.

2. **Generating the derived image.** At each parent take all commutators between the two child sets and conjugate them by all $S$-words of length at most $\lceil2X\rceil$. Include inverses and the identity. At height $j$ above the leaves the set lies in $U^{(j)}$. Its $\theta_q$-image generates $\theta_q(U)^{(j)}$, and every prime assigned to a leaf below has trivial action there.

   For the generation assertion, if both child images generate $F=\theta_q(U)^{(j-1)}$, the normal closure of the cross commutators in $\theta_q(U)$ is $F'$. Indeed it is contained in $F'$ by normality, and in the quotient both generating sets commute elementwise with each other, so $F$ has abelian image. The indicated conjugating length suffices by [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation). For a prime already killed on one side, taking these commutators preserves triviality of that action.

   Thus the root set lies in $U^{(k)}$, maps onto generators of $\theta_q(U)^{(k)}$ and acts trivially on all $V_r$ with $r\ne q$. The larger primes are covered by derived length. The leaf lengths are at most $X^{24}$. At a parent the length bound becomes at most four times the previous bound plus $2\lceil2X\rceil X^{20}$. Therefore each root element has relative length at most

   $$
                       4^k(X^{24}+O(X^{21}))<X^{35}.
   $$

3. **Length of lifts.** Since $\theta_q(U)^{(k)}$ is soluble of exponent at most $X^4$, [short_series](1_data.md#24_flags/1_data::lem::short_series) gives $\theta_q(v_0)^{-1}$ as a word of length at most $4X\cdot X^{11}\cdot X^4$ in the root images. Lift that expression to $U^{(k)}$ with relative length at most $X^{60}$. Each active prime divides $|M|$, so at most $\log_2|M|\le2X$ such corrections are needed. The product lies in $U'$ and gives the claimed simultaneous action. $\blacksquare$

---

<a id="24_flags/5_corrections::prop::soluble"></a>`prop::soluble` << [24_flags/3_differences::def::lifted_generators](3_differences.md#24_flags/3_differences::def::lifted_generators), [24_flags/1_data::def::round](1_data.md#24_flags/1_data::def::round)

**Proposition (A soluble nonnilpotent image).**
In one round with $p>X^{10}$ take an initial $H_0$ and a subgroup $M\le\pi(H_0)$ with specified lifts of its generators as above. If $M$ is soluble and nonnilpotent, then there exists $v\in\mathcal W(y)$ with $\ell(v)+1\le X^{5000}L_0$.

**Proof.**

1. **An abelian section.** Suppose no such $v$ exists. Use the abelian groups $V$ and actions $\theta$ of [actions](4_actions.md#24_flags/4_actions::def::actions). All tests of [action_tests](4_actions.md#24_flags/4_actions::lem::action_tests) hold, including the short kernel condition on $\psi$.

   Apply [long_difference](4_actions.md#24_flags/4_actions::lem::long_difference) in the original $M$ to get $A,B,r,\xi,h$. Choose $a,e$ as in [small_primes](#24_flags/5_corrections::lem::small_primes). We have $\xi\nmid a$ and $r\nmid e$ since $r\ne\xi$. We may therefore choose $z\in A$ as in the persistent difference lemma. For $h_0=h^a$ and $z_0=z^e$ both relative lengths are at most $X^{17}$, and

   $$
                        \overline{\partial_{h_0}^j z_0}
                            =(h^a-1)^j(e\bar z)\ne0
                                            \quad(j\ge0)
   $$

   in $B$. The group $U=\langle z_0^{h_0^i}:i\in\mathbb Z\rangle$ lies in $A$ by normality. Taking powers from $0$ to $\lceil2X\rceil+2$ suffices to generate $U$, since equality of two successive generated subgroups gives stability under $h_0$ and all strict enlargements double the order at least. This yields generators of relative length at most $X^{20}$.

2. **Correcting the difference.** Set $k=\lceil4K/m\rceil+1$, $l=2dk+\lceil4K\rceil+10$ and $v_0=\partial_{h_0}^l z_0\in U$. Then

   $$
                      l\le110K,\qquad
              |v_0|_{\rm rel}\le 3\cdot2^l X^{17}<X^{100}.
   $$

   By [small_primes](#24_flags/5_corrections::lem::small_primes) and [large_primes](#24_flags/5_corrections::lem::large_primes) we can apply [isolate](#24_flags/5_corrections::lem::isolate) to $v_0$. Thus $\theta(v_0c_0)=1$ for some $c_0\in U'$ of relative length at most $X^{65}$. As $U'\le A'$, this correction has zero image in $B$.

3. **Central action.** An automorphism $\alpha$ of $D$ acting trivially on $D/D'$ and $D'$ gives an element of the additive group

   $$
          \operatorname{Hom}(D/D',D'),\qquad bD'\mapsto\alpha(b)b^{-1}.
   $$

   Indeed the values are central in $D$, and changing the representative by an element of $D'$ does not change a value. This correspondence is injective, respects products by addition since $D'$ is fixed, and intertwines the conjugation action of $M$. It applies to conjugation by $\psi(v_0 c_0)$.

   The difference from the identity of the action of $h_0$ on this Hom group has zero $12m$-th power. To see this, let $L$ be composition on the left by its action on $D'$ and $R$ composition on the right by its action on $D/D'$. They commute, and conjugation acts by $L R^{-1}$. By the short tests, $(L-I)^{4m}=(R-I)^{8m}=0$. Expand $(L-R)^{12m}$ to obtain the claim. Hence

   $$
              z_*=\partial_{h_0}^{12m}(v_0 c_0),\qquad
              \psi(z_*)\in C=C_{M_*}(D),\qquad |z_*|_{\rm rel}<X^{150}.
   $$

4. **A nontrivial image.** By [central_test](4_actions.md#24_flags/4_actions::lem::central_test), $\psi(z_*)\in Z(C)$. Since $C$ is normal in $M_*$, the $\psi(h_0)$-orbit lies in this abelian group. On the other hand, in $B$ we have

   $$
            \overline{\partial_{h_0}^{4m} z_*}
                   =(h^a-1)^{l+16m}(e\bar z)\ne0.
   $$

   This is nontriviality in a section of $M$ itself. The first case of [two_tests](3_differences.md#24_flags/3_differences::lem::two_tests) now gives the excluded $v$, a contradiction. $\blacksquare$
