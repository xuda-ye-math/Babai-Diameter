---
namespace: 17_shifts/4_cyclotomic
imports:
  - 2_fourier.md
  - 3_frequencies.md
---

# Integral projections and a short factorial difference

The projection below extracts the last nonzero power in selected Jordan blocks. Its coefficients may be large. What matters for evaluation on a bounded sequence is the single integer multiplying that power.

---

<a id="17_shifts/4_cyclotomic::lem::integral_projection"></a>`lem::integral_projection` << [17_shifts/3_frequencies::def::cyclotomic](3_frequencies.md#17_shifts/3_frequencies::def::cyclotomic)

**Lemma (An integral projection at primitive roots).**
Let $D\ge2$ be an integer, $1\le n\le2D^2$ and $1\le h\le D$. Take nonnegative integers $k_a$ for $1\le a\le2D^2$, $a\ne n$, with $a k_a\le nh$. There are a positive integer $c\le D^{30h}$ and an integer polynomial $P$ of degree at most $10D^6$ such that

$$
 \begin{aligned}
  &\Phi_n(T)^{h-1}\prod_{a\ne n}\Phi_a(T)^{k_a}\mid P(T),\\
  &P(T)\equiv c(T-\zeta)^{h-1}\pmod{(T-\zeta)^h}
                     \quad(\zeta\text{ primitive of order }n).
 \end{aligned}
$$

**Proof.**

1. **The derivative factor.**
   Fix a primitive $\zeta$ of order $n$. We find a common integer multiple of the product

   $$
                    \Phi_n'(\zeta)^{h-1}
                    \prod_{a\ne n}\Phi_a(\zeta)^{k_a}
   $$

   in the ring $\mathbb Z[\zeta]$. The derivative divides $n$ in this ring by differentiating $T^n-1=\prod_{a\mid n}\Phi_a(T)$ at $\zeta$.

2. **Larger orders.**
   If $a=np^j$ with $p$ prime and $j\ge1$, then $\Phi_a(\zeta)$ divides $p$. Indeed $\Phi_a(T)$ divides the quotient of $T^{np^j}-1$ by $T^{np^{j-1}}-1$, which has value $p$ at $\zeta$. Here $k_a\le h/p^j$. For $J=2D^2$, the total logarithm of the corresponding integer multiples is at most

   $$
       h\sum_{p^j\le J}\frac{\log p}{p^j}
          \le\frac{2h}{J}\log(J!)\le 2h\log J ,
   $$

   using the factorial valuations and $\lfloor J/p^j\rfloor\ge J/(2p^j)$.

3. **Smaller orders.**
   If $n=ap^j$, then $\Phi_a(\zeta)$ divides $1-\xi$ with $\xi=\zeta^a$ of order $p^j$. The power $(1-\xi)^{\varphi(p^j)}$ divides the product of $1-\xi^i$ over the invertible residues $i$ modulo $p^j$, since $1-\xi$ divides each term. This product is $\Phi_{p^j}(1)=p$. As $k_a\le p^j h\le2h\varphi(p^j)$, we may take $p^{2h}$ for this factor. These logarithms sum to at most $2h\log n$.

4. **All other orders.**
   Each remaining $\Phi_a(\zeta)$ is a unit. Otherwise take a maximal ideal containing it. The residue field has prime characteristic, since multiplication by the nonzero element $\Phi_a(\zeta)$ on the finite rank free abelian group $\mathbb Z[\zeta]$ has nonzero determinant, which belongs to the ideal by the adjugate identity. In characteristic $p$, a common root of $\Phi_n$ and $\Phi_a$ forces equality of the prime-to-$p$ parts by [root_facts](3_frequencies.md#17_shifts/3_frequencies::lem::root_facts). This puts $a$ in one of the two cases already treated.

5. **Constructing the polynomial.**
   Combining the multiples gives $c$ with $\log c\le 3h\log n+2h\log J\le30h\log D$. Represent the quotient of $c$ by the displayed product as $Q(\zeta)$ with $Q\in\mathbb Z[T]$ of degree less than $\varphi(n)$, by monic division. Then

   $$
                 P(T)=Q(T)\Phi_n(T)^{h-1}
                                 \prod_{a\ne n}\Phi_a(T)^{k_a}
   $$

   has the required congruence, at every primitive root by conjugacy from [root_facts](3_frequencies.md#17_shifts/3_frequencies::lem::root_facts). Its degree is at most $2D^2 nh+2D^2\le10D^6$. $\blacksquare$

---

<a id="17_shifts/4_cyclotomic::lem::peak_estimate"></a>`lem::peak_estimate`

**Lemma (Evaluation on a bounded sequence).**
Let $2\le D\le X^{1/1000}$, with $X$ sufficiently large. Let a complex matrix $A$ have at most $D$ distinct eigenvalues, all roots of unity of orders at most $2D^2$, and Jordan sizes at most $D$.

Choose $n,h$ as in [integral_projection](#17_shifts/4_cyclotomic::lem::integral_projection), and suppose the block sizes at order $n$ are at most $h$. Let a polynomial $P$ vanish on all generalized eigenspaces of other orders when applied to $A$, and have the congruences of that lemma at order $n$ with $1\le c\le D^{30h}$. If a row $v$ and column $w$ satisfy $|vA^iw|\le\delta$ for integers $0\le i\le X^6$, then

$$
   |vP(A)w|\le3Dc(h-1)!\delta X^{-5(h-1)}
       \le
        \begin{cases}
           D^{34}\delta & h=1,\\
           X^{-4(h-1)}\delta & h\ge2 .
        \end{cases}
$$

**Proof.**

1. **The leading coefficient.**
   On the generalized eigenspace of $\zeta$, expand $(\zeta I+(A-\zeta I))^i$ by the binomial theorem. Its contribution to $vA^iw$ is $\zeta^i P_\zeta(i)$, where the polynomial degree is less than the largest block size there. Write $w_\zeta$ for the component of $w$ in this space. At order $n$ the coefficient of degree $h-1$ gives

   $$
            v(A-\zeta I)^{h-1}w_\zeta
               =\zeta^{h-1}(h-1)![t^{h-1}]P_\zeta(t).
   $$

2. **Summing the retained terms.**
   Apply [coefficient_bound](3_frequencies.md#17_shifts/3_frequencies::lem::coefficient_bound) and sum over the at most $D$ retained eigenvalues. The last estimates use $(h-1)!\le D^{h-1}$ and $D\le X^{1/1000}$. $\blacksquare$

---

<a id="17_shifts/4_cyclotomic::lem::joint_projection"></a>`lem::joint_projection`

**Lemma (Projection for a commuting family).**
Take the commuting family and eigencharacters of [joint_witness](3_frequencies.md#17_shifts/3_frequencies::lem::joint_witness) with integer $D$. Suppose also that each word of length at most $X^5$ has at most $D$ distinct eigenvalues.

Choose a character $\chi$ maximizing $nh$, with $n$ its order and $h$ its joint nilpotence length. Use the word $b$ there for this character and let $A$ be its matrix. There is an integral polynomial $P$ of degree at most $10D^6$ as in [peak_estimate](#17_shifts/4_cyclotomic::lem::peak_estimate) for $A,n,h$. The image of $P(A)$ has nonzero projection on the chosen space, is a sum of ordinary eigenlines for the joint action, and all the characters on it have order $n$.

**Proof.**

1. **Admissible block sizes.**
   For each order $a$ occurring for $A$ let $k_a$ be the largest Jordan size at that order, taking zero for missing orders. Each eigenvalue of order $a$ comes from a character of order divisible by $a$, whose joint nilpotence length is at least the corresponding block size. Thus $a k_a\le nh$ and $k_n=h$, the latter by the choice of $b$. Apply [integral_projection](#17_shifts/4_cyclotomic::lem::integral_projection).

2. **Surviving joint spaces.**
   A joint generalized eigenspace can survive only if its character order is a multiple of $n$ and its joint length is at least $h$, forcing equality in both bounds. There the polynomial acts as $c(A-\zeta I)^{h-1}$ for the corresponding eigenvalue $\zeta$. Its image is killed by all logarithms, since this expression has at least $h-1$ factors of $N_b$. It is nonzero on the chosen space. $\blacksquare$

---

<a id="17_shifts/4_cyclotomic::lem::factorial_difference"></a>`lem::factorial_difference`

**Lemma (A short integer difference with leading coefficient a factorial).**
For every integer $n\ge1$ there exists $P_n\in\mathbb Z[T]$ such that

$$
   \deg P_n,\ \sum_i |[T^i]P_n|\le(2n)^C,\qquad
   P_n(T)\equiv n!(T-1)^n\pmod{(T-1)^{n+1}}
$$

with an absolute constant $C$.

**Proof.**

1. **A finite coefficient ring.**
   It suffices to treat sufficiently large $n$, since $n!(T-1)^n$ itself handles a fixed finite range by enlarging $C$. Set

   $$
     X=(2n)^{10^6},\quad D=(2n)^4,\quad B=X^{1000(n+1)},\quad
     M=(\mathbb Z/B\mathbb Z)[T]/(T-1)^{n+1}.
   $$

   Use the additive group of $M$. We have $\log|M|=(n+1)\log B<X$. Multiplication by $T$ is invertible since $T-1$ is nilpotent. The translates of $1$ generate $M$. Put $N=X^{30}$, $\rho=X^{-40}$, $\mathcal B=\{T^i:|i|\le N\}$ and $\mathcal P=\Psi(\mathcal B,\rho)$ as in [small_characters](2_fourier.md#17_shifts/2_fourier::def::small_characters). Our first goal is

   $$
                  \|\psi(y)\|_{\mathbb T}<1/8\quad(\psi\in\mathcal P),
                    \qquad y=n!(T-1)^n\in M .
   $$

2. **The rational shift.**
   Apply [shift_space](2_fourier.md#17_shifts/2_fourier::lem::shift_space) with one generator and $\sigma=\rho$, writing $A$ for its matrix and $v$ for the seed row. If the space is zero then all tested characters are trivial. Otherwise the rows $vA^i$, $|i|\le r$, span, and evaluation $\lambda_\psi$ at the coordinate indexed by the identity and $\psi$ gives

   $$
       \lambda_\psi(vF(A)A^j)\equiv\psi(F(T)T^j)\pmod 1
            \qquad (|j|\le r,\ \deg F\le2L,\ F\in\mathbb Z[T]),
   $$

   where $L=\lfloor N/X^3\rfloor$. These evaluations for $|j|\le r$ and all $\psi$ separate the row $vF(A)$.

3. **A monic relation.**
   Choose a monic $f$ of degree less than $D$, with coefficients zero or $\pm1$, divisible by $(T-1)^{n+1}$. Indeed, among the $2^D$ polynomials with coefficients zero or one in that range, the coefficient of $(T-1)^i$ lies between zero and $D^{i+1}$. Hence the first $n+1$ coefficients take at most $(2D)^{(n+1)(n+2)/2}<2^D$ lists. Subtract two polynomials giving the same list and choose the sign. For $F=f$ the evaluation above is an integer of absolute value at most $D\rho<1$, so $vf(A)=0$. Spanning gives $f(A)=0$.

   The common basis bound of [shift_space](2_fourier.md#17_shifts/2_fourier::lem::shift_space) on powers through $X^6$ allows [finite_frequencies](3_frequencies.md#17_shifts/3_frequencies::lem::finite_frequencies). Thus $A$ has at most $D$ eigenvalues, of orders at most $2D^2$, and all Jordan sizes are at most $D$. For all $|j|\le r$, all $\psi\in\mathcal P$, and $0\le i\le X^6$ we have

   $$
                          |\lambda_\psi(vA^{j+i})|\le\rho
   $$

   by the real coordinate identity.

4. **Orders times block sizes.**
   Write $h_m$ for the largest block at order $m$, with zero if absent. We claim

   $$
                        h_1\le n+1,\qquad mh_m\le n\quad(m>1).
   $$

   If this fails, choose $m$ maximizing $m h_m$ and preferring $m>1$ at a tie. Put $h=h_m$. If $m=1$ then $h\ge n+2$, and otherwise $mh\ge n+1$. In [integral_projection](#17_shifts/4_cyclotomic::lem::integral_projection) use the selected order $m$ and length $h$, with $k_a=h_a$ at the other orders except that for $m>1$ take $k_1=\max(h_1,n+1)$. The inequalities $a k_a\le mh$ still hold.

   The resulting polynomial $P$ is divisible by $(T-1)^{n+1}$ also when $m=1$, by the bound on $h$ in that case.

   For $|j|\le r$ the evaluation $\lambda_\psi(vA^jP(A))$ is an integer since $\deg P<2L$ and $P(T)=0$ in $M$. By [peak_estimate](#17_shifts/4_cyclotomic::lem::peak_estimate) it has modulus at most $D^{34}\rho<1$. Thus $vP(A)=0$, hence $P(A)=0$. This contradicts the nonzero action on a block of size $h$ at order $m$. The claimed bounds follow.

5. **Producing the leading coefficient.**
   Form

   $$
        G(T)=(T-1)^n Q(T),\qquad
        Q(T)=\prod_{m=2}^n\Phi_m(T)^{\lfloor n/m\rfloor}.
   $$

   We have $Q(1)=n!$, by multiplying $\prod_{m\mid a,\ m>1}\Phi_m(1)=a$ for $1\le a\le n$, using [root_facts](3_frequencies.md#17_shifts/3_frequencies::lem::root_facts). Hence $G(T)=y$ in $M$. Its degree is at most $n+n^2$. The bounds on $h_m$ show that $G(A)$ kills all other generalized eigenspaces and equals $n!(A-I)^n$ at eigenvalue one. Apply [peak_estimate](#17_shifts/4_cyclotomic::lem::peak_estimate) with order one, $h=n+1$, $c=n!$ and $j=0$. The congruence for $G$ gives

   $$
                   \|\psi(y)\|_{\mathbb T}
                    \le|\lambda_\psi(vG(A))|
                    \le 3D(n!)^2\rho X^{-5n}<1/8 .
   $$

6. **Lifting to integer coefficients.**
   By [short_sums](2_fourier.md#17_shifts/2_fourier::lem::short_sums), $y$ is a sum of at most $X^{85}$ signed powers of $T$ of exponents between $-N$ and $N$. Multiplication by $T^N$ fixes $y$, so we obtain an integer polynomial $P_n$ of degree at most $2N$ and coefficient one-norm at most $X^{85}$.

   For $0\le i\le n$ its coefficient at $(T-1)^i$ has absolute value at most $X^{85}(2N)^i<B/4$. Modulo $B$ these coefficients are zero through degree $n-1$ and $n!$ in degree $n$. Since $n!<B/4$, the congruences hold as integer equalities. This proves the result. $\blacksquare$
