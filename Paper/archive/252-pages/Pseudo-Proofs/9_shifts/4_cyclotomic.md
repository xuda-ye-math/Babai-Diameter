---
namespace: 9_shifts/4_cyclotomic
imports:
  - 3_frequencies.md
---

# Integral projections at roots of unity

We use an integer polynomial to extract the last nonzero power in selected Jordan blocks. We call this extraction a projection, even when the resulting operator is nilpotent. The polynomial coefficients may be large. For evaluation on a bounded sequence we only need to control the integer multiplying the last power.

---

<a id="9_shifts/4_cyclotomic::lem::integral_projection"></a>`lem::integral_projection` << [9_shifts/3_frequencies::def::cyclotomic](3_frequencies.md#9_shifts/3_frequencies::def::cyclotomic)

**Lemma (An integral projection at primitive roots).**
Let $D,n,h$ be positive integers with $D\ge2$, $n\le2D^2$ and $h\le D$. Take nonnegative integers $k_a$ for $1\le a\le2D^2$, $a\ne n$, with $a k_a\le nh$. There are a positive integer $c\le D^{30h}$ and an integer polynomial $P$ of degree at most $10D^6$ such that

$$
 \begin{aligned}
  &\Phi_n(T)^{h-1}\prod_{a\ne n}\Phi_a(T)^{k_a}\mid P(T),\\
  &P(T)\equiv c(T-\zeta)^{h-1}\pmod{(T-\zeta)^h}
                     \quad(\zeta\text{ primitive of order }n).
 \end{aligned}
$$

**Proof.**

1. **The derivative factor.**
   Fix a primitive $\zeta$ of order $n$. We seek a positive integer divisible in $\mathbb Z[\zeta]$ by

   $$
                    \Phi_n'(\zeta)^{h-1}
                    \prod_{a\ne n}\Phi_a(\zeta)^{k_a}.
   $$

   Differentiating the factorization in [root_facts](3_frequencies.md#9_shifts/3_frequencies::lem::root_facts) at $\zeta$ gives

   $$
       n\zeta^{n-1}=\Phi_n'(\zeta)\prod_{a\mid n,\ a<n}\Phi_a(\zeta).
   $$

   Thus $\Phi_n'(\zeta)$ divides $n$ since $\zeta$ is a unit. For the derivative power use $n^{h-1}$.

2. **Larger orders.**
   If $a=np^j$ with $p$ prime and $j\ge1$, then $\Phi_a(\zeta)$ divides $p$. Indeed $\Phi_a(T)$ divides the geometric sum $(T^{np^j}-1)/(T^{np^{j-1}}-1)$, whose value at $\zeta$ is $p$. Here $k_a\le h/p^j$. For $J=2D^2$, the sum of the logarithms of the corresponding integers $p^{k_a}$ is at most

   $$
       h\sum_{p^j\le J}\frac{\log p}{p^j}
          \le\frac{2h}{J}\log(J!)\le 2h\log J ,
   $$

   using the factorial valuations and $\lfloor J/p^j\rfloor\ge J/(2p^j)$.

3. **Smaller orders.**
   If $n=ap^j$, then $\Phi_a(\zeta)$ divides $1-\xi$ with $\xi=\zeta^a$ of order $p^j$. The power $(1-\xi)^{\varphi(p^j)}$ divides the product of $1-\xi^i$ over the invertible residues $i$ modulo $p^j$, since $1-\xi$ divides each term. This product is $\Phi_{p^j}(1)=p$, by the geometric sum for the prime power cyclotomic polynomial.

   As $k_a\le p^j h\le2h\varphi(p^j)$, we may take $p^{2h}$ for this factor. For each $p\mid n$ the number of choices of $j$ is $v_p(n)$. The sum of these logarithms is at most $2h\sum_{p\mid n}v_p(n)\log p=2h\log n$.

4. **All other orders.**
   Each remaining $\Phi_a(\zeta)$ is a unit. Otherwise take a maximal ideal containing it. The residue field has prime characteristic, since multiplication by the nonzero element $\Phi_a(\zeta)$ on the finite rank free abelian group $\mathbb Z[\zeta]$ has nonzero determinant, which belongs to the ideal by the adjugate identity. In characteristic $p$, a common root of $\Phi_n$ and $\Phi_a$ forces equality of the prime-to-$p$ parts by [root_facts](3_frequencies.md#9_shifts/3_frequencies::lem::root_facts). This puts $a$ in one of the two cases already treated.

5. **Constructing the polynomial.**
   Multiplying the integers just obtained gives $c$ with $\log c\le 3h\log n+2h\log J\le30h\log D$. Represent the quotient of $c$ by the product in step 1 as $Q(\zeta)$ with $Q\in\mathbb Z[T]$ of degree less than $\varphi(n)$, by monic division by $\Phi_n$. Set

   $$
                 P(T)=Q(T)\Phi_n(T)^{h-1}
                                 \prod_{a\ne n}\Phi_a(T)^{k_a}.
   $$

   The Taylor coefficients at $\zeta$ below degree $h-1$ vanish. The coefficient at degree $h-1$ equals $Q(\zeta)$ times the product in step 1, hence is $c$. This proves the congruence at $\zeta$ and at every other primitive root by conjugacy from [root_facts](3_frequencies.md#9_shifts/3_frequencies::lem::root_facts). Each of the $J$ cyclotomic powers in $P$ has degree at most $nh$, since $\varphi(a)\le a$. Thus $\deg P\le 2D^2 nh+2D^2\le10D^6$. $\blacksquare$

---

<a id="9_shifts/4_cyclotomic::lem::peak_estimate"></a>`lem::peak_estimate`

**Lemma (Evaluation on a bounded sequence).**
Let $2\le D\le X^{1/1000}$, with $D$ an integer and $X$ sufficiently large. Let a complex matrix $A$ have at most $D$ distinct eigenvalues, all roots of unity of orders at most $2D^2$, and Jordan sizes at most $D$.

Choose $n,h$ as in [integral_projection](#9_shifts/4_cyclotomic::lem::integral_projection), and suppose the block sizes at order $n$ are at most $h$. Let a polynomial $P$ vanish on all generalized eigenspaces of other orders when applied to $A$, and have the congruences of that lemma at order $n$ with $1\le c\le D^{30h}$. If a row $v$ and column $w$ satisfy $|vA^iw|\le\delta$ for integers $0\le i\le X^6$, then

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
   Write $w_\zeta$ for the component of $w$ in the generalized eigenspace of $\zeta$ and $d_\zeta$ for the largest block size there. By the binomial theorem

   $$
        vA^i w=\sum_\zeta\zeta^i P_\zeta(i),\qquad
        P_\zeta(t)=\sum_{k=0}^{d_\zeta-1}
             \binom{t}{k}\zeta^{-k}v(A-\zeta I)^k w_\zeta .
   $$

   For $\zeta$ of order $n$, we have $d_\zeta\le h$ and $\binom{t}{h-1}$ has leading coefficient $1/(h-1)!$. Hence

   $$
            v(A-\zeta I)^{h-1}w_\zeta
               =\zeta^{h-1}(h-1)![t^{h-1}]P_\zeta(t).
   $$

2. **Summing the retained terms.**
   The polynomial congruences imply

   $$
   vP(A)w=c\sum_{\operatorname{ord}\zeta=n}v(A-\zeta I)^{h-1}w_\zeta .
   $$

   Apply [coefficient_bound](3_frequencies.md#9_shifts/3_frequencies::lem::coefficient_bound) and sum over the at most $D$ retained eigenvalues to obtain the first inequality. For $h=1$ the prefactor is at most $3D^{31}\le D^{34}$. For $h\ge2$,

   $$
       3Dc(h-1)!\le 3D^{31h}\le D^{64(h-1)}\le X^{h-1}.
   $$

   This gives the second inequality. $\blacksquare$

---

<a id="9_shifts/4_cyclotomic::lem::joint_projection"></a>`lem::joint_projection`

**Lemma (Projection for a commuting family).**
Take the commuting family and eigencharacters of [joint_witness](3_frequencies.md#9_shifts/3_frequencies::lem::joint_witness) with integer $D$. Suppose also that each word of length at most $X^5$ has at most $D$ distinct eigenvalues.

Choose a character $\chi$ maximizing $nh$, with $n$ its order and $h$ its joint nilpotence length. Use the word $b$ there for this character and let $A$ be its matrix. There is an integral polynomial $P$ of degree at most $10D^6$ as in [peak_estimate](#9_shifts/4_cyclotomic::lem::peak_estimate) for $A,n,h$. On the column space, the image of $P(A)$ meets the chosen joint space nontrivially and is a sum of ordinary eigenlines for the joint action. All the characters on the image have order $n$.

**Proof.**

1. **Admissible block sizes.**
   Since $|b|\le D^{10}\le X^5$, the matrix $A$ has at most $D$ distinct eigenvalues. For each $1\le a\le2D^2$ let $k_a$ be the largest Jordan size at order $a$, taking zero for missing orders.

   Choose Jordan bases for $A$ separately on the joint spaces. For $k_a>0$, a block of size $k_a$ occurs on a space with some character $\chi'$ of order $n'$ divisible by $a$. Its joint nilpotence length $h'$ is at least $k_a$, since there $A-\chi'(b)I$ is the product of $N_b$ with an invertible polynomial in $N_b$.

   Hence $a k_a\le n'h'\le nh$. The chosen word from [joint_witness](3_frequencies.md#9_shifts/3_frequencies::lem::joint_witness) gives $k_n\ge h$, so $k_n=h$. Apply [integral_projection](#9_shifts/4_cyclotomic::lem::integral_projection) with the remaining $k_a$. For each occurring order $a\ne n$ the factor $\Phi_a(T)^{k_a}$ has a zero of order at least $k_a$ at each primitive $a$th root. Thus $P(A)$ vanishes on all blocks of those orders.

2. **Surviving joint spaces.**
   On a joint space of eigenvalue $\zeta$ for $A$ of order $n$, the congruence and $k_n=h$ give $P(A)=c(A-\zeta I)^{h-1}$. If the image there is nonzero, the character order is a multiple of $n$ and the joint length is at least $h$, forcing equality in both by maximality of $nh$. On the chosen space this image is nonzero since $N_b^{h-1}\ne0$.

   Each logarithm annihilates the image on every surviving space. Indeed $P(A)$ there is $N_b^{h-1}$ times a polynomial in $N_b$, so an additional logarithm gives a product of at least $h$ commuting logarithms. The original commuting family thus acts by its ordinary scalar characters on these images. $\blacksquare$
