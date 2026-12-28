---
namespace: 14_shifts/4_cyclotomic
imports:
  - 3_frequencies.md
---

# Integral projections at roots of unity

The projection below extracts the last nonzero power in selected Jordan blocks. Its coefficients may be large. What matters for evaluation on a bounded sequence is the single integer multiplying that power.

---

<a id="14_shifts/4_cyclotomic::lem::integral_projection"></a>`lem::integral_projection` << [14_shifts/3_frequencies::def::cyclotomic](3_frequencies.md#14_shifts/3_frequencies::def::cyclotomic)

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
   Each remaining $\Phi_a(\zeta)$ is a unit. Otherwise take a maximal ideal containing it. The residue field has prime characteristic, since multiplication by the nonzero element $\Phi_a(\zeta)$ on the finite rank free abelian group $\mathbb Z[\zeta]$ has nonzero determinant, which belongs to the ideal by the adjugate identity. In characteristic $p$, a common root of $\Phi_n$ and $\Phi_a$ forces equality of the prime-to-$p$ parts by [root_facts](3_frequencies.md#14_shifts/3_frequencies::lem::root_facts). This puts $a$ in one of the two cases already treated.

5. **Constructing the polynomial.**
   Combining the multiples gives $c$ with $\log c\le 3h\log n+2h\log J\le30h\log D$. Represent the quotient of $c$ by the displayed product as $Q(\zeta)$ with $Q\in\mathbb Z[T]$ of degree less than $\varphi(n)$, by monic division. Then

   $$
                 P(T)=Q(T)\Phi_n(T)^{h-1}
                                 \prod_{a\ne n}\Phi_a(T)^{k_a}
   $$

   has the required congruence, at every primitive root by conjugacy from [root_facts](3_frequencies.md#14_shifts/3_frequencies::lem::root_facts). Its degree is at most $2D^2 nh+2D^2\le10D^6$. $\blacksquare$

---

<a id="14_shifts/4_cyclotomic::lem::peak_estimate"></a>`lem::peak_estimate`

**Lemma (Evaluation on a bounded sequence).**
Let $2\le D\le X^{1/1000}$, with $X$ sufficiently large. Let a complex matrix $A$ have at most $D$ distinct eigenvalues, all roots of unity of orders at most $2D^2$, and Jordan sizes at most $D$.

Choose $n,h$ as in [integral_projection](#14_shifts/4_cyclotomic::lem::integral_projection), and suppose the block sizes at order $n$ are at most $h$. Let a polynomial $P$ vanish on all generalized eigenspaces of other orders when applied to $A$, and have the congruences of that lemma at order $n$ with $1\le c\le D^{30h}$. If a row $v$ and column $w$ satisfy $|vA^iw|\le\delta$ for integers $0\le i\le X^6$, then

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
   Apply [coefficient_bound](3_frequencies.md#14_shifts/3_frequencies::lem::coefficient_bound) and sum over the at most $D$ retained eigenvalues. The last estimates use $(h-1)!\le D^{h-1}$ and $D\le X^{1/1000}$. $\blacksquare$

---

<a id="14_shifts/4_cyclotomic::lem::joint_projection"></a>`lem::joint_projection`

**Lemma (Projection for a commuting family).**
Take the commuting family and eigencharacters of [joint_witness](3_frequencies.md#14_shifts/3_frequencies::lem::joint_witness) with integer $D$. Suppose also that each word of length at most $X^5$ has at most $D$ distinct eigenvalues.

Choose a character $\chi$ maximizing $nh$, with $n$ its order and $h$ its joint nilpotence length. Use the word $b$ there for this character and let $A$ be its matrix. There is an integral polynomial $P$ of degree at most $10D^6$ as in [peak_estimate](#14_shifts/4_cyclotomic::lem::peak_estimate) for $A,n,h$. The image of $P(A)$ has nonzero projection on the chosen space, is a sum of ordinary eigenlines for the joint action, and all the characters on it have order $n$.

**Proof.**

1. **Admissible block sizes.**
   For each order $a$ occurring for $A$ let $k_a$ be the largest Jordan size at that order, taking zero for missing orders. Each eigenvalue of order $a$ comes from a character of order divisible by $a$, whose joint nilpotence length is at least the corresponding block size. Thus $a k_a\le nh$ and $k_n=h$, the latter by the choice of $b$. Apply [integral_projection](#14_shifts/4_cyclotomic::lem::integral_projection).

2. **Surviving joint spaces.**
   A joint generalized eigenspace can survive only if its character order is a multiple of $n$ and its joint length is at least $h$, forcing equality in both bounds. There the polynomial acts as $c(A-\zeta I)^{h-1}$ for the corresponding eigenvalue $\zeta$. Its image is killed by all logarithms, since this expression has at least $h-1$ factors of $N_b$. It is nonzero on the chosen space. $\blacksquare$
