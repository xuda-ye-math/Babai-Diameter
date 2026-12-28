---
namespace: 8_soluble/3_commuting
imports:
  - 1_extraction.md
  - 2_short.md
  - ../1_foundations/1_notation.md
  - ../4_sections/2_blocks.md
---

# Extracting a large commuting set of short words

All matrix errors in the first lemma are in operator norm. We use multiplicative commutators $[u,v]=uvu^{-1}v^{-1}$ and normalize a Hilbert–Schmidt inner product on $n$-dimensional unitaries by dividing by $n$.

---

<a id="8_soluble/3_commuting::lem::single_block"></a>`lem::single_block` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Phase records on a fixed block).**
Let $L_c,T_t,U_y$ be finite families of $n$-dimensional unitaries and $0<\eta n^6\le10^{-6}$. If a multiplicative commutator is within $\eta$ of a unit scalar matrix, round that scalar to its nearest $n$-th root of unity. The rounded value is unique and differs from the scalar by at most $2\eta$.

1. Suppose for all $y,t$ the commutators $[U_y,T_t]$ admit such rounding. The rows of rounded values indexed by $y$ generate a group of order at most $2n^2$ under coordinatewise multiplication.
2. Suppose for all $y,c,t$ the commutators $[U_y L_c U_y^*,T_t]$ admit such rounding. The arrays of rounded values indexed by $y$, with entries indexed by $c,t$, take at most $\exp(O(\log^2(2n)))$ values.

**Proof.**
Lift all eigenvalue arguments of the commutator to within $2\eta$ of an argument of the scalar. Their sum is a multiple of $2\pi$ by the determinant. Exponentiating their mean gives the desired root, unique since different roots are separated by at least $2/n$. This also makes the choice independent of the approximating scalar.

1. **Small row group.** If this group had order greater than $2n^2$, words of length at most $2n^2$ in the rows and their inverses would already give $z=2n^2+1$ distinct rows. Balls increase strictly until they fill the group. Realize these words by products of the corresponding $U_y$ and inverses. Conjugation by any $T_t$ sends each product to within $6n^2\eta$ of its multiple by the inverse row entry, by telescoping.

   For any two different rows choose a coordinate where they differ. Invariance of the normalized Hilbert–Schmidt inner product under this conjugation bounds the absolute inner product by $12n^2\eta/(2/n)=6n^3\eta$. The Gram matrix has trace $z$, rank at most $n^2$ and squared Hilbert–Schmidt norm at most $z+z^2(6n^3\eta)^2$. Thus $z^2\le n^2(z+z^2(6n^3\eta)^2)$, a contradiction.

2. **Conjugated tests.** Consider the row groups from part 1 for the pairs of families

   $$
       (L_c,\ U_y^*T_tU_y)_{c\mid(y,t)},\qquad
       (U_yL_cU_y^*,\ T_t)_{(y,c)\mid t}.
   $$

   Corresponding commutators are conjugate, so the rounded values agree. Reading just the coordinates with a given $y$ defines a homomorphism from the first row group to the second, taking the row of $c$ to the row of $(y,c)$. The images of these rows constitute the entire array for $y$. Both groups have order at most $2n^2$. Each new generator at least doubles the subgroup generated so far, so at most $\log_2(2n^2)$ generators suffice. Counting their possible images proves the bound. $\blacksquare$

---

<a id="8_soluble/3_commuting::thm::commuting_sample"></a>`thm::commuting_sample` << [8_soluble/1_extraction::as::sample](1_extraction.md#8_soluble/1_extraction::as::sample)

**Theorem (A short commuting sample).**
Suppose $S\subseteq S_0^2$ is symmetric with $1\in S$, $\log|S|\ge(1-o(1))b$ and $\operatorname{dl}H\le l=o(\log X)$ for $H=\langle S\rangle$. Then there exists a set $A$ of pairwise commuting elements such that

$$
         A\subseteq S_0^{\lceil\exp(C_\gamma(l+\log(2k)))\rceil},
          \qquad
         \log|A|\gg_\gamma \frac{b}{\log^2(2+d/b)}.
$$

**Proof.**

Apply [short_tests](2_short.md#8_soluble/2_short::lem::short_tests) to get $p,D,T$, and set $C=Z(D)$. If $T$ is empty, $S$ centralizes $D$ and is pairwise commuting by that lemma. In that case take $A=S$. Otherwise put

$$
       a=\max\{\log|B|:B\subseteq S^{100(p+1)},
                          \ B\text{ pairwise commuting}\}.
$$

We have $a\ge\log2$ since $S$ contains the identity and a nonidentity element. In what follows $p\le\exp(O_\gamma(l+\log(2k)))=X^{o(1)}$, so all words of length at most $100(p+1)$ in $S$ lie in $V_{sX^{20}}$.

**Selecting blocks.** At base radius $2s$, use [trace_blocks](1_extraction.md#8_soluble/1_extraction::lem::trace_blocks) and [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action) for $H,D,C$. Denote the block permutation of $U(y)$ by $\sigma(y)$. For $z\in C\cap S^{100(p+1)}$, let $\lambda_E(z)$ be the unit scalars given by the approximation

$$
       \left\|\pi(z)-\bigoplus_{E\in\mathcal P}\lambda_E(z)I_E\right\|
                   \le X^{-75}.
$$

There are at most $\exp(a)$ such $z$ because $C$ is abelian. For each nonidentity $z$ in this set, the trace gap and the approximation give

$$
         \sum_{E\in\mathcal P}\frac{n_E}{d}|1-\lambda_E(z)|^2
                    \ge 2\gamma-O(X^{-75}).
$$

Draw a block $E$ with probabilities $n_E/d$. Since $|1-\lambda_E(z)|^2\le4$, the probability that $|1-\lambda_E(z)|\ge\sqrt{\gamma/2}$ is at least $\gamma/4$ for large $X$. With $\lceil4(a+1)/\gamma\rceil$ independent draws the probability of missing some nonidentity $z$ is at most $\exp(a)\exp(-(a+1))<1$.

Discard repetitions and order the chosen blocks. We obtain $\mathcal M\subseteq\mathcal P$ with $1\le m=|\mathcal M|\le d$ and $m\ll_\gamma a$. Each nonidentity $z$ under consideration is detected on some $E\in\mathcal M$. In particular, if $z,z'$ and $(z')^{-1}z$ all belong to $C\cap S^{100(p+1)}$, then

$$
  |\lambda_E(z)-\lambda_E(z')|\le X^{-60}\quad(E\in\mathcal M)
                              \quad\Longrightarrow\quad z=z'.
$$

Indeed local multiplication and the block approximations would put every selected scalar for the difference within $X^{-60}+O(X^{-75})$ of $1$.

**Recording preimages of blocks.** On $S$ first record

$$
                        (\sigma(u)^{-1} E)_{E\in\mathcal M}.
$$

The group generated by $\sigma(S)$ is soluble by [local_solubility](1_extraction.md#8_soluble/1_extraction::lem::local_solubility), applied in $H$ at base radius $2s$. Its permutation degree is at most $d$, so part 3 of [permutation_blocks](1_extraction.md#8_soluble/1_extraction::lem::permutation_blocks) bounds the logarithm of the number of records by $O(m\log(\mathrm e d/m))$, using $\binom dm\le(\mathrm e d/m)^m$.

In any nonempty class $U_0$ choose $u_0\in U_0$ and put $U_1=U_0u_0^{-1}\subseteq S^2$. Each element of $U_1$ fixes every block in $\mathcal M$ because the preimages were recorded.

**Recording conjugation on tests.** For $u\in U_1$ and $c,t\in T$, the commutator $[ucu^{-1},t]$ belongs to $C$ by normality and $D'\le C$. All letters preserve each selected block $E$, since $D$ centralizes $C$. Denote the restrictions of the approximating block permutations by $U_E$. The matrix

$$
          [U_E(u)U_E(c)U_E(u)^*,U_E(t)]
$$

differs from $\lambda_E([ucu^{-1},t])I_E$ by $O(X^{-75})$, by the block approximations and local multiplication along at most eight letters. All prefixes are in the domain. Record the rounded scalars for all $c,t$. Part 2 of [single_block](#8_soluble/3_commuting::lem::single_block) with $\eta=X^{-70}$ gives log cost $O(\log^2(2n_E))$ since $n_E\le X^3$.

In a nonempty class $W\subseteq U_1$ of this second record choose $v\in W$ and put $U_2=v^{-1}W\subseteq S^4$. For $u\in W$ and $c,t\in T$, both commutators

$$
                   [ucu^{-1},t],\qquad [vcv^{-1},t]
$$

lie in $C$ and have $S$-length at most $4p+8$. Their scalars on each selected block differ by $O(X^{-70})$ by the record and the phase approximation. The product $[vcv^{-1},t]^{-1}[ucu^{-1},t]$ has length at most $8p+16$. The detection property therefore makes the two group commutators equal.

For fixed $t\in D$, the map $h\mapsto[h,t]$ on $D$ is a homomorphism into $C$ because $D'\le C$. Consequently $(vcv^{-1})^{-1}ucu^{-1}$ centralizes $T$. This element lies in $D$ and has $S$-length at most $2p+8$, hence belongs to $V_{sX^4}$.

By [short_tests](2_short.md#8_soluble/2_short::lem::short_tests) it centralizes $D$ and is in $C$. Conjugating by $v^{-1}$ gives $c^{-1}wcw^{-1}\in C$ for $w=v^{-1}u$. Since $C$ is normal in $H$, we have proved

$$
                          [w,c]\in C\qquad(w\in U_2,\ c\in T).
$$

**Recording the remaining phases.** For $w\in U_2$, $c\in T$ every selected block $E$ is preserved by both letters. As before $[U_E(w),U_E(c)]$ differs from $\lambda_E([w,c])I_E$ by $O(X^{-75})$. Record the rounded values for every $c$. Part 1 of [single_block](#8_soluble/3_commuting::lem::single_block) bounds the number of rows by $2n_E^2$ on this block, even though $w$ may lie outside $D$.

For two members $w,w'$ of one class, the commutators $[w,c]$ and $[w',c]$ lie in $C$, and $[w,c]^{-1}[w',c]$ has length at most $4p+16$. Their selected scalars differ by $O(X^{-70})$, so detection makes them identical for every $c\in T$. This implies

$$
            (w')^{-1}w\in S^8\cap C_H(T)=S^8\cap C_H(D).
$$

Left multiplication by the inverse of a member of the class thus embeds it in a pairwise commuting set by [short_tests](2_short.md#8_soluble/2_short::lem::short_tests). The log size of this class is at most $a$.

**Combining the estimates.** The translations within classes are injective. Each successive bound is uniform in the preceding class, so multiplying the record counts and the final class bound gives

$$
 \begin{aligned}
 (1-o(1))b
   &\le\log|S|\\
   &\le a+O\left(m\log(\mathrm e d/m)
                       +\sum_{E\in\mathcal M}\log^2(2n_E)\right)\\
   &\le a+O\left(m\log^2(\mathrm e d/m)\right).
 \end{aligned}
$$

For the last step, $x\mapsto\log^2(\mathrm e x)$ is increasing and concave on $[1,\infty)$, and $\sum_{E\in\mathcal M}n_E\le d$. The function $x\mapsto x\log^2(\mathrm e^2 d/x)$ is increasing on $(0,d]$. Using $m\le\min(d,C_\gamma' a)$ for a fixed $C_\gamma'\ge1$, substitute this upper bound for $m$ in the enlarged expression. If the minimum is $d$, it contributes $O_\gamma(a)$. Otherwise it contributes $O_\gamma(a\log^2(2+d/a))$. Thus

$$
                         b\ll_\gamma a\log^2(2+d/a).
$$

If $a<b$, set $u=b/a>1$. As $2+d/a\le u(2+d/b)$, we get

$$
              u\ll_\gamma\log^2(2+d/b)+\log^2 u.
$$

For sufficiently large $u$ the last term with its implicit constant is at most $u/2$. For bounded $u$ the first term suffices after increasing the constant. In either case, and also if $a\ge b$, this gives $a\gg_\gamma b/\log^2(2+d/b)$.

Take $A$ attaining the maximum defining $a$. Its words in $S_0$ have length at most $200(p+1)$, which is at most $\exp(C_\gamma(l+\log(2k)))$ for a suitable constant. $\blacksquare$
