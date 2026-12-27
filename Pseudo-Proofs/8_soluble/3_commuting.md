---
namespace: 8_soluble/3_commuting
imports:
  - ../1_foundations/1_notation.md
  - ../4_sections/2_blocks.md
  - 1_extraction.md
  - 2_short.md
---

# Extracting a large commuting set of short words

Assume the trace separation and size hypotheses of [sample](1_extraction.md#8_soluble/1_extraction::as::sample). We use commutators in the group and the unnormalized Hilbert–Schmidt norm<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup> on matrices. The first calculation explains why one can record phases on a selected subset of blocks.

---

<a id="8_soluble/3_commuting::lem::single_block"></a>`lem::single_block` << [8_soluble/1_extraction::as::sample](1_extraction.md#8_soluble/1_extraction::as::sample), [4_sections/2_blocks::def::block_data](../4_sections/2_blocks.md#4_sections/2_blocks::def::block_data), [4_sections/2_blocks::def::phase](../4_sections/2_blocks.md#4_sections/2_blocks::def::phase)

**Lemma (Phases on one fixed block).**
Let $D\triangleleft H\le G$, with $D'\le C=Z(D)$. Use the partition $\mathcal P$ and block permutations $U(y)$ for $H,D$ at base radius $2s$. Fix a block $E$ of dimension $n_E$. Write $U_E(y)$ for the restriction when $U(y)$ preserves $E$. The phases in part 1 and columns in part 2 are defined for inputs in $H\cap V_{sX^{30}}$. For the conjugation identity in part 1 and the generators in part 3 restrict the original inputs to $H\cap V_{sX^{20}}$.

1. If $u,t$ preserve $E$ and $[u,t]\in C$, there is a unique $n_E$-th root of unity $\chi_E(u,t)$ with

   $$
         \|[U_E(u),U_E(t)]-\chi_E(u,t)I_E\|\le X^{-70}.
   $$

   For $c,t\in D$ and $u$ preserving $E$ one has
   $\chi_E(ucu^{-1},t)=\chi_E(c,u^{-1}tu)$.

2. For a family of representatives $u$ and a set of tests $t$, with every pair as in part 1, there are at most $2n_E^2$ distinct columns $(\chi_E(u,t))_t$.
3. For sets $J_1,J_2$ of elements of $D$ the group generated under coordinatewise multiplication by the columns

   $$
                  (\chi_E(c,t))_{t\in J_2}\qquad(c\in J_1)
   $$

   has order at most $2n_E^2$.

**Proof.**

1. **Restriction and conjugation.** By [trace_blocks](1_extraction.md#8_soluble/1_extraction::lem::trace_blocks) we may use [block_action](../4_sections/2_blocks.md#4_sections/2_blocks::lem::block_action). Every element of $D$ in the domain fixes every block because it centralizes $C$. The matrix of $[u,t]$ is within $O(X^{-80})$ of $[U(u),U(t)]$ by local multiplication. It is within $X^{-75}$ of a block scalar unitary by the block action. Thus on $E$ the matrix commutator lies within $O(X^{-75})$ of a scalar unitary.

   Choose the eigenvalue arguments in a single arc of length $O(X^{-75})$. Their sum is a multiple of $2\pi$ by the determinant. Exponentiating their mean gives the asserted root. Distinct roots when $n_E>1$ have distance at least $2/n_E$, which proves uniqueness. The same construction applies to the conjugated inputs in the statement, whose radii are at most $3sX^{20}$.

   Conjugation by $U_E(u)$ takes $[U_E(c),U_E(u^{-1}tu)]$ to within $O(X^{-80})$ of $[U_E(ucu^{-1}),U_E(t)]$. Their roots are within $O(X^{-70})$ of each other, hence equal. This only uses the restriction of $U(u)$ to $E$.

2. **Counting columns.** Choose one $u$ for each column. Two different columns are distinguished by some $t$. Conjugation by $U_E(t)$ sends each of the two matrices $U_E(u)$ within operator error $X^{-70}$ of its multiple by the inverse phase. Their Hilbert–Schmidt inner product divided by $n_E$ is unchanged under conjugation. Since the phases differ by at least $2/n_E$, this normalized inner product has absolute value at most $O(n_EX^{-70})\le X^{-30}$.

   The Gram matrix of the $z$ vectors $U_E(u)/\sqrt{n_E}$ has trace $z$, rank at most $n_E^2$ and squared Hilbert–Schmidt norm at most $z+z^2X^{-60}$. Hence

   $$
                      z^2\le n_E^2(z+z^2X^{-60}),
                         \qquad z\le 2n_E^2 .
   $$

   All commutators for inputs of radius $sX^{30}$ remain in the block action domain.

3. **The group of columns.** If the group had order greater than $2n_E^2$, words of length at most $2n_E^2$ in its generators and inverses would already give more than $2n_E^2$ columns. Indeed balls increase strictly until they fill the generated group. Every such word is realized by a product of elements of $D$, of radius at most $2n_E^2sX^{20}\le sX^{30}$. The phases agree with the usual phases for elements fixing all blocks by uniqueness. Along each prefix, [phase_rules](../4_sections/2_blocks.md#4_sections/2_blocks::lem::phase_rules) gives precisely the required multiplication and inverse rules. Part 2 applied to these products gives a contradiction. $\blacksquare$

---

<a id="8_soluble/3_commuting::thm::commuting_sample"></a>`thm::commuting_sample` << [8_soluble/1_extraction::as::sample](1_extraction.md#8_soluble/1_extraction::as::sample)

**Theorem (A short commuting sample).**
For the soluble sample $Y$ and $S_0=Y\cup Y^{-1}\cup\{1\}$, there exists a set $A$ of pairwise commuting elements such that

$$
         A\subseteq S_0^{\lceil\exp(C_\gamma L)\rceil},
          \qquad
         \log|A|\gg_\gamma \frac{b}{\log^2(2+d/b)},
          \qquad L=\log\big(k^4(2+d/b)\big).
$$

Here $C_\gamma$ depends only on the fixed trace gap. The words in $A$ need only the stated length, even though the auxiliary model is supplied up to radius $sX^{400}$.

**Proof.**

By [derived_sample](1_extraction.md#8_soluble/1_extraction::lem::derived_sample) take $Y'\subseteq Y$ with $S=(Y')^{-1}Y'$ and $H=\langle S\rangle$ satisfying

$$
      S\subseteq S_0^2,\qquad \log|S|\ge (1-o(1))b,\qquad
                            \operatorname{dl}(H)=O(L).
$$

Apply [short_tests](2_short.md#8_soluble/2_short::lem::short_tests) to get $p,D,T$, and set $C=Z(D)$. If $T$ is empty, $S$ centralizes $D$ and is pairwise commuting by that lemma. In that case take $A=S$. Otherwise put

$$
       a=\max\{\log|B|:B\subseteq S^{100(p+1)},
                          \ B\text{ pairwise commuting}\}.
$$

We have $a\ge\log2$ since $S$ contains the identity and a nonidentity element. In what follows $p=\exp(O_\gamma(L))=X^{o(1)}$, so all words of length at most $100(p+1)$ in $S$ lie in $V_{sX^{20}}$.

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

**Recording conjugation on tests.** For $u\in U_1$, on each selected block record

$$
                \big(\chi_E(ucu^{-1},t)\big)_{c,t\in T}.
$$

Fix $E$. For $J_1,J_2\subseteq D$ of radius at most $sX^{20}$ denote by $F_E(J_1,J_2)$ the column group of part 3 of [single_block](#8_soluble/3_commuting::lem::single_block). Consider the two groups defined using the whole class $U_1$,

$$
 \begin{aligned}
 F&=F_E(T,\{u^{-1}tu:u\in U_1,\ t\in T\}),\\
 F'&=F_E(\{ucu^{-1}:u\in U_1,\ c\in T\},T).
 \end{aligned}
$$

The normality of $D$ ensures that these tests belong to $D$. For fixed $u$, reading a column at $u^{-1}tu$ for each $t\in T$ gives a homomorphism from $F$ to $F'$. Indeed, by part 1 of [single_block](#8_soluble/3_commuting::lem::single_block), the image of the column of $c$ is the column of $ucu^{-1}$. These images constitute the record.

Both groups have order at most $2n_E^2$. By successive doubling, $F$ has a generating set of at most $\log_2(2n_E^2)$ elements, so the number of possible homomorphisms has logarithm $O(\log^2(2n_E))$. This bounds the log cost on block $E$, independently of the number of tests.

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

**Recording the remaining phases.** For each $w\in U_2$ record the column

$$
                        (\chi_E(w,c))_{c\in T}
$$

on each selected block $E$. Every $w$ preserves $E$. Part 2 of [single_block](#8_soluble/3_commuting::lem::single_block) bounds the number of columns by $2n_E^2$, even though $w$ may lie outside $D$. For two members $w,w'$ of one class, the commutators $[w,c]$ and $[w',c]$ lie in $C$, and $[w,c]^{-1}[w',c]$ has length at most $4p+16$. Their selected scalars differ by $O(X^{-70})$, so detection makes them identical for every $c\in T$. This implies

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

Take $A$ attaining the maximum defining $a$. Its words in $S_0$ have length at most $200(p+1)$, which is at most $\exp(C_\gamma L)$ for a suitable constant. $\blacksquare$

---

<a id="8_soluble/3_commuting::cor::auxiliary_scale"></a>`cor::auxiliary_scale` << [8_soluble/1_extraction::as::sample](1_extraction.md#8_soluble/1_extraction::as::sample)

**Corollary (A power of the iterated logarithm as auxiliary parameter).**
Put $K=\log X$ and $\lambda=\log K$. Suppose the group, balls, model, trace gap and soluble set satisfy the sample conditions preceding the choice of $k$, and

$$
             d\le X^3,\qquad \log(2d)\ll\lambda^{110},
                   \qquad b=\log|Y|\ge\lambda^{575}.
$$

Then there is a pairwise commuting subset $A$ of words in $S_0$ of length at most $\exp(O_\gamma(\lambda^{110}))$ with $\log|A|\gg_\gamma b/\lambda^{220}$. The constants may also depend on the bound for $\log(2d)/\lambda^{110}$.

**Proof.**

Choose $\widehat k=\lambda^{115}$ in place of $k$. For large $X$ we have $\widehat k\le K$, $d\le\exp(3\widehat k)$ and $b\ge\widehat k^5$. Since $b\ge1$,

$$
       \log\big(\widehat k^4(2+d/b)\big)
                    \le 4\log\widehat k+\log(2+d)
                    =O(\lambda^{110})=o(\widehat k).
$$

Apply [commuting_sample](#8_soluble/3_commuting::thm::commuting_sample) with these parameters. The same bound on $\log(2+d)$ gives the claimed size. $\blacksquare$
