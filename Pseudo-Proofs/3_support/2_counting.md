---
namespace: 3_support/2_counting
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - 1_subspaces.md
---

# Counting elements of small support

We place inputs on edges of a cubic graph and record one product per vertex. The graph has more edges than vertices. The saving comes from recovering most inputs from those products.

---

<a id="3_support/2_counting::def::observations"></a>`def::observations` << [3_support/1_subspaces::as::natural](1_subspaces.md#3_support/1_subspaces::as::natural), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Definition (Vertex products).**
Let $\varepsilon=2^{-16}$. Fix a nonempty $A\subseteq B_s$ whose elements have support at most $\varepsilon a$. Use a finite simple cubic graph of girth greater than $2b+4$, with $b=\lceil20\log(2a)\rceil$. Such a graph exists. On the words of length at most $2b+4$ in three involutions with no adjacent repetitions, let each letter interchange endpoints of the corresponding tree edges and fix unmatched vertices. Each nonempty reduced word up to this length moves the empty word. The Cayley graph of the resulting finite permutation group on these three generators works.

At each vertex $v$ order the three incident edges. Independently for each incidence $(v,e)$ take a lift $G_{v,e}$ of a word $g_{v,e}$ from [walk](1_subspaces.md#3_support/1_subspaces::lem::walk). For an input $(y_e)\in A^{E}$, with $E$ the edge set, let $Y_e$ denote the lift rescaled so $\operatorname{rank}(Y_e-I)=p(y_e)$. Record at each vertex the ordered product

$$
             z_v=\prod_{e\ni v}g_{v,e}y_e g_{v,e}^{-1}\in B_{3s+6t_0}.
$$

At a fixed vertex suppress $v$. Write $L_e=G_eY_eG_e^{-1}$. Let $A_e$ be the product of the preceding $L$'s followed by $G_e$, and $B_e$ the product of $G_e^{-1}$ followed by the subsequent $L$'s. Thus $A_eY_eB_e$ is the lifted product at this vertex. For the order $f,e,h$, for instance, $A_e=L_fG_e$ and $B_e=G_e^{-1}L_h$.

---

<a id="3_support/2_counting::def::flags"></a>`def::flags` << [def::observations](#3_support/2_counting::def::observations)

**Definition (Two descending flags).**
Orient an edge $e$ out of $v$, and orient the two other edges $f$ into $v$. For each side use the following ambient space, constraint $C_e$ and transport $T_{ef}$.

$$
\begin{array}{c|c|c|c}
 &\text{space}& C_e & T_{ef}(u)\\ \hline
 \text{column}&V&\operatorname{im}(Y_e-I)& A_e^{-1}A_f u\\
 \text{row}&V^*&\operatorname{row}(Y_e-I)&u B_f B_e^{-1}
\end{array}
$$

For depth $l\ge0$ let $M_e(l,j)$ be the whole space for $j\le0$ and zero for $j>l$. For $l\ge1$ define

$$
 \begin{aligned}
 N_e(l,j)&=\sum_{f}T_{ef} M_f(l-1,j),\\
 M_e(l,j)&=N_e(l,j)+(C_e\cap N_e(l,j-1))\qquad(1\le j\le l).
 \end{aligned}
$$

The sum uses just the two incoming edges. Each $M_f$ uses the incidences at the other end of $f$. We set $N_e(l,0)$ to the whole space. The spaces decrease with $j$ by induction, and the same recursion agrees with the endpoint conventions.

---

<a id="3_support/2_counting::lem::recovery"></a>`lem::recovery` << [def::flags](#3_support/2_counting::def::flags)

**Lemma (Recovery from two flags).**
Suppose two inputs have the same vertex products. For an oriented edge $e$, if the column flag of the first input and the row flag of the second both vanish at $(b,\lceil b/2\rceil)$, the inputs agree at $e$.

**Proof.**
Use primes for the second input. The matrix products at a vertex agree since they are proportional and both differ from $I$ by rank at most $3\varepsilon a<a/2$. Thus with $D_e=Y_e-Y'_e$, telescoping gives

$$
 \sum_{e\ni v} A_eD_e B'_e=0,\qquad
 D_e\in C_e^{\rm col}\otimes V^*+V\otimes (C_e^{\rm row})'.
$$

The inclusion comes from subtracting $I$ from each term. We claim

$$
 D_e\in\sum_{i+j\ge l}M_e^{\rm col}(l,i)\otimes
                               (M_e^{\rm row})'(l,j)
                       \qquad(0\le l\le b),
$$

using nonnegative indices. The depth zero case is immediate. Solve the vertex equation for $D_e$ and use the assertion for the two incoming edges at depth $l-1$. This gives the same inclusion with $N$ in place of $M$ and $i+j\ge l-1$.

On each side take a basis adapted simultaneously to the $N$ flag and its constraint. Starting from the smallest space, first extend the basis of its intersection with the constraint, then complete the basis at that level. In the resulting tensor basis each nonzero term has total flag index at least $l-1$, and at least one factor belongs to its constraint. Passing from $N$ to $M$ raises that factor's available index by one without lowering the other. This proves the claim. At depth $b$ one of the two indices must reach $\lceil b/2\rceil$, so $D_e=0$. $\blacksquare$

---

<a id="3_support/2_counting::lem::decay"></a>`lem::decay` << [def::flags](#3_support/2_counting::def::flags), [3_support/1_subspaces::as::natural](1_subspaces.md#3_support/1_subspaces::as::natural)

**Lemma (Probability of a surviving flag).**
Fix the entire input. For each oriented edge the probability that either flag at $(b,\lceil b/2\rceil)$ is nonzero is at most $1/1000$.

**Proof.**
Up to depth $b$ the recursion explores a tree by the girth bound. Condition on the two incoming subtrees, which determine the incoming flags and leave all three incidence variables at the current vertex independent with their original laws.

For one column level let $D_f,D_h$ be the two incoming spaces, of dimensions $r,t$. Write $N_e$ for their transported sum. We show

$$
                \mathbb E\dim(C_e\cap N_e)\le p_0(r+t),
                  \qquad p_0=3\sqrt{\varepsilon}.
$$

If $e$ comes last or first, then $N_e$ has the form $G_e^{-1}D$ or $Y_eG_e^{-1}D$ respectively, where $D$ depends only on the other two incidences and has dimension at most $r+t$. Since $Y_e$ preserves $C_e$, [walk](1_subspaces.md#3_support/1_subspaces::lem::walk) gives a bound $2\varepsilon(r+t)$.

In the order $f,e,h$ the formula is instead

$$
 N_e=U+Y_e W,\qquad U=G_e^{-1}G_fY_f^{-1}D_f,\quad W=G_e^{-1}G_hD_h .
$$

Modulo $C_e$ this has the same image as $U+W$. Its dimension exceeds that of $U+W$ by at most $\dim(U\cap W)$, so

$$
 \dim(C_e\cap N_e)\le\dim(C_e\cap(U+W))+\dim(U\cap W).
$$

For the first term condition on $G_f,G_h$ and average over $G_e$. For the second cancel $G_e^{-1}$ and average over $G_f$ with $G_h$ fixed. The expected sum is at most $2\varepsilon(r+t)+2rt/a$. If $r+t\le\sqrt\varepsilon a$, use $2rt/a\le(r+t)\sqrt\varepsilon/2$. Otherwise $\dim C_e\le\varepsilon a<\sqrt\varepsilon(r+t)$.

For rows transpose and reverse the order, replacing $Y_e,G_e$ by $Y_e^{\mathsf T},G_e^{-\mathsf T}$. The new prefix matrix is $B_e^{\mathsf T}$, and the dual walk has the same estimate. Thus the maximum $d_{l,j}$ of the expected dimensions of $M_e(l,j)$ over edges and sides satisfies

$$
 \begin{aligned}
 d_{l,j}&\le 2d_{l-1,j}+2p_0 d_{l-1,j-1}\qquad(1\le j\le l),\\
 d_{l,j}&\le a 2^l\binom lj p_0^j\qquad(0\le j\le l)
 \end{aligned}
$$

by induction. The probability in the statement is at most $2a(4\sqrt{p_0})^b<1/1000$ since $4\sqrt{p_0}<1/2$. $\blacksquare$

---

<a id="3_support/2_counting::thm::count"></a>`thm::count` << [def::observations](#3_support/2_counting::def::observations), [3_support/1_subspaces::as::natural](1_subspaces.md#3_support/1_subspaces::as::natural)

**Theorem (Small-support count).**
Under the assumptions on $A$,

$$
                     \log |A|\le\tfrac34 H(3s+6t_0)+2 .
$$

**Proof.**
Fix one orientation for each of the $n$ edges. For each input mark an edge if either of its two terminal flags survives. By [decay](#3_support/2_counting::lem::decay) the expected number of marks is at most $n/1000$ for each input. Averaging over inputs and applying Markov's inequality, fix the conjugators so that at least half the inputs have at most $n/10$ marks. Some common set of marks occurs for at least $|A|^n/2^{n+1}$ such inputs.

Within this class the $2n/3$ vertex products determine every unmarked input by [recovery](#3_support/2_counting::lem::recovery). Hence

$$
            |A|^n/2^{n+1}\le |B_{3s+6t_0}|^{2n/3}|A|^{n/10}.
$$

Take logarithms and use $(2/3)/(9/10)<3/4$. $\blacksquare$

---

<a id="3_support/2_counting::cor::low_support"></a>`cor::low_support` << [3_support/1_subspaces::as::natural](1_subspaces.md#3_support/1_subspaces::as::natural), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Corollary (A short centralizer from small support).**
Suppose $\log|P|\le X$, $X$ is sufficiently large, $H(1)\ge100$ and $H(X^{10})\le H(1)\log X$. If $B_1$ contains a nonidentity element of support at most $\delta a$, some $x$ large in support satisfies

$$
             \log|C_P(x)\cap B_{X^{10}}|\ge H(1)/8 .
$$

**Proof.**
Take $x$ from [amplify](1_subspaces.md#3_support/1_subspaces::lem::amplify). Start at $b=a(1+2t_0)$ and successively multiply by $20$. Some step with $20b\le X^{10}$ has $H(20b)\le1.1H(b)$. Indeed $a\le X$, so the starting radius is $O(X^5)$ and there is room for more than $\log\log X/\log(1.1)$ steps.

As $g$ ranges over $B_b$, the commutators $[x,g]$ lie in $B_{4b}$ with support at most $2p(x)\le4\delta a<2^{-16}a$. By [count](#3_support/2_counting::thm::count) the log size of their image is at most

$$
              \tfrac34 H(12b+6t_0)+2\le\tfrac34 H(20b)+2.
$$

In each fiber, left multiplication by the inverse of a fixed member embeds it in $C_P(x)\cap B_{2b}$. Subtracting the last bound from $H(b)$ leaves at least $H(b)/8$. $\blacksquare$
