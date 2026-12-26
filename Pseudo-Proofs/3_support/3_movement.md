---
namespace: 3_support/3_movement
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - 1_subspaces.md
---

# Movement in a local unitary model

We will bound the Hilbert–Schmidt movement of each letter from below and find one state that separates all letters from scalars. Both estimates follow by constructing nonidentity words of successively smaller movement.

---

<a id="3_support/3_movement::as::local"></a>`as::local` << [3_support/1_subspaces::as::natural](1_subspaces.md#3_support/1_subspaces::as::natural), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Assumption (Local data).**
Fix a sufficiently large absolute integer $k$, then take $X$ sufficiently large in terms of $k$. Assume $\log|P|\le X$. On $B_{X^{10k}}$ let $\pi$ be a local unitary model of dimension $d\le X^3$ and error at most $X^{-1000}$ with

$$
                   \|\pi(x)-I\|\ge10^{-5}\quad(x\ne1).
$$

The implied constants below are independent of $k$ once $X$ is sufficiently large. Write $x^g=gxg^{-1}$.

---

<a id="3_support/3_movement::lem::cut"></a>`lem::cut` << [as::local](#3_support/3_movement::as::local), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (A projection for one word).**
Put $\ell=X^{4k}$ and $J=k^8$. Fix a nonidentity word $w$ of length $t\le X^{9k}$ and set

$$
        W=\pi(w),\qquad D=W-I,\qquad r=\|D\|_2^2 .
$$

There are a distribution of words $g$ of length at most $J(t+X^{4k+1500})$ and an orthogonal projection $E$ such that, for $F=I-E$,

$$
 \begin{aligned}
 \operatorname{rank}E&\le kr,\qquad
 \max_{h\in B_\ell}\|[E,\pi(h)]_{\rm add}\|\le X^{-980},\\
 \|[E,W]_{\rm add}\|_2^2&\ll r/k^2,\\
 \mathbb E_g F\pi(g)DD^*\pi(g)^* F&\le (3/k) F .
 \end{aligned}
$$

Here $[A,B]_{\rm add}=AB-BA$.

**Proof.**
Choose $v$ a positive multiple of $\ell$ at most $\ell X^{1500}$ with $|B_{v+\ell}|\le(1+X^{-1000})|B_v|$. Otherwise multiplying the strict reverse inequalities contradicts $\log|P|\le X$. Write

$$
                \mathcal M(A)=\mathbb E_{g\in B_v}\pi(g)A\pi(g)^* .
$$

The uniform law on $B_v$ changes in total variation by at most $X^{-1000}$ under left translation by any $h\in B_\ell$. Using the model error twice gives

$$
              \|[\mathcal M(A),\pi(h)]_{\rm add}\|
                       \ll X^{-1000}\|A\|.
$$

Start with $M_0=\mathcal M(DD^*)$ and take

$$
             M_{j+1}=\mathcal M((M_j+WM_jW^*)/2).
$$

These matrices are positive, of trace $r$ and norm at most four. Since $\mathcal M$ contracts the Hilbert–Schmidt norm, the parallelogram identity gives

$$
        \|M_j\|_2^2-\|M_{j+1}\|_2^2\ge\tfrac14\|[M_j,W]_{\rm add}\|_2^2 .
$$

As $\|M_0\|_2^2\le4r$, some $M=M_j$ with $j<J$ has $\|[M,W]_{\rm add}\|_2^2\le16r/J$.

For $s\in[1/k,2/k]$ let $E_s$ project onto eigenvalues of $M$ above $s$. In an eigenbasis with eigenvalues $\alpha_i$,

$$
 \begin{aligned}
 \int_{1/k}^{2/k}\|[E_s,W]_{\rm add}\|_2^2\,ds
 &\le\sum_{\max(\alpha_i,\alpha_j)\ge1/k}|W_{ij}|^2|\alpha_i-\alpha_j|\\
 &\le \sqrt{2kr}\,\|[M,W]_{\rm add}\|_2 .
 \end{aligned}
$$

At most $kr$ rows and as many columns meet the eigenvalue threshold, each of squared norm one. Excluding cuts within $X^{-10}$ of the spectrum removes length at most $2dX^{-10}$. On the remainder some $E=E_s$ has squared commutator norm with $W$ at most $O(r k^{3/2}/\sqrt J)$. For short $h$, divide entries of $[M,\pi(h)]_{\rm add}$ across the cut by the eigenvalue differences, losing at most $d X^{10}$ in operator norm. This gives the stated short commutator bound.

Finally $FMF\le(2/k)F$. The recursion expresses $M$ as an average of exact conjugations of $DD^*$ by products of at most $J$ model images of words in $B_v$ and at most $J$ copies of $W$. Replacing each product by the image of the corresponding word costs $O(JX^{-1000})$ in operator norm. These words and their prefixes fit the stated length, proving the last assertion. $\blacksquare$

---

<a id="3_support/3_movement::lem::shrink"></a>`lem::shrink` << [as::local](#3_support/3_movement::as::local), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (One contraction).**
For $w,t,r,E$ as in [cut](#3_support/3_movement::lem::cut), suppose some $1\ne y_0\in B_2$ and unit scalar $\lambda$ satisfy

$$
                  \|(\pi(y_0)-\lambda I)E\|_2\le k^{-2}\sqrt r .
$$

Then there is a nonidentity word $w'$ of length at most $20k^8(t+X^{4k+1500})$ with

$$
                        \|\pi(w')-I\|_2^2\le r/2 .
$$

**Proof.**
By [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) conjugate $y_0$ by a word of length at most $\lceil2X\rceil$ to get $y$ with $z=[w,y]\ne1$. Put $V=\bar\lambda\pi(y)$, $Z=\pi(z)-I$. Since $E$ nearly commutes with short words and $r\ge10^{-10}$, we have $\|(V-I)E\|_2\le2k^{-2}\sqrt r$. The group commutator differs from the additive commutator times a unitary only by the model error. Hence

$$
     \|Z\|_2\le 2\sqrt r+O(X^{-990}),\qquad
     \|ZE\|_2\le 2\|(V-I)E\|_2+2\|[E,W]_{\rm add}\|_2+O(X^{-990}).
$$

For the second estimate use $WVW^*V^*-I=WV W^*(V^*-I)+W(V-I)W^*$ and commute $E$ past $W^*$ in the last term. Phases cancel. Thus for any $h\in B_\ell$, the normal matrix $U=\pi(h)Z\pi(h)^*$ satisfies

$$
      \|U\|\le2,\quad \|U\|_2^2\le5r,\quad
      \|EU\|_2^2=\|UE\|_2^2\ll r/k^2 .
$$

Independently draw $k$ conjugators $g_i$ from the projection lemma. Put

$$
 D_i=\pi(g_i)D\pi(g_i)^*,\quad B_i=F D_iD_i^*F,\quad L=\sum_i B_i .
$$

The $D_i$ are normal. Since $0\le B_i\le4I$, $\operatorname{tr}B_i\le r$ and $\mathbb E B_i\le3I/k$, independence gives

$$
                \mathbb E\|L\|_2^2\le4kr+3k(k-1)r/k\le7kr .
$$

Fix draws with $\|L\|_2^2\le7kr$. For the list $w^{g_i}$ and the element $z$ apply [simultaneous](../1_foundations/3_classical.md#1_foundations/3_classical::lem::simultaneous). Some $h$ of length at most $a^{4k}\le\ell$ makes at least $k/3$ commutators $[w^{g_i},z^h]$ nonidentity. Use this $h$ in $U$.

Split at $I=F+E$. By normality and Hilbert–Schmidt Cauchy–Schwarz,

$$
 \begin{aligned}
 \sum_i\|D_i U\|_2^2&\le2\operatorname{tr}(UU^* L)+8k\|EU\|_2^2\ll\sqrt k\,r,\\
 \sum_i\|U D_i\|_2^2&\le2\operatorname{tr}(U^*U L)+8k\|UE\|_2^2\ll\sqrt k\,r .
 \end{aligned}
$$

Indeed $\|UU^*\|_2\le2\|U\|_2$. Some nonidentity commutator thus has $\|[D_i,U]_{\rm add}\|_2^2\ll r/\sqrt k$. This is at most $r/4$ for our choice of $k$. Multiplication in the model costs $O(\sqrt d X^{-1000})$ in Hilbert–Schmidt norm, using a bounded number of factors. This gives the claimed bound for the commutator $w'$. Its length is at most

$$
       2\big(t+2J(t+X^{4k+1500})\big)+2(2t+4\ell),
$$

within the asserted limit. All prefixes also fit in the model. $\blacksquare$

---

<a id="3_support/3_movement::thm::movement"></a>`thm::movement` << [as::local](#3_support/3_movement::as::local), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Theorem (Two movement bounds).**
With the same absolute $k$,

$$
 \min_{1\ne x\in B_1}\|\pi(x)-I\|_2^2\ge k^{-3}\sqrt{H(1)},
 \qquad T(B_1)\le 1-k^{-8}.
$$

**Proof.**
For either failed bound we will iterate [shrink](#3_support/3_movement::lem::shrink) for $\lceil30\log X\rceil$ steps, starting at a nonidentity letter. The lengths stay below

$$
           (40k^8)^{\lceil30\log X\rceil}(1+X^{4k+1500})\le X^{9k}
$$

for $k$ sufficiently large. Halving the squared norm from at most $4d$ this many times contradicts separation. It remains to supply the input to each contraction.

**Small movement of one letter.** Start with a letter violating the first bound. At every step $r<k^{-3}\sqrt{H(1)}$, so $m=\operatorname{rank}E\le kr<k^{-2}\sqrt{H(1)}$ by [cut](#3_support/3_movement::lem::cut). The compressions $E\pi(x)E$ for $x\in B_1$ are in the operator norm unit ball on $m$ dimensions. By disjoint translates of balls of radius $k^{-4}/2$, at most

$$
                 (1+2k^4)^{2m^2}<e^{H(1)}
$$

can have pairwise distances greater than $k^{-4}$. For two different letters $x,x'$ at most that far apart, take $y_0=x^{-1}x'$. Their off-diagonal blocks have norm at most $X^{-980}$ by the projection lemma. Hence

$$
            \|(\pi(y_0)-I)E\|_2
                \le (k^{-4}+3X^{-980})\sqrt m\le k^{-2}\sqrt r .
$$

This also covers $E=0$.

**Failure of a common state.** Start with any nonidentity letter. Failure of the second bound implies the existence of a distribution on nonidentity letters $y$ and unit scalars $\lambda$ with

$$
 \mathbb E(\pi(y)-\lambda I)^*(\pi(y)-\lambda I)\le 2k^{-8} I .
$$

Indeed the convex hull of the displayed integrands is compact. If it missed the matrices below $2k^{-8} I$, strict separation from this closed downward cone translate would give a nonzero positive semidefinite separating functional. Normalize it to a state $\rho$. Minimizing over the phase would yield $2-2|f_\rho(y)|>2k^{-8}$ for every $y$, a contradiction.

Pair the average with the projection $E$ at each step. Some pair has squared norm on $E$ at most $2k^{-8}\operatorname{rank}E\le2k^{-7} r$, sufficient for contraction. This proves both bounds. $\blacksquare$
