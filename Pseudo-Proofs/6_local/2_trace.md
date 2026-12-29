---
namespace: 6_local/2_trace
imports:
  - ../1_foundations/1_notation.md
  - 1_averages.md
---

# A uniform trace gap on a subspace

A model that separates elements in operator norm can concentrate their movement in a small part of the space. We repeatedly test a spectral subspace. A failed test yields a shorter Hilbert–Schmidt displacement, with a controlled increase in the ball radius. All traces are ordinary matrix traces<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>.

---

<a id="6_local/2_trace::def::trace_gap"></a>`def::trace_gap` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Normalized trace gap).**
A local unitary model $\sigma$ of dimension $p$ on $\Omega$ has trace gap $\gamma>0$ if

$$
           p^{-1}\operatorname{Re}\operatorname{tr}\sigma(x)
                        \le1-\gamma\qquad(1\ne x\in\Omega).
$$

We call the bound with $p^{-1}|\operatorname{tr}\sigma(x)|$ in place of the real part an absolute trace gap.

---

<a id="6_local/2_trace::as::tests"></a>`as::tests` << [6_local/1_averages::as::averaging](1_averages.md#6_local/1_averages::as::averaging), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Assumption (Simultaneous commutator tests).**
Use the data of [averaging](1_averages.md#6_local/1_averages::as::averaging), so $k=10^{12}$, $R\ge sX^{10k}$, $\log|V_R|\le X$ and $d\le X^3$. Assume $V_s\ne\{1\}$ and

$$
        \min_{|\lambda|=1}\|\pi(w)-\lambda I\|
                 \ge 5\cdot10^{-5}\qquad(1\ne w\in V_R).
$$

For any $x_1,\ldots,x_k,z\in V_R\setminus\{1\}$, allowing repetitions, require that some $g\in V_{X^{4k}}$ satisfy $[x_i,z^g]\ne1$ for at least $k/24$ indices. Only this local requirement is made on the group action.

---

<a id="6_local/2_trace::lem::failed_cut"></a>`lem::failed_cut` << [as::tests](#6_local/2_trace::as::tests), [6_local/1_averages::as::averaging](1_averages.md#6_local/1_averages::as::averaging), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (A commutator small on the chosen subspace).**
Let $v$ be as in [short_average](1_averages.md#6_local/1_averages::lem::short_average). Take $1\ne w\in V_t$, with $t\ge1$ and $20J(t+v)\le R$. Set

$$
             W=\pi(w),\qquad D=W-I,\qquad r=\|D\|_2^2 .
$$

Then $r\ge10^{-12}$. Suppose that $P$ is an orthogonal projection with

$$
  p=\operatorname{rank}P\le r/\eta,\qquad
  \|PW-WP\|_2^2\le10^{-20}r,\qquad
  \max_{g\in V_l}\|\pi(g)P-P\pi(g)\|\le X^{-980}.
$$

If $p=0$ or some $1\ne y_0\in V_s$ has $|\operatorname{tr}(P\pi(y_0))|>(1-10^{-36})p$, then there exists $1\ne z\in V_{2t+2l}$ such that, for every $h\in V_l$,

$$
 \begin{gathered}
     U=\pi(h)(\pi(z)-I)\pi(h)^*,\qquad
     \|U\|\le2,\qquad \|U\|_2^2\le4r+X^{-900},\\
                 \|UP\|_2^2=\|PU\|_2^2\le10^{-14} r .
 \end{gathered}
$$

**Proof.**

The lower bound on $r$ follows from the operator separation and the inequality $\|D\|_2\ge\|D\|$. When $p=0$ take any nonidentity $y_0\in V_s$. In either case there is $|\alpha|=1$ with

$$
 \begin{aligned}
     \|(\pi(y_0)-\alpha I)P\|_2^2
       &=2p-2|\operatorname{tr}(P\pi(y_0))|\\
       &\le10^{-35}p\le10^{-23}r .
 \end{aligned}
$$

Indeed, expansion of the square gives the first equality on choosing the phase of the trace, with any phase allowed for trace zero. Apply [tests](#6_local/2_trace::as::tests) to $k$ copies of $w$ and to $y_0$. This gives $g\in V_{X^{4k}}$ such that $y=y_0^g$ does not commute with $w$. We have $y\in V_l$ since $s+2X^{4k}\le l$. Put $V=\overline\alpha\,\pi(y)$. Moving $P$ past $\pi(g)^*$ and using the product error gives

$$
   \|(V-I)P\|_2\le 10^{-23/2}\sqrt r+
           2\sqrt d\,\big(X^{-980}+X^{-1000}\big)
                         \le 10^{-11}\sqrt r .
$$

Take $z=[w,y]$ and set $Z=\pi(z)-I$. The scalar multiplying $\pi(y)$ cancels in the commutator. Hence

$$
 \begin{aligned}
      Z&=(DV-VD)W^*V^*+E\\
       &=W(V-I)W^*V^*+(V^*-I)+E,\qquad
                       \|E\|\le3X^{-1000}.
 \end{aligned}
$$

The first line yields $\|Z\|_2\le2\sqrt r+3\sqrt d X^{-1000}$. Since $r\le4d$ and $d\le X^3$, squaring gives $\|Z\|_2^2\le4r+X^{-900}$.

In the second line multiply by $P$ on the right. Replacing $V^*P$ by $P$ costs at most $2\|(V-I)P\|_2$, since $V^*-I=-V^*(V-I)$. Moving $P$ through $W^*$ costs at most $2\|PW-WP\|_2$. The two terms still involving $V-I$ or $V^*-I$ each cost at most $\|(V-I)P\|_2$. Consequently

$$
            \|ZP\|_2\le 2\|PW-WP\|_2+4\|(V-I)P\|_2+
                                        3\sqrt d\,X^{-1000}.
$$

For $h\in V_l$, moving $P$ through $\pi(h)^*$ costs at most $2\sqrt d X^{-980}$ more. The resulting bound is less than $10^{-7}\sqrt r$. The matrix $U$ is normal, so $\|PU\|_2^2=\operatorname{tr}(P UU^*)=\operatorname{tr}(P U^*U)=\|UP\|_2^2$. Unitary conjugation preserves both norms, and $\|Z\|\le2$. $\blacksquare$

---

<a id="6_local/2_trace::lem::displacement_step"></a>`lem::displacement_step` << [as::tests](#6_local/2_trace::as::tests), [6_local/1_averages::as::averaging](1_averages.md#6_local/1_averages::as::averaging), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Halving squared displacement).**
Take $v$ from [short_average](1_averages.md#6_local/1_averages::lem::short_average). Let $1\ne w\in V_t$ with $t\ge1$ and $20J(t+v)\le R$. Write $r=\|\pi(w)-I\|_2^2$. At least one of the following holds.

- There is a nonzero orthogonal projection $P$ of rank $p\le r/\eta$ with

  $$
     \max_{u\in V_l}\|\pi(u)P-P\pi(u)\|\le X^{-980},
       \qquad |\operatorname{tr}(P\pi(y))|\le(1-10^{-36})p
                                        \quad(1\ne y\in V_s).
  $$

- There exists $1\ne w'\in V_{20J(t+v)}$ with $\|\pi(w')-I\|_2^2\le r/2$.

**Proof.**

1. **Selecting conjugates.** Put $W=\pi(w)$ and $D=W-I$. Apply [interleaved_average](1_averages.md#6_local/1_averages::lem::interleaved_average) with $B=DD^*$ and then [spectral_block](1_averages.md#6_local/1_averages::lem::spectral_block) to $M=\mathbb E\,LBL^*$. Write $F=I-P$. If the first conclusion fails, [failed_cut](#6_local/2_trace::lem::failed_cut) applies to this $P$ and gives $z\ne1$. We have $r\ge10^{-12}$.

   Take independent copies $L_1,\ldots,L_k$ of $L$ with corresponding group elements $g_i$. Set

   $$
     D_i=L_i D L_i^*,\qquad B_i=F D_iD_i^* F,\qquad
                         S=\sum_{i=1}^k B_i .
   $$

   Each $D_i$ is normal. The $B_i$ are positive, with $\|B_i\|\le4$, $\operatorname{tr}B_i\le r$ and $\mathbb E B_i=FMF\preceq2\eta I$. In particular $\operatorname{tr}(B_i^2)\le4r$. For $i\ne j$, independence gives

   $$
        \mathbb E\operatorname{tr}(B_i B_j)
           =\operatorname{tr}\big((\mathbb E B_i)(\mathbb E B_j)\big)
           \le2\eta r .
   $$

   Thus $\mathbb E\operatorname{tr} S^2\le 4kr+2\eta k(k-1)r\le6kr$. Fix a realization with $\|S\|_2^2\le6kr$.

2. **One conjugator and two estimates.** Apply [tests](#6_local/2_trace::as::tests) to $w^{g_1},\ldots,w^{g_k}$ and $z$. Their radii are at most $t+2J(t+v)$ and $2t+2l$, both at most $R$. There is $h\in V_{X^{4k}}\subseteq V_l$ such that at least $k/24$ of the commutators $[w^{g_i},z^h]$ are nonidentity. Write $U=\pi(h)(\pi(z)-I)\pi(h)^*$. For the first sum below split $U=FU+PU$ in each $D_i U$. For the second split $U=UF+UP$ in each $U D_i$. Normality gives $F D_i^*D_i F=B_i$ as well. Hence

   $$
     \begin{aligned}
       \sum_i\|D_iU\|_2^2
        &\le2\operatorname{tr}(UU^* S)+8k\|PU\|_2^2
          \le20\sqrt{k}\,r+8\cdot10^{-14}kr,\\
       \sum_i\|UD_i\|_2^2
        &\le2\operatorname{tr}(U^*U S)+8k\|UP\|_2^2
          \le20\sqrt{k}\,r+8\cdot10^{-14}kr .
     \end{aligned}
   $$

   Indeed, the trace terms without the factor two are bounded by $\|S\|_2\|U\|\|U\|_2\le\sqrt{6kr}\cdot 2\sqrt{4r+X^{-900}}<10\sqrt k\,r$. The bounds on $PU$ and $UP$ hold for the chosen $h$ by [failed_cut](#6_local/2_trace::lem::failed_cut). Therefore

   $$
       \sum_i\|D_iU-UD_i\|_2^2
             \le(80/\sqrt k+32\cdot10^{-14})kr<10^{-4}kr .
   $$

   Some $i$ with $[w^{g_i},z^h]\ne1$ has $\|D_iU-UD_i\|_2^2\le24\cdot10^{-4}r$.

3. **Returning to the group.** Take $w'=[w^{g_i},z^h]$. All its partial products, including those in the expressions for $g_i$ and $z$, belong to the model domain. Indeed the sum of the individual radius bounds is at most

   $$
             2\big(t+2J(t+v)\big)+2(2t+4l)\le20J(t+v).
   $$

   The two matrices $D_i+I$ and $U+I$ are unitary. Their additive commutator is $D_iU-UD_i$. Multiplying it on the right by their two adjoints in order gives their multiplicative commutator minus $I$. Replacing each $L_i$ in that product by $\pi(g_i)$ costs at most $2J X^{-1000}$ per occurrence. The product rule costs at most $12X^{-1000}$ more for the word on $g_i,w,h,z$ and their inverses. Thus

   $$
       \|\pi(w')-I\|_2
        \le\sqrt{24\cdot10^{-4}r}+(8J+12)\sqrt d\,X^{-1000}
        \le\sqrt{r/2},
   $$

   using $r\ge10^{-12}$. This proves the second conclusion. $\blacksquare$

---

<a id="6_local/2_trace::thm::trace_gap"></a>`thm::trace_gap` << [as::tests](#6_local/2_trace::as::tests), [6_local/1_averages::as::averaging](1_averages.md#6_local/1_averages::as::averaging), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [def::trace_gap](#6_local/2_trace::def::trace_gap)

**Theorem (A compressed model with an absolute trace gap).**
Under the simultaneous commutator [tests](#6_local/2_trace::as::tests) and the [averaging](1_averages.md#6_local/1_averages::as::averaging) assumptions, there is a local unitary model on $V_s$ of dimension at most $3d$, error at most $10X^{-1000}$ and absolute trace gap $10^{-36}/4$. It retains operator distance at least $5\cdot10^{-5}$ from every unit scalar at all nonidentity elements.

More precisely, the model is the direct sum of $\pi|_{V_s}$ and $\lceil d/p\rceil$ copies of the polar compression to a single projection $P$ of rank $p>0$ with $\|[P,\pi(x)]_{\rm add}\|\le X^{-980}$ on $V_s$. Here $[A,B]_{\rm add}=AB-BA$.

**Proof.**

1. **Iteration.** Start with any $1\ne x\in V_s$. Apply [displacement_step](#6_local/2_trace::lem::displacement_step) starting at $w=x$ and $t=s$. Whenever the projection is unavailable, pass to $w'$, halving the squared displacement.

   Let $m=\lceil30\log(2X)\rceil$. The radius update $t'=20J(t+v)$ satisfies $t'+v\le40J(t+v)$. The largest radius needed through $m$ steps is at most

   $$
       (40J)^m(s+v)\le X^{7000}(s+v)\le s X^{5k}< R .
   $$

   Here $30\log(40J)<6400$ and $v\le l X^{1500}\le2sX^{4k+1510}$. If all $m$ steps halved the squared displacement, the final nonidentity element would have squared distance to $I$ at most $4d\,2^{-m}<10^{-10}$. This contradicts separation in operator norm. Thus a projection as asserted is returned.

2. **Compression.** The returned projection $P$ has rank $1\le p\le d$, commutes with $\pi(y)$ up to $X^{-980}$ for $y\in V_s$ and satisfies

   $$
               |\operatorname{tr}(P\pi(y))|\le(1-10^{-36})p
                                        \qquad(1\ne y\in V_s).
   $$

   Apply [polar](../1_foundations/1_notation.md#1_foundations/1_notation::lem::polar) on $V_s$ with commutator bound $X^{-980}$. The model $\sigma$ has error at most $X^{-1000}+4X^{-1960}$ and absolute trace gap at least $10^{-36}-X^{-1960}\ge10^{-36}/2$, since the normalized trace changes by at most the operator norm error.

3. **Scalar separation.** Take the direct sum of $\pi$ restricted to $V_s$ and $\lceil d/p\rceil$ copies of $\sigma$. The first summand preserves the scalar separation. The compressed summands occupy at least half the dimension, giving the stated absolute gap by the triangle inequality. The total dimension is at most $3d$, and the product error is bounded by the largest summand error. $\blacksquare$

---

<a id="6_local/2_trace::cor::realization"></a>`cor::realization` << [as::tests](#6_local/2_trace::as::tests), [def::trace_gap](#6_local/2_trace::def::trace_gap), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Corollary (Realization inside a true representation).**
Assume the simultaneous tests and suppose $\pi$ is the polar compression of a unitary representation $U$ to $E$, with $\|[E,U_x]_{\rm add}\|\le \xi<1$ on $V_R$. The output model $\tau$ of [trace_gap](#6_local/2_trace::thm::trace_gap) can be placed on the range of a projection $\Pi$ in a direct sum $\widehat U$ of copies of $U$, so that for $x\in V_s$,

$$
 \|[\Pi,\widehat U_x]_{\rm add}\|\le 2\xi+X^{-980},\qquad
 \|\Pi\widehat U_x\Pi-\tau(x)\|\le\xi^2+X^{-1960}.
$$

In the second expression extend the model by zero. The first commutator has rank at most $2\operatorname{rank}\Pi$.

**Proof.**
By [polar](../1_foundations/1_notation.md#1_foundations/1_notation::lem::polar), the first compression differs from $\pi(x)$ by at most $\xi^2$. Extend the second projection $P$ by zero outside $E$. The block $(I-P)U_xP$ has a part outside $E$ of norm at most $\xi$ and a part in $E-P$ of norm at most $X^{-980}+\xi^2$. Apply the same estimate to the inverse for the other block. The norm of the commutator is the larger of the two norms.

The compression $PU_xP$ differs from $P\pi(x)P$ by at most $\xi^2$. A second use of [polar](../1_foundations/1_notation.md#1_foundations/1_notation::lem::polar) adds at most $X^{-1960}$. Take the direct sum of $E$ and the prescribed copies of $P$. Operator norm takes the maximum over summands. Each of the two terms of the commutator has rank at most the rank of $\Pi$. $\blacksquare$
