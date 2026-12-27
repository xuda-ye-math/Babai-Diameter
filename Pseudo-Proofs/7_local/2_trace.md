---
namespace: 7_local/2_trace
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - 1_averages.md
---

# A uniform trace gap on a subspace

A model that separates elements in operator norm can concentrate their movement in a small part of the space. We repeatedly test a spectral subspace. A failed test yields a shorter Hilbert–Schmidt displacement, with a controlled increase in the ball radius. All traces are ordinary matrix traces<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>.

---

<a id="7_local/2_trace::def::trace_gap"></a>`def::trace_gap` << [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Normalized trace gap).**
A local unitary model $\sigma$ of dimension $p$ on $\Omega$ has trace gap $\gamma>0$ if

$$
           p^{-1}\operatorname{Re}\operatorname{tr}\sigma(x)
                        \le1-\gamma\qquad(1\ne x\in\Omega).
$$

We call the bound with $p^{-1}|\operatorname{tr}\sigma(x)|$ in place of the real part an absolute trace gap.

---

<a id="7_local/2_trace::as::classical_window"></a>`as::classical_window` << [7_local/1_averages::as::averaging](1_averages.md#7_local/1_averages::as::averaging), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)

**Assumption (Separation on a classical group).**
Use the data of [averaging](1_averages.md#7_local/1_averages::as::averaging). The group $G$ is a nonabelian finite classical simple group of sufficiently large natural dimension $a$, and $V_1$ generates $G$. Suppose

$$
                \|\pi(x)-I\|\ge10^{-5}\qquad(1\ne x\in V_R).
$$

We take $X$ large enough that $a\le X$, using $a^2\ll\log|G|$ from [support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support). We apply word length estimates to the alphabet $V_1$. Its word ball of radius $t\ge1$ lies in $V_t$.

---

<a id="7_local/2_trace::lem::failed_cut"></a>`lem::failed_cut` << [as::classical_window](#7_local/2_trace::as::classical_window), [7_local/1_averages::as::averaging](1_averages.md#7_local/1_averages::as::averaging), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (A commutator small on the chosen subspace).**
Let $v$ be as in [short_average](1_averages.md#7_local/1_averages::lem::short_average). Take $1\ne w\in V_t$, with $t\ge1$ and $20J(t+v)\le R$. For $|\lambda|=1$ set

$$
             W=\pi(w),\qquad D=W-\lambda I,\qquad r=\|D\|_2^2 .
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

As $G$ is centerless and $V_1$ generates it, some $b\in V_1$ fails to commute with $w$. The expression for the group commutator as a product of four matrices gives

$$
      10^{-5}\le\|\pi([w,b])-I\|
       \le\|D\pi(b)-\pi(b)D\|+3X^{-1000}
       \le 2\sqrt r+3X^{-1000} .
$$

This proves the lower bound on $r$. When $p=0$, take any nonidentity $y_0\in V_1$. In either case there is $|\alpha|=1$ with

$$
 \begin{aligned}
     \|(\pi(y_0)-\alpha I)P\|_2^2
       &=2p-2|\operatorname{tr}(P\pi(y_0))|\\
       &\le10^{-35}p\le10^{-23}r .
 \end{aligned}
$$

Indeed, expansion of the square gives the first equality on choosing the phase of the trace, with any phase allowed for trace zero. Use [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) to take $g\in V_{\lceil2X\rceil}$ such that $y=g y_0 g^{-1}$ does not commute with $w$. We have $y\in V_l$ since $s+2\lceil2X\rceil\le l$. Put $V=\overline\alpha\,\pi(y)$. Moving $P$ past $\pi(g)^*$ and using the product error gives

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

<a id="7_local/2_trace::lem::displacement_step"></a>`lem::displacement_step` << [as::classical_window](#7_local/2_trace::as::classical_window), [7_local/1_averages::as::averaging](1_averages.md#7_local/1_averages::as::averaging), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Halving squared displacement).**
Take $v$ from [short_average](1_averages.md#7_local/1_averages::lem::short_average). Let $1\ne w\in V_t$ with $t\ge1$ and $20J(t+v)\le R$. Fix $|\lambda|=1$, and write $r=\|\pi(w)-\lambda I\|_2^2$. At least one of the following holds.

- There is a nonzero orthogonal projection $P$ of rank $p\le r/\eta$ with

  $$
     \max_{u\in V_l}\|\pi(u)P-P\pi(u)\|\le X^{-980},
       \qquad |\operatorname{tr}(P\pi(y))|\le(1-10^{-36})p
                                        \quad(1\ne y\in V_s).
  $$

- There exists $1\ne w'\in V_{20J(t+v)}$ with $\|\pi(w')-I\|_2^2\le r/2$.

**Proof.**

1. **Selecting conjugates.** Put $W=\pi(w)$ and $D=W-\lambda I$. Apply [interleaved_average](1_averages.md#7_local/1_averages::lem::interleaved_average) with $B=DD^*$ and then [spectral_block](1_averages.md#7_local/1_averages::lem::spectral_block) to $M=\mathbb E\,LBL^*$. Write $F=I-P$. If the first conclusion fails, [failed_cut](#7_local/2_trace::lem::failed_cut) applies to this $P$ and gives $z\ne1$. We have $r\ge10^{-12}$.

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

2. **One conjugator and two estimates.** Apply [simultaneous](../1_foundations/3_classical.md#1_foundations/3_classical::lem::simultaneous) to $w^{g_1},\ldots,w^{g_k}$ and $z$. Repetitions are allowed. There is $h$ of $V_1$-length at most $a^{4k}\le l$ such that at least $k/3$ of the commutators $[w^{g_i},z^h]$ are nonidentity. Write $U=\pi(h)(\pi(z)-I)\pi(h)^*$. For the first sum below split $U=FU+PU$ in each $D_i U$. For the second split $U=UF+UP$ in each $U D_i$. Normality gives $F D_i^*D_i F=B_i$ as well. Hence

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

   Indeed, the trace terms without the factor two are bounded by $\|S\|_2\|U\|\|U\|_2\le\sqrt{6kr}\cdot 2\sqrt{4r+X^{-900}}<10\sqrt k\,r$. The bounds on $PU$ and $UP$ hold for the chosen $h$ by [failed_cut](#7_local/2_trace::lem::failed_cut). Therefore

   $$
       \sum_i\|D_iU-UD_i\|_2^2
             \le(80/\sqrt k+32\cdot10^{-14})kr<10^{-4}kr .
   $$

   Some $i$ with $[w^{g_i},z^h]\ne1$ has $\|D_iU-UD_i\|_2^2\le3\cdot10^{-4}r$.

3. **Returning to the group.** Take $w'=[w^{g_i},z^h]$. All its partial products, including those in the expressions for $g_i$ and $z$, belong to the model domain. Indeed the sum of the individual radius bounds is at most

   $$
             2\big(t+2J(t+v)\big)+2(2t+4l)\le20J(t+v).
   $$

   The two matrices $D_i+\lambda I$ and $U+I$ are unitary. Their additive commutator is $D_iU-UD_i$. Multiplying it on the right by their two adjoints in order gives their multiplicative commutator minus $I$. Replacing each $L_i$ in that product by $\pi(g_i)$ costs at most $2J X^{-1000}$ per occurrence. The product rule costs at most $12X^{-1000}$ more for the word on $g_i,w,h,z$ and their inverses. Thus

   $$
       \|\pi(w')-I\|_2
        \le\sqrt{3\cdot10^{-4}r}+(8J+12)\sqrt d\,X^{-1000}
        \le\sqrt{r/2},
   $$

   using $r\ge10^{-12}$. This proves the second conclusion. $\blacksquare$

---

<a id="7_local/2_trace::thm::trace_gap"></a>`thm::trace_gap` << [as::classical_window](#7_local/2_trace::as::classical_window), [7_local/1_averages::as::averaging](1_averages.md#7_local/1_averages::as::averaging), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [def::trace_gap](#7_local/2_trace::def::trace_gap)

**Theorem (A compressed model with an absolute trace gap).**
Under the classical window assumption, set

$$
       m_*=\min_{\substack{1\ne x\in V_s\\|\lambda|=1}}
                               \|\pi(x)-\lambda I\|_2^2 .
$$

There is an orthogonal projection $P$ of rank $1\le p\le\min(d,10^{12}m_*)$ such that

$$
     \max_{g\in V_l}\|\pi(g)P-P\pi(g)\|\le X^{-980},\qquad
             |\operatorname{tr}(P\pi(y))|\le(1-10^{-36})p
                                    \quad(1\ne y\in V_s).
$$

On $V_s$ the unitary polar factors of the compressions to the range of $P$ give a local model of dimension $p$, error at most $10X^{-1000}$ and absolute trace gap $10^{-36}/2$.

**Proof.**

1. **Iteration.** Start with a minimizing $x,\lambda$, which exist by finiteness and compactness. Use [displacement_step](#7_local/2_trace::lem::displacement_step) with $w=x$ and $t=s$. Whenever the projection is unavailable, pass to $w'$ and use phase one at the next step. Squared displacement is divided by at least two, so every projection returned has rank at most $m_*/\eta$.

   Let $m=\lceil30\log(2X)\rceil$. The radius update $t'=20J(t+v)$ satisfies $t'+v\le40J(t+v)$. The largest radius needed through $m$ steps is at most

   $$
       (40J)^m(s+v)\le X^{7000}(s+v)\le s X^{5k}< R .
   $$

   Here $30\log(40J)<6400$ and $v\le l X^{1500}\le2sX^{4k+1510}$. If all $m$ steps halved the squared displacement, the final nonidentity element would have squared distance to $I$ at most $4d\,2^{-m}<10^{-10}$. This contradicts separation in operator norm. Thus a projection as asserted is returned.

2. **Polar factors.** On the range of $P$ write $T_y=P\pi(y)P$. Both off-diagonal blocks of $\pi(y)$ relative to $P$ have norm at most $X^{-980}$. Consequently for $y,z,yz\in V_s$,

   $$
    \begin{aligned}
       0\preceq I-T_y^* T_y
           &=P\pi(y)^*(I-P)\pi(y)P\preceq X^{-1960} I,\\
       \|T_{yz}-T_yT_z\|
           &\le X^{-1000}+\|P\pi(y)(I-P)\pi(z)P\|
              \le X^{-1000}+X^{-1960}.
    \end{aligned}
   $$

   All singular values of $T_y$ lie between $\sqrt{1-X^{-1960}}$ and one. Its unitary polar factor $\sigma(y)$ differs from $T_y$ by at most $X^{-1960}$. Uniqueness preserves the identity and inversion. In the product estimate the three replacements cost at most $3X^{-1960}$, giving the stated model error. Finally,

   $$
            p^{-1}|\operatorname{tr}\sigma(y)|
              \le p^{-1}|\operatorname{tr}(P\pi(y))|+X^{-1960}
              \le 1-10^{-36}/2\qquad(1\ne y\in V_s).
                            \qquad\blacksquare
   $$
