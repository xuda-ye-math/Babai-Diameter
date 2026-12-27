---
namespace: 11_support/3_probes
imports:
  - 1_counting.md
---

# A common flag from logarithmically many probes

A rank bound on products yields a single flag for an entire alphabet. We minimize a penalized rank at many nearby weights. Comparing these minima gives simultaneous control of the effect of conjugation and of left translation.

---

<a id="11_support/3_probes::def::rectangle"></a>`def::rectangle`

**Definition (Rectangular rank).**
Let $V$ be a vector space of dimension $N$ over a field. For a subspace $W\le V$ write $P_W:V\to V/W$ for the quotient map and $W^\circ\subseteq V^*$ for its annihilator. For $Z\le V^*$ let $Z^\circ$ be the common kernel in $V$. We use the row space of a linear map to mean the image of its dual.

Order pairs $a=(W,U)$ of subspaces by inclusion in both coordinates, allowing arbitrary relative position of $W$ and $U$. Write $\wedge,\vee$ for coordinatewise intersection and sum. Put

$$
    c(a)=\dim W+\dim U,\qquad
    d(a,b)=c(a\vee b)-c(a\wedge b),\qquad
    r_a(g)=\operatorname{rank}\big(P_W(g-I)|_U\big)
                          \quad(g\in\mathrm{GL}(V)).
$$

The function $d$ is a distance invariant under $x(W,U)=(xW,xU)$ for invertible $x$. In one coordinate the distance between $A$ and $B$ is $\dim A+\dim B-2\dim(A\cap B)$. The triangle inequality follows from

$$
       \dim(A\cap C)+\dim(B\cap C)\le\dim C+\dim(A\cap B).
$$

---

<a id="11_support/3_probes::def::weighted_rank"></a>`def::weighted_rank` << [def::rectangle](#11_support/3_probes::def::rectangle)

**Definition (Weighted rectangular rank).**
For an integer $M\ge3$ take $1\le j\le M$ and put

$$
     \beta_j=\frac18+\frac{j}{16M},\qquad
     \beta'_j=\frac18-\frac{j}{16M}.
$$

For any probability distribution $\mu$ supported on a finite subset of $\mathrm{GL}(V)$ set

$$
 \begin{aligned}
    F_j^\mu(a)&=\mathbb E_\mu r_a(g)+\beta_j\dim W+\beta'_j\operatorname{codim}U,
                              \qquad a=(W,U),\\
    f_j(\mu)&=\min_a F_j^\mu(a).
 \end{aligned}
$$

The ranks on a finite list of matrices and the two dimensions have finitely many possible patterns. Thus each minimum is attained, even over an infinite field. On a fixed finite support, $f_j$ is continuous as the minimum of finitely many linear functions of the probabilities.

---

<a id="11_support/3_probes::lem::stable_minima"></a>`lem::stable_minima` << [def::rectangle](#11_support/3_probes::def::rectangle), [def::weighted_rank](#11_support/3_probes::def::weighted_rank)

**Lemma (Stability of the minimizing pairs).**
For the functions in [weighted_rank](#11_support/3_probes::def::weighted_rank), choose a minimizing pair $a_j$ for each $j$. These pairs satisfy $a_{j+1}\le a_j$. For arbitrary pairs $b_j$ one has, averaging uniformly over the indices,

$$
   \mathbb E_j d(a_j,b_j)\le
      \frac{8N}{M}+32M\,\mathbb E_j\big(F_j^\mu(b_j)-f_j(\mu)\big).
$$

**Proof.**
For fixed $g$, the rank $r_a(g)$ is $1$-Lipschitz in $a$. Indeed changing one coordinate by a nested step of dimension one changes rank by at most one. A path through the pairwise intersection has length $d(a,b)$ in these steps. Also,

$$
              r_a(g)=\dim U-\dim\big(U\cap(g-I)^{-1}W\big),
$$

where the inverse denotes a preimage. The subspace in parentheses takes intersections of pairs to intersections and takes a sum of pairs to a subspace containing the sum of their respective subspaces. Its dimension is therefore supermodular, so the rank and each $F_j^\mu$ are submodular.

Write $\Delta_j=F_j^\mu(b_j)-f_j(\mu)$. Since $F_j^\mu-F_{j-1}^\mu=(c-N)/(16M)$, for $j>1$ one obtains

$$
 \begin{aligned}
 \Delta_j
   &\ge F_j^\mu(b_j)-F_j^\mu(b_j\wedge a_{j-1})\\
   &\ge F_j^\mu(b_j\vee a_{j-1})-F_j^\mu(a_{j-1})\\
   &\ge \frac{c(b_j\vee a_{j-1})-c(a_{j-1})}{16M}.
 \end{aligned}
$$

The second inequality is submodularity, and the last uses the minimum for $j-1$. For $j<M$, first subtract the value at $b_j\vee a_{j+1}$ and use the minimum for $j+1$ to obtain

$$
 \Delta_j\ge F_j^\mu(b_j\wedge a_{j+1})-F_j^\mu(a_{j+1})
      \ge \frac{c(a_{j+1})-c(b_j\wedge a_{j+1})}{16M}.
$$

Setting $b_j=a_j$ gives nesting. For $1<j<M$ use $a_{j+1}\le a_j\le a_{j-1}$ in the definition of distance to deduce

$$
       d(a_j,b_j)\le c(a_{j-1})-c(a_{j+1})+32M\Delta_j.
$$

The sum of the differences of $c$ is at most $4N$, and the two endpoint distances together are at most $4N$. Divide by $M$. $\blacksquare$

---

<a id="11_support/3_probes::lem::uniform_pair"></a>`lem::uniform_pair` << [def::rectangle](#11_support/3_probes::def::rectangle), [def::weighted_rank](#11_support/3_probes::def::weighted_rank)

**Lemma (One pair for the whole alphabet).**
Let $\mathcal D\subseteq\mathrm{GL}(V)$ be a finite symmetric set containing $I$, and let $k\ge10$ be an integer. Suppose

$$
        \operatorname{rank}(g-I)\le p\quad(g\in\mathcal D^{k^{16}})
                    \qquad(0\le p\le N).
$$

There is a probability measure $\mu$ on $\mathcal D^{k^{16}}$ and a pair $a=(W,U)$ minimizing one of the functions $F_j^\mu$ of [weighted_rank](#11_support/3_probes::def::weighted_rank) with $M=k^4$, such that

$$
 \dim W+\operatorname{codim} U\le16p,\qquad
        r_a(x)+d(xa,a)\ll N/k^2\quad(x\in\mathcal D).
$$

**Proof.**

1. **Choose a distribution.** With the notation of [weighted_rank](#11_support/3_probes::def::weighted_rank) for $M=k^4$, let $f(\mu)=\mathbb E_j f_j(\mu)$. Let $v_l$ be the maximum of $f(\mu)$ over laws on $\mathcal D^l$, attained by continuity and compactness. The numbers $v_l$ are nondecreasing. They lie between $0$ and $N$ by comparing with the pair $(0,V)$. Summing $v_{l+2}-v_l$ for $1\le l\le k^{16}-2$ gives at most $2N$. Fix such an $l$ with

   $$
                 v_{l+2}-v_l\le4N k^{-16}=\delta.
   $$

   Fix $\mu$ attaining $v_l$ and choose minimizers $a_j=(W_j,U_j)$ as in [stable_minima](#11_support/3_probes::lem::stable_minima). At $(0,V)$ each $F_j^\mu$ is at most $p$. Both weights are at least $1/16$, so $\dim W_j+\operatorname{codim}U_j\le16p$ for every $j$.

2. **Conjugation.** Fix $x\in\mathcal D$. The law $\mu^x$ of $xgx^{-1}$ for $g$ of law $\mu$ satisfies $F_j^{\mu^x}(b)=F_j^\mu(x^{-1}b)$ by changing coordinates. Choose $b_j$ minimizing $F_j$ for $(\mu+\mu^x)/2$, which is supported on $\mathcal D^{l+2}$. Thus

   $$
        \mathbb E_j\left(
             F_j^\mu(b_j)-f_j(\mu)+F_j^\mu(x^{-1}b_j)-f_j(\mu)
                    \right)\le 2\delta.
   $$

   Apply [stable_minima](#11_support/3_probes::lem::stable_minima) to $b_j$ and to $x^{-1}b_j$. By the triangle inequality through $b_j$ and invariance of the distance,

   $$
           \mathbb E_j d(xa_j,a_j)\le 16N/M+64M\delta\ll Nk^{-4}.
   $$

3. **Left translation.** Let $\nu$ be the law of $xg$, $\zeta=k^{-9}$ and $\omega=(1-\zeta)\mu+\zeta\nu$. Take new $b_j$ minimizing $F_j^\omega$. The uniform estimate $|F_j^\omega-F_j^\mu|\le\zeta N$ gives $F_j^\mu(b_j)-f_j(\mu)\le2\zeta N$ by comparison at $a_j$. Consequently

   $$
               \mathbb E_j d(a_j,b_j)\le 8N/M+64M\zeta N\ll Nk^{-4}.
   $$

   Put $D_x(b)=\mathbb E_\mu(r_b(xg)-r_b(g))$. The measure $\omega$ is supported on $\mathcal D^{l+2}$, so

   $$
    \begin{aligned}
      \delta&\ge f(\omega)-f(\mu)\\
             &=\mathbb E_j\big(F_j^\mu(b_j)-f_j(\mu)+\zeta D_x(b_j)\big)\\
             &\ge \zeta\mathbb E_j D_x(b_j).
    \end{aligned}
   $$

   The function $D_x$ is $2$-Lipschitz, by the rank estimate in the proof of [stable_minima](#11_support/3_probes::lem::stable_minima). Hence $\mathbb E_j D_x(a_j)\le\delta/\zeta+O(Nk^{-4})\ll Nk^{-4}$.

4. **Compare the two ranks.** At a fixed $j$ write $(W,U)=a_j$. For each $g$ let $M_g=P_W(g-I)|_U$, with image $C_g\le V/W$ and row space $R_g\le U^*$.

   For $E\le V/W$ enlarge $W$ to the preimage of $E$. This decreases the rank by $\dim(C_g\cap E)$ and increases the penalty by $\beta_j\dim E$. For $F\le U^*$ shrink $U$ to the common kernel of $F$ inside $U$. This decreases the rank by $\dim(R_g\cap F)$ and increases the penalty by $\beta'_j\dim F$. Minimality gives

   $$
      \mathbb E_\mu\dim(C_g\cap E)\le\beta_j\dim E,\qquad
      \mathbb E_\mu\dim(R_g\cap F)\le\beta'_j\dim F.
   $$

   Apply [rank_difference](1_counting.md#11_support/1_counting::lem::rank_difference) to $M_g,M_{x^{-1}}$. Taking $E=C_{x^{-1}}$ and $F=R_{x^{-1}}$, and using $\beta_j+\beta'_j=1/4$, gives

   $$
    \mathbb E_\mu\operatorname{rank}(M_g-M_{x^{-1}})
          \ge\mathbb E_\mu r_{a_j}(g)+\tfrac34 r_{a_j}(x^{-1}).
   $$

   Since $xg-I=x(g-x^{-1})$, the rank $r_{a_j}(xg)$ equals the rank of $P_{x^{-1}W}(g-x^{-1})|_U$. Replacing $x^{-1}W$ with $W$ costs at most $d(xa_j,a_j)$, by the nested steps argument for the quotient space. Thus

   $$
          D_x(a_j)\ge\tfrac34 r_{a_j}(x^{-1})-d(xa_j,a_j).
   $$

   The last two steps and the symmetry of $\mathcal D$ give the uniform estimate

   $$
        \mathbb E_j\big(r_{a_j}(x)+d(xa_j,a_j)\big)\ll N k^{-4}
                                      \qquad(x\in\mathcal D).
   $$

5. **Choose a common index.** Partition the $k^4$ indices into $k^2$ consecutive intervals of size $k^2$. By nesting, the distances between the two endpoints of these intervals sum to at most $2N$. Fix an interval whose endpoint distance is at most $2N/k^2$. Every two pairs in this interval have distance at most this bound. For each $x$ the average in the interval is at most $k^2$ times the overall average, since all summands are nonnegative. Thus some index in the interval gives a sum $O(N/k^2)$ for that $x$.

   Transfer each such estimate to the first index in the fixed interval. The rank term changes by at most the distance of the pairs, and the movement term by at most twice that distance. This proves the claim for a single minimizing pair independent of $x$. $\blacksquare$

---

<a id="11_support/3_probes::thm::linear_probes"></a>`thm::linear_probes` << [def::rectangle](#11_support/3_probes::def::rectangle)

**Theorem (Covering both ends of a flag).**
Let $\mathcal D\subseteq\mathrm{GL}(V)$ be a finite symmetric set containing $I$, and let $k\ge10$ be an integer. Assume $\operatorname{rank}(g-I)\le p$ for all $g\in\mathcal D^{k^{16}}$, with $0\le p\le N$. Then there are $b\le\lceil64\log(2k)\rceil$ matrices $g_1,\ldots,g_b\in\mathcal D^{k^{16}}$ and a flag $W'\le U'\le V$ such that

$$
 \begin{gathered}
     \dim W'+\operatorname{codim}U'\le16p,\\
     W'\le\sum_i\operatorname{im}(g_i-I),\qquad
     (U')^\circ\le\sum_i\operatorname{row}(g_i-I),\\
     r_{(W',U')}(x)\ll N/k^2\qquad(x\in\mathcal D).
 \end{gathered}
$$

All implicit constants are absolute.

**Proof.**
Choose $\mu$, $j$ and $a=(W,U)$ as in [uniform_pair](#11_support/3_probes::lem::uniform_pair). Write $Z=U^\circ$. For a sample $g$ from $\mu$ put

$$
       E_g=W\cap\operatorname{im}(g-I),\qquad
       F_g=Z\cap\operatorname{row}(g-I).
$$

Consider $W_0\le W$ and $Z_0\le Z$. Replacing $W$ by $W_0$ increases $r_a(g)$ by the dimension of the image of $W\cap(g-I)U$ modulo $W_0$. This is at most $\dim((E_g+W_0)/W_0)$. The penalty in $F_j^\mu$ decreases by $\beta_j\dim(W/W_0)$. By minimality,

$$
        \mathbb E_\mu\dim((E_g+W_0)/W_0)\ge\tfrac1{16}\dim(W/W_0).
$$

For the other coordinate write $L_g=\operatorname{row}(P_W(g-I))\le V^*$. The rank of the restriction to $U$ is $\dim L_g-\dim(L_g\cap Z)$. Enlarging $U$ to $Z_0^\circ$ therefore increases rank by $\dim(L_g\cap Z)-\dim(L_g\cap Z_0)$. This is at most $\dim((F_g+Z_0)/Z_0)$ since $L_g\le\operatorname{row}(g-I)$. The penalty decreases by $\beta'_j\dim(Z/Z_0)$, so

$$
        \mathbb E_\mu\dim((F_g+Z_0)/Z_0)\ge\tfrac1{16}\dim(Z/Z_0).
$$

Starting at $W_0=Z_0=0$, add $E_g$ and $F_g$ to the respective spaces at each step. By adding the two bounds we can select a common sample at each step reducing the sum of the two codimensions by at least a sixteenth of its value. Write $W'$ and $Z'$ for the resulting sums after $b=\lceil64\log(2k)\rceil$ choices. Then

$$
       \dim(W/W')+\dim(Z/Z')\le 2N(15/16)^b\le N/k^2.
$$

Set $U'=(Z')^\circ+W'$. The asserted containment of both ends follows, as does the dimension bound since $W'\le W$ and $U\le U'$. Shrinking $W$ to $W'$ and enlarging $U$ to $(Z')^\circ$ increases rectangular rank by at most $N/k^2$. On the additional space $W'$ one has

$$
 \begin{aligned}
 \operatorname{rank}\big(P_{W'}(x-I)|_{W'}\big)
   &\le\dim((xW+W)/W)+\dim(W/W')\\
   &\le d(xa,a)+\dim(W/W').
 \end{aligned}
$$

Now use the simultaneous rank and movement bounds of [uniform_pair](#11_support/3_probes::lem::uniform_pair). $\blacksquare$

---

<a id="11_support/3_probes::cor::projective_probes"></a>`cor::projective_probes` << [11_support/1_counting::as::single](1_counting.md#11_support/1_counting::as::single), [def::rectangle](#11_support/3_probes::def::rectangle)

**Corollary (Probes in a projective group).**
Use [single](1_counting.md#11_support/1_counting::as::single) and let $K$ be a sufficiently large real number. Suppose $\mathcal D\subseteq T$ is symmetric, contains $1$, and

$$
               p(x)\le p_0<N/3\qquad(x\in\mathcal D^{\lceil K^{40}\rceil}).
$$

There are $O(\log K)$ tests $g_i\in\mathcal D^{\lceil K^{40}\rceil}$ and a flag $W\le U\le V$ such that, with hats denoting normalized representatives,

$$
 \begin{gathered}
      \dim W+\operatorname{codim} U\le16p_0,\\
      W\le\sum_i\operatorname{im}(\widehat g_i-I),\qquad
      U^\circ\le\sum_i\operatorname{row}(\widehat g_i-I),\\
      r_{(W,U)}(\widehat x)\ll N/K^2
                    \qquad(x\in\mathcal D^{\lceil K^2\rceil}).
 \end{gathered}
$$

**Proof.**
Whenever $x,y,xy$ belong to the stated support range, $\widehat x\widehat y-I$ has rank at most $2p_0$. If this product were a different scalar multiple of $\widehat{xy}$, their difference would have full rank, whereas its rank is at most $3p_0<N$. Thus $\widehat x\widehat y=\widehat{xy}$. Normalization also commutes with inversion.

Use [linear_probes](#11_support/3_probes::thm::linear_probes) with $k=\lceil K\rceil$ and alphabet the normalized representatives of $\mathcal D^{\lceil K^2\rceil}$. Every product and each prefix used in its hypothesis has length at most $\lceil K^2\rceil\lceil K\rceil^{16}\le\lceil K^{40}\rceil$ in $\mathcal D$. The multiplication identity shows that the matrix products are normalized throughout. The theorem gives all the conclusions. $\blacksquare$
