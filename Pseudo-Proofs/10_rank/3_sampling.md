---
namespace: 10_rank/3_sampling
imports:
  - 1_slopes.md
  - 2_middle.md
---

# Sampling products of conjugates

We compare products of two consecutive lengths. The extra factor is an element of the set to be compressed. Recording its products with independent samples will control all differences in one common fiber. Matrix ranks will be computed over the given field.

---

<a id="10_rank/3_sampling::def::products"></a>`def::products` << [10_rank/2_middle::def::balls](2_middle.md#10_rank/2_middle::def::balls)

**Definition (Products of conjugates).**
For subsets $Y,A$ of the group write $Y^A=\{gyg^{-1}:g\in A,\ y\in Y\}$. For a positive integer $q$ and radius $R$ define

$$
  \mathcal A_{q,R}
      =\big(\{1\}\cup Y^{B_R}\cup(Y^{-1})^{B_R}\big)^q.
$$

The outer exponent is a product length. All cardinalities count group elements, even when the matrices associated to distinct elements are the same.

---

<a id="10_rank/3_sampling::lem::sample_law"></a>`lem::sample_law` << [10_rank/1_slopes::def::distance](1_slopes.md#10_rank/1_slopes::def::distance), [10_rank/2_middle::def::balls](2_middle.md#10_rank/2_middle::def::balls), [10_rank/2_middle::def::rank_model](2_middle.md#10_rank/2_middle::def::rank_model), [def::products](#10_rank/3_sampling::def::products)

**Lemma (Choice of the sample law).**
On $B_U$ let $D_g$ act on $E$ with rank error at most $e$. Take $n\ge\dim E$, $n\ge1$. Suppose $Y\subseteq B_{t/10}$ is nonempty, $t>0$ and $\operatorname{rank}(D_y-I)\le p$ for $y\in Y$. For an integer $L\ge1$ put

$$
 \begin{gathered}
 R_0=U/(10(L+1)),\qquad R_0\ge4Lt,\qquad
 \omega=\big(Lt/R_0+e/n\big)^{1/3},\qquad P=(L+1)(p+6e),\\
 R(q)=R_0+(q-1)R_0/L,\qquad F_q=\log|\mathcal A_{q,R(q)}|
                              \quad(1\le q\le L+1).
 \end{gathered}
$$

There are $1\le q\le L$, a probability law $\mu$ on $\mathcal A_{q,R(q+1)}$, and subspaces $W,A\le E$ with the following properties.

$$
 \begin{gathered}
  F_{q+1}-F_q\le \log|B_U|/L,\qquad \max_y\mu(y)\le\exp(-F_q),
                  \qquad \operatorname{rank}(D_y-I)\le P
                                  \quad(y\in\operatorname{supp}\mu),\\
  \dim W\le16P,\qquad \operatorname{codim}A\le16P,\\
  \delta(D_gW,W)+\delta(D_g A,A)\le 140n\omega
                                                 \quad(g\in B_t).
 \end{gathered}
$$

For $y$ sampled according to $\mu$, set

$$
        C_y=P_W\operatorname{im}(D_y-I)\le E/W,\qquad
        Z_y=\operatorname{row}(D_y-I)|_A\le A^*.
$$

Here the row space of a linear map is the image of its dual map. Every $J\le E/W$ and $J'\le A^*$ satisfy

$$
 \mathbb E\dim(J\cap C_y)\le\tfrac18\dim J,\qquad
 \mathbb E\dim(J'\cap Z_y)\le\tfrac18\dim J'.
$$

**Proof.**

1. **Consecutive lengths.**
   Every product of at most $L+1$ factors with conjugators in $B_{2R_0}$ has word length at most $(L+1)(4R_0+t/10)\le U/2$. All the intermediate words in these products obey this bound as well. Since the sets defining $F_q$ are nested,

   $$
      \sum_{q=1}^L(F_{q+1}-F_q)\le\log|B_U|.
   $$

   Choose $q$ giving the stated bound. Throughout $R(q)\le R\le R(q+1)$ the product of any $v\in Y$ on the left of an element of $\mathcal A_{q,R}$ lies in $\mathcal A_{q+1,R(q+1)}$.

   The rank error gives $\operatorname{rank}(D_{g^{-1}}-D_g^{-1})\le e$ by multiplication by $D_g^{-1}$. It follows that

   $$
     \operatorname{rank}(D_{gyg^{-1}}-D_gD_yD_g^{-1})\le3e
   $$

   whenever the factors and intermediate products lie in $B_U$. Indeed two multiplications and one inversion suffice. The rank of an invertible matrix minus the identity is unchanged under inversion and conjugation, and is subadditive under products by $XY-I=(X-I)Y+(Y-I)$. Thus each conjugated factor, allowing the inverse of a letter, costs at most $p+4e$ in rank. Combining $q$ factors costs at most another $(q-1)e$. In particular the rank is at most $P$ throughout the sample sets.

2. **Minimizing two energies.**
   For $y\in\mathcal A_{q,R}$ put

   $$
       C_y^0=\operatorname{im}(D_y-I)\le E,\qquad
       Z_y^0=\operatorname{row}(D_y-I)\le E^*.
   $$

   Over all probability laws on this label set with point masses at most $\exp(-F_q)$ minimize the sum of the two energies for $C_y^0,Z_y^0$<sup>[energy](1_slopes.md#10_rank/1_slopes::def::energy)</sup>. The uniform law at $R(q)$ is feasible throughout. The family of allowable laws is compact, so [energy_gap](1_slopes.md#10_rank/1_slopes::lem::energy_gap) gives a minimum $I_R$. It is nonincreasing in $R$, between zero and $2n$. There are $\lfloor R_0/(Lt)\rfloor\ge R_0/(2Lt)$ consecutive intervals of length $t$ starting from $R(q)$ inside the prescribed range. On some such interval $[R,R+t]$,

   $$
             I_R-I_{R+t}\le 4nLt/R_0 .
   $$

   Choose $\mu$ attaining $I_R$, and let $\mathcal F,\mathcal G$ be the two slope flags<sup>[slopes](1_slopes.md#10_rank/1_slopes::def::slopes)</sup>.

3. **Movement under all short words.**
   For any $g\in B_t$, conjugation $y\mapsto gyg^{-1}$ maps the labels injectively into $\mathcal A_{q,R+t}$. The average of the original and the conjugated laws is feasible there. The conjugation rank estimate in the first step applies to these labels since $U/2+2t\le U$.

   For matrices differing by rank at most $3e$, the image spaces each have dimension at most $3e$ modulo the other, as follows by taking the image of the difference. The dual statement holds for rows. Thus the expected intersection functions for the conjugated law differ from those for $D_g C_y^0$ and $D_g^{-\mathsf T} Z_y^0$ by at most $3e$ apiece, uniformly in the test space, by [distance_rules](1_slopes.md#10_rank/1_slopes::lem::distance_rules). Here $D_g^{-\mathsf T}$ denotes the dual of the inverse.

   Over $\beta\in[1/16,1/8]$ the average number of slopes from both flags in $[\beta-\omega,\beta+\omega]$ is at most $64n\omega$. There are at most $2n$ slopes, and each contributes on an interval of length at most $2\omega$. Choose a single $\beta$ at which the bound holds. Apply [transport](1_slopes.md#10_rank/1_slopes::lem::transport) with total comparison error $6e$ and energy decrease at most $4nLt/R_0$. For $W=\mathcal F[\beta]$ and $A=\mathcal G[\beta]^\circ$, invariance of distance under annihilators gives

   $$
    \delta(D_gW,W)+\delta(D_gA,A)
       \le128 n\omega+\frac{8nLt/R_0+12e}{\omega^2}
       \le140n\omega .
   $$

   This is simultaneous for all $g\in B_t$, since the band was chosen from the original flags only.

4. **Quotients.**
   Both unprojected random subspaces have dimension at most $P$, so their threshold spaces have dimension at most $16P$ by [slope_bound](1_slopes.md#10_rank/1_slopes::lem::slope_bound). The same lemma on the two quotients gives the desired intersection bounds, since $\beta\le1/8$. On the row side the canonical quotient $E^*/\mathcal G[\beta]$ identifies with $A^*$ by restriction. $\blacksquare$

---

<a id="10_rank/3_sampling::lem::two_spaces"></a>`lem::two_spaces`

**Lemma (A rank estimate from two subspaces).**
Let $Q:A\to F$ be a linear map of finite-dimensional spaces. Suppose $Q=Q_1+Q_2+Q_3$, where $\operatorname{im}Q_1\le C\le F$, $\operatorname{row}Q_2\le Z\le A^*$ and $\operatorname{rank}Q_3\le b$. Then

$$
 \operatorname{rank} Q
       \le \dim(\operatorname{im}Q\cap C)
                  +\dim(\operatorname{row}Q\cap Z)+b.
$$

**Proof.**
Restrict $Q$ to $Z^\circ$. This discards precisely $\dim(\operatorname{row}Q\cap Z)$ dimensions of row space because restriction from $A^*$ has kernel $Z$. The restricted map has image modulo $C$ of dimension at most $b$, as $Q_2$ vanishes there. Its image intersected with $C$ is contained in $\operatorname{im}Q\cap C$. Adding the discarded dimensions proves the claim. $\blacksquare$

---

<a id="10_rank/3_sampling::lem::sample_step"></a>`lem::sample_step` << [10_rank/1_slopes::def::distance](1_slopes.md#10_rank/1_slopes::def::distance), [10_rank/2_middle::def::balls](2_middle.md#10_rank/2_middle::def::balls), [10_rank/2_middle::def::rank_model](2_middle.md#10_rank/2_middle::def::rank_model), [10_rank/2_middle::def::rectangle](2_middle.md#10_rank/2_middle::def::rectangle)

**Lemma (One reduction of the middle rank).**
Let $D_g$ on $E$ have rank error at most $e$ on $B_U$, and take $n\ge\dim E$, $n\ge1$. Let $Y\subseteq B_{t/10}$ be nonempty, with $\operatorname{rank}(D_y-I)\le p$ for $y\in Y$. Choose integers $L\ge1$, $j\ge0$ and real numbers $t,u>0$ such that

$$
 \begin{gathered}
   R_0=U/(10(L+1))\ge4Lt,\qquad
   P=(L+1)(p+6e),\qquad
   \omega=(Lt/R_0+e/n)^{1/3}\le1,\qquad n\omega\le u/10^4 .
 \end{gathered}
$$

There exist $W\le F\le E$ and a nonempty $T\subseteq Y$ satisfying

$$
 \begin{aligned}
 \dim W,\ \operatorname{codim}F &\le 16P,\\
 \delta(D_gW,W)+\delta(D_g F,F)&\le280n\omega
                                                  &&(g\in B_t),\\
 \partial(D_d-I;F,W)&\le u/4 &&(d\in T^{-1}T),\\
 \log|T|&\ge\log|Y|-2^{-j-4}
    -513\,\frac{j+1+\log(2+P/u)}{L}\log|B_U|.
 \end{aligned}
$$

**Proof.**

1. **Counting sample tuples.**
   Take the law, product length $q$, logarithms $F_q,F_{q+1}$ and spaces $W,A$ of [sample_law](#10_rank/3_sampling::lem::sample_law). Draw

   $$
        l=\left\lceil512\big(j+1+\log(2+P/u)\big)\right\rceil
   $$

   independent labels $y_i$. Call a tuple good if every $J\le E/W$ with $\dim J\ge u/8$ satisfies

   $$
           \sum_{i=1}^l\dim(J\cap C_{y_i})\le l\dim J/4
   $$

   and the same inequality holds for every $J'\le A^*$ of dimension at least $u/8$ with the subspaces $Z_{y_i}$. The probability of failure is at most $1024(P/u)\exp(-l/25)$ by applying [uniform_intersections](1_slopes.md#10_rank/1_slopes::lem::uniform_intersections) twice. This is at most $2^{-j-5}$ since $512/25>20$ and $x(2+x)^{-20}\le1$ for $x\ge0$. Every tuple has probability at most $\exp(-lF_q)$, so at least $(1-2^{-j-5})\exp(lF_q)$ tuples in the support are good.

2. **A common record.**
   For each $v\in Y$ and good tuple record $(v y_1,\ldots,v y_l)$. Every entry belongs to $\mathcal A_{q+1,R(q+1)}$<sup>[products](#10_rank/3_sampling::def::products)</sup>. There are at most $\exp(lF_{q+1})$ records. Given a record and $v$, the tuple is recovered uniquely. A largest fiber therefore contains a set $T$ of distinct $v$ with

   $$
      \log|T|\ge \log|Y|+\log(1-2^{-j-5})-l(F_{q+1}-F_q).
   $$

   Use $\log(1-z)\ge-2z$ for $0\le z\le1/2$, the bound on $F_{q+1}-F_q$, and the upper bound $l\le513(j+1+\log(2+P/u))$. This proves the size estimate.

3. **Comparing two tuples.**
   Let $v,v'\in T$ correspond to $(y_i)$ and $(y_i')$. For $d=(v')^{-1}v$ the record gives $dy_i=y_i'$ for every $i$. Thus $D_d$ differs from $D_{y_i'}D_{y_i}^{-1}$ by rank at most $e$. These labels are in $B_U$ because $d\in B_{t/5}$ and both tuples consist of words of length at most $U/2$.

   Set $Q=P_W(D_d-I)|_A$. The identity

   $$
       D_{y_i'}D_{y_i}^{-1}-I
           =(D_{y_i'}-I)D_{y_i}^{-1}+(D_{y_i}^{-1}-I)
   $$

   gives a sum with first image in $C_{y_i'}$ and second row space in $Z_{y_i}$ after projection and restriction. Indeed $D_{y_i}^{-1}-I=-D_{y_i}^{-1}(D_{y_i}-I)$. By [two_spaces](#10_rank/3_sampling::lem::two_spaces),

   $$
     \operatorname{rank}Q\le
      \dim(\operatorname{im}Q\cap C_{y_i'})
        +\dim(\operatorname{row}Q\cap Z_{y_i})+e .
   $$

   If the rank is at least $u/8$, averaging in $i$ bounds it by half itself plus $e$, since both tuples are good. In all cases $\operatorname{rank}Q\le u/8+2e$.

4. **Making the two spaces nested.**
   Set $F=A+W$. It has codimension at most $16P$. Its movement is bounded by the sum of the movements of $W$ and $A$ by [distance_rules](1_slopes.md#10_rank/1_slopes::lem::distance_rules). This gives the asserted total movement bound. On the extra domain $W$ the rank modulo $W$ is at most $\delta(D_dW,W)/2$, by [rectangle_rules](2_middle.md#10_rank/2_middle::lem::rectangle_rules). As $e\le n\omega^3\le n\omega$,

   $$
       \partial(D_d-I;F,W)\le u/8+2e+70n\omega\le u/4.
   $$

   The same spaces work for every pair in $T$. $\blacksquare$
