---
namespace: 10_rank/2_middle
imports:
  - 1_slopes.md
---

# Nearly invariant flags and the middle quotient

We work over an arbitrary field. Compressing a linear action to a quotient of two nearly invariant spaces introduces a rank error. To keep this error small through several compressions, we adjust the lifted spaces using the original action.

---

<a id="10_rank/2_middle::def::balls"></a>`def::balls`

**Definition (Word balls).**
Let $S$ be a finite symmetric subset of a group $G$ with $1\in S$. For real $s\ge0$ put $B_s=S^{\lfloor s\rfloor}$, with $S^0=\{1\}$. Then $B_s B_t\subseteq B_{s+t}$. We use natural logarithms.

---

<a id="10_rank/2_middle::def::rank_model"></a>`def::rank_model` << [def::balls](#10_rank/2_middle::def::balls)

**Definition (Local matrices with a rank error).**
On a finite-dimensional space $E$, a family $D_g\in\operatorname{GL}(E)$ for $g\in B_U$ has rank error at most $e\ge0$ if $D_1=I$ and

$$
       \operatorname{rank}(D_{gh}-D_gD_h)\le e
                         \quad(g,h,gh\in B_U).
$$

The family of an actual representation has rank error zero.

---

<a id="10_rank/2_middle::def::rectangle"></a>`def::rectangle`

**Definition (Rank on a subspace modulo a subspace).**
For an endomorphism $T$ of $V$ and subspaces $A,B\le V$ put

$$
      \partial(T;A,B)=\operatorname{rank}(P_B T|_A),
                   \qquad P_B:V\longrightarrow V/B .
$$

There is no containment requirement on $A,B$.

---

<a id="10_rank/2_middle::lem::rectangle_rules"></a>`lem::rectangle_rules` << [10_rank/1_slopes::def::distance](1_slopes.md#10_rank/1_slopes::def::distance), [def::rectangle](#10_rank/2_middle::def::rectangle)

**Lemma (Rank estimates for restrictions and quotients).**
For endomorphisms $T,T'$ of $V$ and subspaces $A,B,A',B'$,

$$
 \begin{aligned}
 |\partial(T;A,B)-\partial(T';A',B')|
 &\le\operatorname{rank}(T-T')+\delta(A,A')+\delta(B,B'),\\
 \operatorname{rank} T
 &\le\partial(T;A,B)+\operatorname{codim} A+\dim B .
 \end{aligned}
$$

If $T$ is invertible, $\delta(TA,A)=2\partial(T;A,A)$.

**Proof.**
For fixed spaces use subadditivity of rank. Replacing $A$ by $A\cap A'$ loses at most $\dim A-\dim(A\cap A')$ input dimensions. Enlarging $B$ to $B+B'$ discards at most $\dim B'-\dim(B\cap B')$ output dimensions. Compare both ranks to the one with these common spaces. Taking the original source to be $V$ and the original space to be factored out to be zero gives the second estimate. For invertible $T$ the two spaces $TA,A$ have equal dimension, giving the identity. $\blacksquare$

---

<a id="10_rank/2_middle::lem::improve_movement"></a>`lem::improve_movement` << [10_rank/1_slopes::def::distance](1_slopes.md#10_rank/1_slopes::def::distance), [def::balls](#10_rank/2_middle::def::balls)

**Lemma (Reducing movement in the original representation).**
Let $\rho:G\to\operatorname{GL}(V)$ be a representation, $n=\dim V\ge1$. Let $R>0$ and $a\ge0$. Suppose $W\le B\le V$ and for all $g\in B_R$,

$$
         \delta(\rho(g)W,W)+\delta(\rho(g)B,B)\le a .
$$

For every $0<b\le n$ there exist $W'\le B'\le V$ with

$$
 \begin{aligned}
    \delta(W',W)+\delta(B',B)&\le24a,\\
    \delta(\rho(g)W',W')+\delta(\rho(g)B',B')&\le b
          \qquad\big(g\in B_{R(2+n/b)^{-104}}\big).
 \end{aligned}
$$

**Proof.**

1. **One space and one decrease.**
   First consider a space $A$ of dimension $p$ moving by at most $a$ on $B_R$. For each $s\le R$ minimize the energy of a distribution on the orbit $\{\rho(y)A:y\in B_s\}$<sup>[energy](1_slopes.md#10_rank/1_slopes::def::energy)</sup>. Denote the minimum by $I_s$, which exists by [energy_gap](1_slopes.md#10_rank/1_slopes::lem::energy_gap). Every such law has slopes $\lambda_i$ with sum $p$ and $0\le\lambda_i\le1$. Testing with the flag having weight one on $A$ and zero elsewhere gives

   $$
      p-a\le 2\mathbb E\dim(A\cap \rho(y)A)-p
          \le\sum_i\lambda_i^2\le p,\qquad
                   \sum_i\lambda_i(1-\lambda_i)\le a.
   $$

   Use $N=2^{26}$ and let $h=R/N$. The minima decrease as the radius increases. Among the $N$ successive intervals of length $h$ choose $[s,s+h]$ with $I_s-I_{s+h}\le a/N$. At radius $s$ take a minimizing law and a slope flag $\mathcal F$<sup>[slopes](1_slopes.md#10_rank/1_slopes::def::slopes)</sup>. If $g\in B_h$, the mixture of this law and its translate by $\rho(g)$ is supported on the orbit at radius $s+h$.

   Put $\omega=2^{-10}$. There are at most $16a/3$ slopes in $[1/4,3/4]$ by the bound on $\sum_i\lambda_i(1-\lambda_i)$. Average the count in $[t-\omega,t+\omega]$ over $t\in[1/3,2/3]$. Each slope contributes on a set of length at most $2\omega$, so some $t$ has count at most $32\omega a$. This choice is independent of $g$. For $A'=\mathcal F[t]$, [transport](1_slopes.md#10_rank/1_slopes::lem::transport) with $d=a/N,e=0$ yields

   $$
      \delta(A',\rho(g)A')\le64\omega a+\frac{2a}{N\omega^2}
                              \le a/2\qquad(g\in B_h).
   $$

   By the endpoint equality of [slope_bound](1_slopes.md#10_rank/1_slopes::lem::slope_bound),

   $$
    \mathbb E\delta(A',\rho(y)A)
       =\sum_i|\mathbf 1_{\{\lambda_i\ge t\}}-\lambda_i|
       \le 3\sum_i\lambda_i(1-\lambda_i)\le3a.
   $$

   Thus $\delta(A',A)\le4a$ by [distance_rules](1_slopes.md#10_rank/1_slopes::lem::distance_rules).

2. **Iteration and nesting.**
   A distance between subspaces of $V$ never exceeds $n$, by the dimension formula. For each of $W,B$ separately use the initial movement bound $a_0=\min(a,n)$. Apply the preceding operation until the bound is at most $b/3$. The total distance changed in each space is at most $8a$. The number $l$ of decreases is zero if $a_0\le b/3$, and otherwise is $\lceil\log_2(3a_0/b)\rceil$. Thus

   $$
          N^l\le(6n/b)^{26}\le(2+n/b)^{104}.
   $$

   Write $\widehat W,\widehat B$ for the resulting spaces. Take $W'=\widehat W$ and $B'=\widehat B+\widehat W$. Since $W+B=B$, [distance_rules](1_slopes.md#10_rank/1_slopes::lem::distance_rules) bounds $\delta(B',B)$ by $16a$ and the movement of $B'$ by $2b/3$ on the common smaller ball. The two asserted bounds follow. $\blacksquare$

---

<a id="10_rank/2_middle::lem::middle_model"></a>`lem::middle_model` << [10_rank/1_slopes::def::distance](1_slopes.md#10_rank/1_slopes::def::distance), [def::balls](#10_rank/2_middle::def::balls), [def::rank_model](#10_rank/2_middle::def::rank_model), [def::rectangle](#10_rank/2_middle::def::rectangle)

**Lemma (Compression and lifting through the middle quotient).**
Let $\rho:G\to\operatorname{GL}(V)$ be a representation. Suppose $W\le B\le V$ have total movement

$$
       \delta(\rho(g)W,W)+\delta(\rho(g)B,B)\le b
                                   \qquad(g\in B_U).
$$

On $E=B/W$ there are matrices $D_g$ of rank error at most $3b$ for $g\in B_U$. For all these $g$,

$$
  \left|\operatorname{rank}(D_g-I)-\partial(\rho(g)-I;B,W)\right|\le b .
$$

For every $A\le F\le E$ let $A^+,F^+\le B$ be their full preimages. Then

$$
 \begin{aligned}
 \delta(\rho(g)A^+,A^+)&\le\delta(D_g A,A)+2b,\\
 \delta(\rho(g)F^+,F^+)&\le\delta(D_g F,F)+2b,\\
 \partial(\rho(g)-I;F^+,A^+)&\le\partial(D_g-I;F,A)+b .
 \end{aligned}
$$

**Proof.**
Choose a splitting so that $V=W\oplus E\oplus Q$ and $B=W\oplus E$. For each $g$ first delete the strictly lower block entries of $\rho(g)$. Deleting the part of the $W$ column outside $W$ costs rank $\delta(\rho(g)W,W)/2$. The remaining part to delete is the block from $E$ to $Q$, of rank at most $\delta(\rho(g)B,B)/2$ by [rectangle_rules](#10_rank/2_middle::lem::rectangle_rules). The resulting block upper triangular matrix has nullity at most $b/2$ since it differs from an invertible matrix by rank at most $b/2$.

Its middle diagonal block has nullity no larger. Indeed the preimage in $B$ of this block's kernel has dimension $\dim W$ plus that nullity and maps into $W$. Repair the middle block to an invertible $D_g$ by mapping a basis of its kernel bijectively to a basis of a complement of its image, with no change on a complementary domain. Denote the full repaired matrix by $T_g$. Then

$$
              \operatorname{rank}(T_g-\rho(g))\le b.
$$

The identity matrix needs no changes. Whenever $g,h,gh\in B_U$, the rank of $T_{gh}-T_gT_h$ is at most $3b$, by adding and subtracting $\rho(gh)$ and $\rho(g)T_h$. Its middle block is $D_{gh}-D_gD_h$, giving the rank error.

The operators $T_g$ preserve $W$ and $B$ and induce $D_g$ on $E$. Thus

$$
 \begin{aligned}
 \partial(T_g-I;B,W)&=\operatorname{rank}(D_g-I),\\
 \partial(T_g-I;F^+,A^+)&=\partial(D_g-I;F,A),\\
 \partial(T_g;A^+,A^+)&=\partial(D_g;A,A).
 \end{aligned}
$$

The last identity holds with $F$ as well. Replace $T_g$ by $\rho(g)$ and apply [rectangle_rules](#10_rank/2_middle::lem::rectangle_rules) to the two invertible actions $\rho(g)$ and $D_g$. $\blacksquare$
