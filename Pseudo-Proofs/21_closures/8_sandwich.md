---
namespace: 21_closures/8_sandwich
imports:
  - ../19_nilpotent/1_filtrations.md
  - ../1_foundations/1_notation.md
---

# Short products testing conjugates

Write $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$, so $(x^h)^g=x^{gh}$. The tests here concern a single nonidentity element of a finite group. A short chain bound will supply either a product of a few conjugates giving a failure of commutation or a short element with abelian normal closure.

---

<a id="21_closures/8_sandwich::def::chain"></a>`def::chain` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Definition (Centralizer test pairs).**
A set $E$ has chain bound $n$ if it has no $n+1$ pairs $x_i,y_i\in E$ satisfying

$$
      [x_i,y_i]\ne1,\qquad [x_j,y_i]=1\quad(j<i).
$$

Let $L=\langle\Sigma\rangle$ with $1\in\Sigma=\Sigma^{-1}$ and $1\ne u\in\Sigma$. For $r\ge0$ put

$$
      S_r(u)=\{1\}\cup\{(u^{\pm1})^g:g\in\Sigma^r\},
$$

where $\Sigma^r$ uses word length. We write $S_r$ when $u$ is fixed.

---

<a id="21_closures/8_sandwich::lem::few_conjugates"></a>`lem::few_conjugates` << [def::chain](#21_closures/8_sandwich::def::chain)

**Lemma (Compression of a failed test).**
Let $n,R\ge1$ be integers, and put $C=n^2(R+1)$, $M=40C$ and $q=\max(3,\lceil\log_2(n+1)\rceil)$. If $S_M$ has chain bound $n$, then

$$
          [u,u^w]=1\quad(w\in S_M^q)
          \quad\Longrightarrow\quad
          [u,u^w]=1\quad(w\in S_R^n).
$$

**Proof.**

1. **A minimizing word.** Assume the tests on $S_M^q$ and a failure on $S_R^n$. Mark a factor $a=(u^{\pm1})^g$ by its sign and conjugator, and give it cost $\sqrt{r_a}$ with $r_a=1+|g|_\Sigma$. Among all products of such marked factors with $[u,u^w]\ne1$ choose $w=a_1\cdots a_m$ of least total cost. A minimum exists since the group is finite and costs are at least one. Its cost is at most $n\sqrt{R+1}$, so $\sum_i r_{a_i}\le C$ and $\sum_i|a_i|_\Sigma\le2C$.

   In any decomposition $w=P W Q$ set $X=u^Q$ and $Y=u^{P^{-1}}$. Then $[X^W,Y]\ne1$, whereas $[X^V,Y]=1$ for every cheaper replacement $V$ of the indicated segment. Both $X$ and $Y$ lie in $S_{2C}$. These observations apply to every minimizing word.

2. **Short identities.** For $b,X,Y,a\in S_{2C}$ the four elements

   $$
                    b,\quad b^X,\quad b^{a^{-1}},\quad b^{a^{-1}Y}
   $$

   commute pairwise. Indeed the relative conjugator for each pair is a product of at most three members of $S_{2C}$. On conjugating back from $b$ to $u^{\pm1}$ these letters lie in $S_{4C}$, so the hypothesis applies. The identity case is immediate. Also $b$ commutes with $b^Y$. Thus

   $$
         x_b=[b,X]=b(b^X)^{-1},\qquad y_b=[b,Y]=b(b^Y)^{-1}
   $$

   commute with $b$, and $[x_b,y_b^{a^{-1}}]=1$. If the segment $W$ is just $b$, then $[X,Y]=1$ by minimality. As $X^b=x_b X$ and $X^{b^{-1}}=x_b^{-1}X$, replacing $b$ by its inverse keeps the failure and the same cost.

3. **Adjacent interchanges.** Suppose $W=ba$ and $r_b\le r_a$. The single marked factor $a^b$ has cost at most $\sqrt{r_a+2r_b}<\sqrt{r_a}+\sqrt{r_b}$. Therefore $X^{a^b},X,X^b,X^a$ all centralize $Y$. If $X^{ab}$ centralized $Y$, both $X^b$ and $X$ would centralize $Y^{a^{-1}}$, and hence so would $x_b$. Together with $[x_b,y_b^{a^{-1}}]=1$ this would imply that $x_b$ centralizes

   $$
               Y^{a^{-1}b^{-1}}=(y_b^{-1}Y)^{a^{-1}} .
   $$

   In that case $(x_b^{-1})^{ba}$ centralizes $Y$. But

   $$
                 X^{a^b}=X^{bab^{-1}}=(x_b^{-1})^{ba}X^{ba},
   $$

   contradicting $[X^{ba},Y]\ne1$. Thus the interchange preserves the failure. For $r_a<r_b$ invert the whole word, apply the proved case and invert back. Indeed $[u,u^w]\ne1$ is equivalent to $[u,u^{w^{-1}}]\ne1$. Each operation keeps the minimum cost. We may therefore permute and invert individual factors arbitrarily.

4. **Many pairs.** For a subset $I$ of the positions let $w_I$ be its ordered subword. Put $x_I=u^{w_I}$ and $y_I=u^{(w_{I^c})^{-1}}$, both in $S_{2C}$. Order the subsets by increasing cost, breaking ties arbitrarily. The diagonal pair fails to commute since $w_{I^c}w_I$ is a permutation of the factors. For $I$ preceding $J$, the product $w_{J^c}w_I$ has cost at most the minimum. If its cost is less then $[x_I,y_J]=1$.

   If equality of costs held with $[x_I,y_J]\ne1$, this product would itself minimize cost among failures. Since $I,J$ are distinct with equal cost, $I\setminus J$ contains an index, so one marked factor occurs twice. Move the occurrences together and invert one. Cancellation gives a strictly cheaper failure, a contradiction. The $2^m$ pairs thus satisfy the triangular conditions. Hence $2^m\le n$, so $m\le q$ and all factors lie in $S_M$. This contradicts the original assumption. $\blacksquare$

---

<a id="21_closures/8_sandwich::def::large_test"></a>`def::large_test` << [def::chain](#21_closures/8_sandwich::def::chain)

**Definition (Test radius).**
For an integer $n\ge4$ and $x\ge1$ put

$$
 \begin{aligned}
       q&=\max(3,\lceil\log_2(n+1)\rceil),\qquad R_*=(n+2)^3,\\
       M_*&=40n^2(R_*+1),\qquad
       B_*=\left\lceil10^4(1+x+2^{n+2})(M_*+1)^2\right\rceil .
 \end{aligned}
$$

---

<a id="21_closures/8_sandwich::lem::extend"></a>`lem::extend` << [def::large_test](#21_closures/8_sandwich::def::large_test)

**Lemma (Extending a conjugate test).**
Suppose $T\triangleleft L$, $\log|T|\le x$ and $T\cap\Sigma^{B_*}$ has chain bound $n$. Let $\Omega$ be symmetric with $1\in\Omega\subseteq\Sigma^{2R_*+1}$, and take $a,b\in T$ of $\Sigma$ length at most $100(n+2)^2(R_*+1)$. If $[a,b^w]=1$ for all $w\in\Omega^n$, this holds for all $w\in\langle\Omega\rangle$.

**Proof.**
In $T\cap\Sigma^{B_*}$ intersect the centralizers of $b^{\Omega^j}$ for each $j=0,\ldots,n+1$ to obtain decreasing sets $Z_j$. The tests themselves remain inside this ball by their length bound. If every step were strict, an element removed at each step and a test removing it would violate the chain bound. Thus $Z_j=Z_{j+1}$ for some $j\le n$. Now $a\in Z_j$ and conjugation by one letter of $\Omega$ takes any element of $Z_{j+1}$ into $Z_j$ provided it remains inside the ball. We may perform $\lceil2x\rceil+2$ conjugations starting from $a$, since

$$
     100(n+2)^2(R_*+1)+2(\lceil2x\rceil+2)(2R_*+1)<B_* .
$$

The resulting conjugates generate the normal closure of $a$ under $\langle\Omega\rangle$. Indeed all lie in $T$, so their generated subgroups increase strictly at most $x/\log 2$ times, and equality at two consecutive lengths makes the subgroup invariant under $\Omega$. Since $b$ centralizes this closure, the assertion follows. $\blacksquare$

---

<a id="21_closures/8_sandwich::prop::abelian_word"></a>`prop::abelian_word` << [def::large_test](#21_closures/8_sandwich::def::large_test), [19_nilpotent/1_filtrations::def::series](../19_nilpotent/1_filtrations.md#19_nilpotent/1_filtrations::def::series)

**Proposition (An abelian normal closure from short tests).**
Let $T\triangleleft L$ with $\log|T|\le x$ and $1\ne u\in T\cap\Sigma$. Suppose $T\cap\Sigma^{B_*}$ has chain bound $n$. If $[u,u^w]=1$ for all $w\in S_{M_*}(u)^q$, then some nonidentity product $p$ of at most $(n+1)^2$ letters of $S_{R_*}(u)$ has abelian normal closure in $L$.

**Proof.**

1. **Individual closures.** Put $D=(n+2)^2$, $H=\langle S_D(u)\rangle$. Apply [few_conjugates](#21_closures/8_sandwich::lem::few_conjugates) with $R=2D\le R_*$. Its test set is contained in $S_{M_*}(u)\subseteq T\cap\Sigma^{B_*}$. Thus $u$ commutes with its conjugates by words of $n$ letters from $S_{2D}(u)$.

   Conjugating this conclusion shows $[z,z^w]=1$ for every $z\in S_D(u)$ and $w\in S_D(u)^n$, since moving from $z$ back to $u^{\pm1}$ increases each conjugator length by at most $D$. By [extend](#21_closures/8_sandwich::lem::extend) with $\Omega=S_D(u)$ the same holds for every $w\in H$. Hence each $z$ generates an abelian normal closure in $H$.

2. **Nilpotency.** For $z_1,\ldots,z_{n+2}\in S_D(u)$ define $c_1=z_1$, $c_j=[c_{j-1},z_j]$. Each $c_j$ lies in the normal closure in $H$ of every one of the first $j$ letters, so commutes with each of them. If $c_{n+2}\ne1$, each $(z_{j+1},c_j)$ is noncommuting for $1\le j\le n+1$ and the later witnesses commute with earlier tests. Their lengths are bounded by $3\cdot2^{j-1}(2D+1)$ at step $j$, by the commutator recursion. All lie in $T\cap\Sigma^{B_*}$, a contradiction.

   The normal closure of these left-nested commutators of length $j$ is $\gamma_j(H)$. Inductively, modulo the normal closure at length $j+1$, each commutator of length $j$ centralizes all the generators, so its entire normal closure becomes central. The reverse inclusion follows from the definition of the lower central series. Thus $\gamma_{n+2}(H)=1$.

3. **A short root.** For each $0\le r\le D$ let $j(r)$ be the largest height of a full binary commutator tree with all leaves at that depth in $S_r(u)$ and nonidentity root. Height zero is available. By [commutator_weights](../19_nilpotent/1_filtrations.md#19_nilpotent/1_filtrations::lem::commutator_weights) a root of height $j$ lies in $\gamma_{2^j}(H)$, so $j(r)\le\lfloor\log_2(n+1)\rfloor$. The values at $0,n,2n,\ldots$ are nondecreasing. Since $\lfloor D/n\rfloor>\lfloor\log_2(n+1)\rfloor$, some $r$ has $r+n\le D$ and $j(r)=j(r+n)$.

   Take a nonidentity root $p$ at height $j(r)$. It uses at most $4^{j(r)}\le(n+1)^2$ letters from $S_r(u)$ on expansion. For each $g\in\Sigma^n$ the bracket $[p,p^g]$ has height $j(r)+1$ on $S_{r+n}(u)$, hence is identity. The length of $p$ is at most $(n+1)^2(2D+1)$. Apply [extend](#21_closures/8_sandwich::lem::extend) with $\Omega=\Sigma$, $a=b=p$ to conclude. $\blacksquare$
