---
namespace: 10_rank/4_iteration
imports:
  - 1_slopes.md
  - 2_middle.md
  - 3_sampling.md
---

# Iterating on the original space

All logarithms are natural. The middle rank is a rank on a subspace modulo a smaller subspace<sup>[rectangle](2_middle.md#10_rank/2_middle::def::rectangle)</sup>. Each time we reduce it, we lift the new flag to the original space. This allows us to choose the movement tolerance for the next step independently of the current error.

---

<a id="10_rank/4_iteration::def::schedule"></a>`def::schedule` << [10_rank/2_middle::def::balls](2_middle.md#10_rank/2_middle::def::balls)

**Definition (Scales for the successive quotients).**
Let $n\ge1$ be an integer, $X'$ a sufficiently large real number, $K=\log X'$, and suppose

$$
 n K^{-10}\le p<r\le n,\qquad p/r<10^{-12},\qquad
           \log M\ge(\log K)^5,\qquad U\ge vM^{20000},\qquad v\ge1.
$$

Define

$$
   \tau=\frac r{100n},\qquad \varepsilon=M^{-3},\qquad
   z_0=\frac pn,\qquad a=\frac{z_0}{\tau}=100\frac p r,\qquad
   z_{j+1}=\max\{\varepsilon,z_j^2/\tau\}.
$$

Stop at the first $J$ with $z_J=\varepsilon$. For $0\le j<J$ set

$$
    L_j=\left\lfloor\frac{\tau}{10^5(j+1)^2z_j}\right\rfloor,\qquad
    b_j=n z_{j+1}^9,\qquad b_J=n\varepsilon^9.
$$

Starting at $U_0=U$, define for $0\le j<J$

$$
       t_j=U_j z_{j+1}^{12},\qquad
       U_{j+1}=t_j(2+n/b_{j+1})^{-104}.
$$

The numbers $b_j$ bound total movement on $B_{U_j}$<sup>[balls](2_middle.md#10_rank/2_middle::def::balls)</sup>. Positive real tolerances smaller than one cause no rounding problem for integer ranks.

---

<a id="10_rank/4_iteration::lem::budget"></a>`lem::budget` << [def::schedule](#10_rank/4_iteration::def::schedule)

**Lemma (Radius, dimension and counting budgets).**
The scales are defined with $1\le J<\infty$. They have the following properties.

1. For $j<J$,

   $$
      z_j=\tau a^{2^j},\qquad z_{j+1}<z_j,\qquad
      \frac{\tau}{2\cdot10^5(j+1)^2z_j}\le L_j\le\frac1{z_{j+1}},
      \qquad L_j\ge2 .
   $$

2. The last radius satisfies $U_J\ge vM^4$. For every $j<J$, one has $t_j\ge20v$ and $U_j/(10(L_j+1))\ge4L_jt_j$.

3. The dimension budget satisfies

   $$
     \sum_{j<J}\big(48 L_j z_j+21000 z_{j+1}^3\big)\le\tau .
   $$

4. The counting coefficients satisfy

   $$
    513\sum_{j<J}
       \frac{j+1+\log(2+3\tau/z_{j+1})}{L_j}
        \le 10^{11}\frac p r\log\left(\frac{\mathrm e r}{p}\right).
   $$

**Proof.**

1. **Decrease and integer parts.**
   We have $0<a<10^{-10}$, $\tau\le1/100$, $z_0<10^{-12}$ and $\varepsilon< K^{-10}\le z_0$ for large $X'$. Before the last step the ratio $z_j/\tau$ is squared at each update, so the stated formula holds and the stopping time is finite. The numbers $(j+1)^2 a^{2^j}$ start at $a$ and each successive ratio is at most $4a$. The quantity rounded down to form $L_j$ is therefore at least $1/(10^5 a)>10^5$. Rounding loses at most a factor two, and the upper bound follows from $z_j\ge z_{j+1}$ and $\tau\le1$.

2. **Radius.**
   Write $A=\log M$. From $z_{J-1}>\varepsilon$,

   $$
        2^{J-1}\log(1/a)<\log(\tau/\varepsilon)\le3A,\qquad
                         J\le1+\log_2(3A).
   $$

   The lower bound $\tau>z_0\ge K^{-10}$ yields $J\log(1/\tau)\le A$ for sufficiently large $X'$. Indeed $\log K\le A^{1/5}$ and $10(1+\log_2(3A))A^{1/5}\le A$ for all sufficiently large $A$. Consequently

   $$
     \sum_{j=0}^{J}\log(1/z_j)
        =J\log(1/\tau)+(2^J-1)\log(1/a)+3A
        \le10A.
   $$

   In the list $b_1,\ldots,b_J$ the factor $n\varepsilon^9$ occurs at most twice, and the remaining entries use distinct earlier scales. Using $2+x\le3x$ for $x\ge1$ gives

   $$
    \begin{aligned}
       \sum_{j<J}\log(2+n/b_{j+1})&\le J\log3+9(10A+3A)\le118A,\\
       \log(U/U_J)&\le 12\cdot10 A+104\cdot118 A<13000A .
    \end{aligned}
   $$

   This leaves $U_J\ge vM^4$ and hence $t_j\ge U_J\ge20v$. Also

   $$
      10 L_j(L_j+1)t_j/U_j
         \le20 z_{j+1}^{10}<1/4 ,
   $$

   proving the other radius requirement.

3. **Dimension.**
   The definition gives $\sum_{j<J}L_j z_j\le2\tau/10^5$, using $\sum_{l\ge1}l^{-2}\le 1+\int_1^\infty x^{-2}\,dx$. Since $z_{j+1}\le z_j$,

   $$
           \sum_{j<J} z_{j+1}^3
               \le \tau^3\sum_{j\ge0}a^{3\cdot2^j}\le2\tau^3 a^3.
   $$

   Thus the claimed sum is at most $96\tau/10^5+42000\tau^3 a^3\le\tau$.

4. **Counting.**
   At the last step as well as earlier, $z_{j+1}\ge z_j^2/\tau$. Hence

   $$
      \log(2+3\tau/z_{j+1})\le\log5+2^{j+1}\log(1/a).
   $$

   Adding $j+1$ makes the bound at most $4\cdot2^j\log(\mathrm e/a)$. The ratio of successive terms of $(j+1)^2 2^j a^{2^j}$ is at most $8a$, so their sum is at most $2a$. Part 1 now bounds the sum including the factor $513$ by

   $$
      513\cdot2\cdot10^5\cdot4\cdot2a\log(\mathrm e/a).
   $$

   Use $a=100p/r$ and $\log(\mathrm e/a)\le\log(\mathrm e r/p)$ to obtain the stated constant. $\blacksquare$

---

<a id="10_rank/4_iteration::lem::terminal_flag"></a>`lem::terminal_flag` << [10_rank/1_slopes::def::distance](1_slopes.md#10_rank/1_slopes::def::distance), [10_rank/2_middle::def::balls](2_middle.md#10_rank/2_middle::def::balls), [10_rank/2_middle::def::rectangle](2_middle.md#10_rank/2_middle::def::rectangle), [def::schedule](#10_rank/4_iteration::def::schedule)

**Lemma (A final flag in the original space).**
Use the scales of [schedule](#10_rank/4_iteration::def::schedule). Let $\rho:G\to\operatorname{GL}(V)$ be a representation of dimension $n$ and $\varnothing\ne D\subseteq B_v$. Suppose $\operatorname{rank}(\rho(y)-I)\le p$ for every $y\in D$. There are a nonempty $D'\subseteq D$, an element $h\in D'$ and subspaces $W\le B\le V$ such that

$$
 \begin{aligned}
     \dim W,\ \operatorname{codim} B&\le\tau n,\\
     \delta(\rho(g)W,W)+\delta(\rho(g)B,B)&\le n\varepsilon^9
                                                  &&(g\in B_{U_J}),\\
     \partial(\rho(y)-I;B,W)&\le n\varepsilon
                                                  &&(y\in h^{-1}D'),\\
     \log|D'|&\ge\log|D|-1-
          10^{11}\frac p r\log\left(\frac{\mathrm e r}{p}\right)\log|B_U|.
 \end{aligned}
$$

**Proof.**

1. **Inductive data.**
   At step $j$ keep a nonempty $D_j\subseteq D$, a translating element $h_j$, the set $Y_j=h_j^{-1}D_j$, and a flag $W_j\le B^{(j)}\le V$. We maintain

   $$
    \begin{aligned}
       \delta(\rho(g)W_j,W_j)+\delta(\rho(g)B^{(j)},B^{(j)})
                  &\le b_j &&(g\in B_{U_j}),\\
       \partial(\rho(y)-I;B^{(j)},W_j)&\le n z_j &&(y\in Y_j).
    \end{aligned}
   $$

   Start with $D_0=D$, $h_0=1$, $W_0=0$, $B^{(0)}=V$. For every $j\ge1$ we will have $h_j\in D_j$, so that $Y_j\subseteq B_{2v}$ throughout. Each step from $j$ to $j+1$ will increase the dimension of the first space and the codimension of the second by at most

   $$
                48 L_j n z_j+21000 n z_{j+1}^3
   $$

   each. The bound in part 3 of [budget](#10_rank/4_iteration::lem::budget), applied to any prefix, keeps both quantities at most $\tau n$. The current middle space then has dimension at least $(1-2\tau)n$.

2. **Inputs for sampling.**
   Take $j<J$, and abbreviate $z=z_{j+1}$, $L=L_j$. Apply [middle_model](2_middle.md#10_rank/2_middle::lem::middle_model) to obtain matrices $D_g^{\rm mid}$ on $E=B^{(j)}/W_j$ over $B_{U_j}$. The rank error is at most $e=3b_j$ and on $Y_j$ the rank after subtracting the identity is at most $p_{\rm mid}=n z_j+b_j$.

   In [sample_step](3_sampling.md#10_rank/3_sampling::lem::sample_step) take input $Y_j$, upper dimension $n$, target $u=nz$, radii $U_j,t_j$ and length $L$. By part 2 of [budget](#10_rank/4_iteration::lem::budget) we have $Y_j\subseteq B_{t_j/10}$ and $R_0=U_j/(10(L+1))\ge4Lt_j$. The two numerical parameters there satisfy

   $$
       \begin{aligned}
       P&=(L+1)(n z_j+19b_j)\le 3L n z_j\le3\tau n,\\
       \omega^3&=10L(L+1)z^{12}+3z^9
                          \le20 z^{10}+3z^9\le23 z^9.
       \end{aligned}
   $$

   Indeed $L\ge2$, $L\le 1/z$ and $b_j=n z^9\le n z_j z^8$. Thus $\omega\le3z^3\le1$ and $n\omega\le u/10^4$ since $z<10^{-12}$.

3. **The new flag and the new subset.**
   The sampling lemma gives $A\le F\le E$, each end of size at most $16P$, and a nonempty $T\subseteq Y_j$. Set

   $$
        D_{j+1}=h_j T\subseteq D_j,\qquad
        h_{j+1}\in D_{j+1},\qquad
        Y_{j+1}=h_{j+1}^{-1}D_{j+1}\subseteq T^{-1}T .
   $$

   Lift $A,F$ to their preimages $A^+,F^+$ in $B^{(j)}$. By [middle_model](2_middle.md#10_rank/2_middle::lem::middle_model), the combined movement on $B_{t_j}$ is at most

   $$
                 280n\omega+4b_j\le844n z^3.
   $$

   On $Y_{j+1}$ the rank of $\rho(y)-I$ from $F^+$ modulo $A^+$ is at most $nz/4+b_j$. Now use [improve_movement](2_middle.md#10_rank/2_middle::lem::improve_movement) in $V$ with target $b_{j+1}$. The adjusted flag $W_{j+1}\le B^{(j+1)}$ has the required movement on $B_{U_{j+1}}$. Its two distances from the lifted spaces have sum at most

   $$
                      24\cdot844n z^3\le21000n z^3 .
   $$

   By [rectangle_rules](2_middle.md#10_rank/2_middle::lem::rectangle_rules) the new middle rank on $Y_{j+1}$ is therefore at most

   $$
               nz/4+b_j+21000n z^3\le nz .
   $$

   The end dimensions each increased by at most $16P+21000n z^3\le48 L n z_j+21000n z^3$, as required. This proves the induction. The flag after adjustment need only be nested within itself. All comparisons with its predecessor took place before adjustment or used the displayed distance bound.

4. **Total loss.**
   Translation preserves cardinality. Thus at step $j$ the bound of [sample_step](3_sampling.md#10_rank/3_sampling::lem::sample_step) gives

   $$
    \log|D_j|-\log|D_{j+1}|
      \le 2^{-j-4}
       +513\frac{j+1+\log(2+3\tau/z_{j+1})}{L_j}\log|B_U|,
   $$

   where $P\le3\tau n$ and $U_j\le U$ were used. Sum and apply part 4 of [budget](#10_rank/4_iteration::lem::budget). The additive losses sum to at most $1/8$. At $j=J$ take $D'=D_J$, $h=h_J$, $W=W_J$ and $B=B^{(J)}$. The two final tolerances follow from $z_J=\varepsilon$ and $b_J=n\varepsilon^9$. $\blacksquare$
