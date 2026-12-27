---
namespace: 31_models/2_trace
imports:
  - ../1_foundations/1_notation.md
  - ../7_local/1_averages.md
  - ../7_local/2_trace.md
---

# Shortening a conjugator and obtaining a local trace gap

One model will locate short words satisfying simultaneous noncommutation tests. A second model will use those words to obtain a trace estimate. The local argument below uses a bound on the volume of a single ball, allowing the full group to be much larger.

---

<a id="31_models/2_trace::lem::triangular"></a>`lem::triangular` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Triangular estimates with errors).**
In a complex Hilbert space of dimension $D\ge1$ take vectors $v_j$ and linear functionals $\ell_i$ for $1\le i,j\le n$. Suppose $A,c>0$ are fixed and

$$
  \|v_j\|\le1,\quad \|\ell_i\|\le A,\quad
  |\ell_i(v_i)|\ge c,\quad |\ell_i(v_j)|\le\epsilon\quad(j<i).
$$

If $\epsilon^2D=o(1)$, then $n\ll_{A,c} D$. The same bound holds with $j>i$ in the last condition.

**Proof.**

First suppose $n\epsilon^2\le1$ and put $B_i=I+\sum_{j<i}v_jv_j^*$. By Cauchy–Schwarz,

$$
 c^2\le (\ell_i B_i\ell_i^*)v_i^*B_i^{-1}v_i
       \le (A^2+1)v_i^*B_i^{-1}v_i .
$$

The determinant ratio from $B_i$ to $B_{i+1}$ is $1+v_i^*B_i^{-1}v_i$, by factoring out $B_i^{1/2}$ on the two sides. Multiplying and applying the arithmetic–geometric mean inequality to the eigenvalues gives

$$
      \big(1+c^2/(A^2+1)\big)^n
          \le\det B_{n+1}\le (1+n/D)^D .
$$

Taking logarithms shows $n/D\le C_{A,c}$ since $\log(1+x)/x\to0$. If $n>C_{A,c}D$ in the general case, restrict to the first $\lfloor C_{A,c}D\rfloor+1$ indices. This number times $\epsilon^2$ is eventually at most one, a contradiction. Reverse the order of both lists for the other triangular condition. $\blacksquare$

---

<a id="31_models/2_trace::lem::shorten"></a>`lem::shorten` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Short simultaneous witnesses).**
Let $J$ be a symmetric generating set containing $1$, with word balls $B_v$. Suppose there is a local unitary model $\pi$ on $B_{20(s+a)}$ of dimension $d$, error at most $\epsilon_0$ and fixed trace gap $\gamma>0$. Here $s,a\ge1$. Let $m\ge1$ be fixed, with $\epsilon_0^2d^{2m}=o(1)$.

Given $x_1,\ldots,x_m,z\in B_s$, suppose some $g_*\in B_a$ satisfies

$$
                [x_h,z^{g_*}]\ne1\qquad (1\le h\le m).
$$

The same conditions hold for some $g$ of $J$-length $O_{m,\gamma}(d^{2m})$. Entries in the list may repeat.

**Proof.**

1. **Deleting a segment.**
   Take a shortest word $g=g_1\cdots g_b$ satisfying all the tests. Thus $b\le a$. For $0\le i\le b$ use the prefix $p_i=g_1\cdots g_i$ and the suffix $s_i=g_{i+1}\cdots g_b$. We have $p_i s_i=g$. For $i<j$, the word $p_i s_j$ is shorter, so some $x_h$ commutes with $z^{p_i s_j}$.

2. **Linearizing each test.**
   Give the space of $d$ by $d$ matrices the norm $|Z|=d^{-1/2}\|Z\|_2$. Define

   $$
      \begin{aligned}
      Z_j&=\pi(s_j)\pi(z)\pi(s_j)^*,\\
      D_{h,i}(Z)&=\pi(x_h)\pi(p_i)Z\pi(p_i)^*
                      -\pi(p_i)Z\pi(p_i)^*\pi(x_h).
      \end{aligned}
   $$

   Then $|Z_j|=1$ and the induced norm of $D_{h,i}$ is at most two. For $i\le j$ we have

   $$
       \left|\,|D_{h,i}(Z_j)|-
           |\pi([x_h,z^{p_i s_j}])-I|\,\right|\le12\epsilon_0 .
   $$

   Indeed right multiplication by the adjoints of $\pi(x_h)$ and $\pi(p_i)Z_j\pi(p_i)^*$ in that order gives the multiplicative commutator minus $I$. The expanded product has twelve factors, using $\pi(p_i)$ and $\pi(s_j)$ as single matrices. Every prefix has radius at most $4s+4a$, so the product estimate for a [model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model) applies. The normalized norm is bounded by the operator norm.

   On the diagonal, the squared normalized norm of the group matrix minus $I$ is at least $2\gamma$. Thus $|D_{h,i}(Z_i)|\ge\sqrt\gamma$ eventually. For $i<j$ some factor has $|D_{h,i}(Z_j)|\le12\epsilon_0$.

3. **Combining the tests.**
   Choose a norm one linear functional $\psi_{h,i}$ taking the value $|D_{h,i}(Z_i)|$ at $D_{h,i}(Z_i)$. In the Hilbert tensor power of dimension $d^{2m}$ use

   $$
      v_j=Z_j^{\otimes m},\qquad
      \ell_i=\bigotimes_{h=1}^m(\psi_{h,i}\circ D_{h,i}).
   $$

   The vector norms are one, the functional norms are at most $2^m$ and the diagonal is bounded below by $\gamma^{m/2}$. For $i<j$ each evaluation is bounded in absolute value by $12\cdot2^{m-1}\epsilon_0$. Now [triangular](#31_models/2_trace::lem::triangular) gives $b+1\ll_{m,\gamma}d^{2m}$. $\blacksquare$

---

<a id="31_models/2_trace::as::local_tests"></a>`as::local_tests` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Assumption (Tests inside one ball).**
Let $N$ be an integer tending to infinity and let $V_t$ be increasing balls. For $s\ge1$ use

$$
 \begin{gathered}
  k_*=10^{12},\qquad \eta_*=1/k_*,\qquad J_*=10^{90},\\
  l=\lceil sN^{4k_*+10}\rceil,\qquad R=sN^{10k_*}.
 \end{gathered}
$$

These parameters are local to this module. Assume $V_s\ne\{1\}$ and $\log|V_R|\le N$. Let $\pi$ be a local unitary model on $V_R$ of dimension $d\le N^3$ and error at most $N^{-1000}$ satisfying

$$
     \|\pi(w)-\lambda I\|\ge 5\cdot10^{-5}
                        \qquad(1\ne w\in V_R,\ |\lambda|=1).
$$

Require that for all $x_1,\ldots,x_{k_*},z\in V_R\setminus\{1\}$, with repetitions allowed, some $h\in V_N$ satisfies $[x_i,z^h]\ne1$ for at least $k_*/3$ indices.

---

<a id="31_models/2_trace::lem::projection"></a>`lem::projection` << [as::local_tests](#31_models/2_trace::as::local_tests)

**Lemma (A local projection with a trace bound).**
There is an orthogonal projection $P$ of positive rank $p$ with

$$
 \max_{g\in V_l}\|\pi(g)P-P\pi(g)\|\le N^{-980},
 \qquad |\operatorname{tr}(P\pi(y))|\le (1-10^{-36})p
                              \quad(1\ne y\in V_s).
$$

**Proof.**

We use the arguments of [short_average](../7_local/1_averages.md#7_local/1_averages::lem::short_average) through [displacement_step](../7_local/2_trace.md#7_local/2_trace::lem::displacement_step). We give the local volume and word estimates explicitly since the order and natural dimension assumptions of those results are absent here.

1. **Averaging and cutting.**
   Put $H=N^{1500}$. Since $(H+1)l\le R$ and $H\log(1+N^{-1000})>N$, there exists $v=il$ with $1\le i\le H$ and $|V_{v+l}|\le(1+N^{-1000})|V_v|$. Thus for $u\in V_l$ the symmetric difference of $uV_v$ and $V_v$ has size at most $2N^{-1000}|V_v|$.

   Averaging $B\mapsto\pi(g)B\pi(g)^*$ over $V_v$ gives a map $\mathcal M$ whose value at $B$ commutes with $\pi(u)$ up to $4N^{-1000}\|B\|$ in operator norm. The two matrix product errors cost $2N^{-1000}\|B\|$ and the symmetric difference costs the same.

   Take $1\ne w\in V_t$ with $t\ge1$ and $20J_*(t+v)\le R$. Put $W=\pi(w)$, $D=W-I$, $r=\|D\|_2^2$. Separation gives $10^{-12}\le r\le4d$. With $B=DD^*$, the proof of [interleaved_average](../7_local/1_averages.md#7_local/1_averages::lem::interleaved_average) gives a distribution of products $L$ with

   $$
      M=\mathbb E\,L B L^*,\quad
      \max_{u\in V_l}\|\pi(u)M-M\pi(u)\|\le16N^{-1000},
      \quad \|MW-WM\|_2^2\le16r/J_* .
   $$

   Indeed start with $\mathcal M(B)$ and apply $A\mapsto\mathcal M((A+WAW^*)/2)$ successively. Each step reduces the squared Hilbert–Schmidt norm by at least $\|AW-WA\|_2^2/4$, from an initial bound $4r$. One of the first $J_*$ inputs works. The products have at most $J_*$ factors of each kind, $W$ and $\pi(g)$ for $g\in V_v$, so each is within $2J_*N^{-1000}$ of $\pi(g_L)$ for some $g_L\in V_{J_*(t+v)}$.

   We have $0\preceq M\preceq4I$ and $\operatorname{tr}M=r$. Apply the matrix argument of [spectral_block](../7_local/1_averages.md#7_local/1_averages::lem::spectral_block) to cut the spectrum between $\eta_*$ and $2\eta_*$. It uses only the displayed norm estimates and $d\le N^3$, which leaves a set of length at least $\eta_*/2$ after removing the $N^{-10}$ neighborhoods of the eigenvalues. Its integrated squared commutator bound is $4r\sqrt{2/(\eta_*J_*)}$. We obtain a projection $P$ of rank $p$ and put $F=I-P$, with

   $$
       \begin{gathered}
       p\le r/\eta_*,\qquad FMF\preceq 2\eta_* F,\qquad
                  \|PW-WP\|_2^2\le10^{-20}r,\\
       \max_{u\in V_l}\|\pi(u)P-P\pi(u)\|\le N^{-980}.
       \end{gathered}
   $$

2. **A failed trace test.**
   If this $P$ fails the conclusion, choose $1\ne y_0\in V_s$ with $|\operatorname{tr}(P\pi(y_0))|>(1-10^{-36})p$ when $p>0$. When $p=0$ take any $1\ne y_0\in V_s$. For a suitable unit scalar $\alpha$ we have

   $$
      \|(\pi(y_0)-\alpha I)P\|_2^2
      =2p-2|\operatorname{tr}(P\pi(y_0))|\le 10^{-35}p\le10^{-23}r.
   $$

   In the simultaneous test take all entries equal to $w$ and use $y_0$ as the element to conjugate. This gives $g\in V_N$ with $y=y_0^g\in V_l$ and $z=[w,y]\ne1$. Here $s+2N\le l$. This supplies the conjugate used in [failed_cut](../7_local/2_trace.md#7_local/2_trace::lem::failed_cut). We have $z\in V_{2t+2l}$. Put $V=\overline\alpha\pi(y)$. Conjugation by $\pi(g)$ and the bound for $P$ give

   $$
      \|(V-I)P\|_2
      \le 10^{-23/2}\sqrt r+2\sqrt d(N^{-980}+N^{-1000})
      \le10^{-11}\sqrt r .
   $$

   Write $Z=\pi(z)-I$. Up to an operator error $3N^{-1000}$ this equals both $(DV-VD)W^*V^*$ and $W(V-I)W^*V^*+(V^*-I)$. The first expression gives $\|Z\|_2\le2\sqrt r+3\sqrt d N^{-1000}$. In the second expression multiply on the right by $P$, replace $V^*P$ by $P$ and move $P$ past $W^*$. Thus

   $$
       \|ZP\|_2\le4\|(V-I)P\|_2+2\|PW-WP\|_2+3\sqrt d N^{-1000}.
   $$

   For any $h\in V_l$, put $U=\pi(h)Z\pi(h)^*$. Moving $P$ past $\pi(h)^*$ costs at most $2\sqrt d N^{-980}$ more. Normality of $U$ gives the equality below, and the preceding estimates give

   $$
       \|U\|\le2,\qquad \|U\|_2^2\le4r+N^{-900},\qquad
       \|UP\|_2^2=\|PU\|_2^2\le10^{-14}r .
   $$

3. **Simultaneous tests.**
   Take $k_*$ independent realizations $L_i$ with corresponding $g_i=g_{L_i}$. Put

   $$
     D_i=L_i D L_i^*,\qquad B_i=F D_i D_i^* F,\qquad
                               S=\sum_i B_i.
   $$

   Each $D_i$ is normal. We have $0\preceq B_i\preceq4I$, $\operatorname{tr} B_i\le r$ and $\mathbb E B_i=FMF\preceq 2\eta_* I$. Hence $\operatorname{tr}(B_i^2)\le4r$ and $\mathbb E\operatorname{tr}(B_iB_j)\le2\eta_*r$ for $i\ne j$. Fix a realization with $\|S\|_2^2\le6k_*r$ by summing these estimates.

   Use $x_i=w^{g_i}$ in the simultaneous test with $z$ from step 2. The input radii are bounded by $t+2J_*(t+v)$ and $2t+2l$, both at most $R$. We obtain $h\in V_N\subseteq V_l$ with at least $k_*/3$ successful tests. Use the corresponding $U$ from step 2. As in [displacement_step](../7_local/2_trace.md#7_local/2_trace::lem::displacement_step), splitting at $I=F+P$ gives

   $$
    \begin{aligned}
       \sum_i\|D_iU\|_2^2
        &\le2\operatorname{tr}(UU^*S)+8k_*\|PU\|_2^2,\\
       \sum_i\|UD_i\|_2^2
        &\le2\operatorname{tr}(U^*US)+8k_*\|UP\|_2^2.
    \end{aligned}
   $$

   Both traces are at most $\|S\|_2\|U\|\|U\|_2<10\sqrt{k_*}r$. Therefore

   $$
      \sum_i\|D_iU-UD_i\|_2^2
        \le (80/\sqrt{k_*}+32\cdot10^{-14})k_* r<10^{-4}k_* r .
   $$

   Choose a successful index with squared norm at most $3\cdot10^{-4}r$. Then $w'=[w^{g_i},z^h]\ne1$ has radius bounded by

   $$
       2(t+2J_*(t+v))+2(2t+4l)\le20J_*(t+v).
   $$

   This also bounds all prefix radii in the product calculation. The additive commutator above is that of the unitaries $D_i+I$ and $U+I$. Right multiplication by their adjoints gives their group commutator minus $I$. The four replacements of $L_i$ or its adjoint cost at most $8J_* N^{-1000}$ in operator norm. The twelve factors on $g_i,w,h,z$ and their inverses cost at most $12N^{-1000}$ more. We obtain

   $$
     \|\pi(w')-I\|_2\le\sqrt{3\cdot10^{-4}r}
                     +(8J_*+12)\sqrt d N^{-1000}\le\sqrt{r/2}.
   $$

4. **Iteration.**
   Start with any $1\ne w\in V_s$ at radius $t=s$. At each failed step replace $w$ by $w'$ and take $t'=20J_*(t+v)$. For $m=\lceil30\log(2N)\rceil$ the largest radius required through $m$ steps is bounded by

   $$
       (40J_*)^m(s+v)\le N^{7000}(s+v)
          \le sN^{5k_*}\le R,
   $$

   since $t'+v\le40J_*(t+v)$ and $v\le l N^{1500}$. After $m$ failures we would have a nonidentity element of squared displacement at most $4d\,2^{-m}<10^{-12}$, contradicting separation. Thus a projection as claimed occurs. $\blacksquare$

---

<a id="31_models/2_trace::lem::local_trace"></a>`lem::local_trace` << [as::local_tests](#31_models/2_trace::as::local_tests), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Absolute trace gap from local tests).**
There is a model on $V_s$ of dimension at most $3d$, error at most $10N^{-1000}$ and absolute trace gap $10^{-36}/4$. It has distance at least $5\cdot10^{-5}$ in operator norm from every unit scalar on nonidentity elements.

**Proof.**

Apply [projection](#31_models/2_trace::lem::projection). For $y\in V_s$ write $T_y=P\pi(y)P$ on the range of $P$. The two off-diagonal blocks have operator norm at most $N^{-980}$. As in the polar factor argument of [trace_gap](../7_local/2_trace.md#7_local/2_trace::thm::trace_gap), this gives

$$
 \begin{aligned}
  0&\preceq I-T_y^*T_y=P\pi(y)^*(I-P)\pi(y)P\preceq N^{-1960}I,\\
   \|T_{yz}-T_yT_z\|&\le N^{-1000}+N^{-1960}
                                      \qquad (y,z,yz\in V_s).
 \end{aligned}
$$

Every singular value lies between $\sqrt{1-N^{-1960}}$ and one. The unitary polar factor $\sigma(y)$ therefore differs from $T_y$ by at most $N^{-1960}$. Its uniqueness gives the identity and inverse rules. Three replacements in the product estimate give error at most $10N^{-1000}$. The absolute normalized trace at nonidentity elements is at most $1-10^{-36}+N^{-1960}\le1-10^{-36}/2$.

Use the direct sum of $\pi|_{V_s}$ and $\lceil d/p\rceil$ copies of $\sigma$. Its dimension is at most $3d$, with at least half in the copies of $\sigma$. The triangle inequality gives the asserted absolute trace gap, while the first summand retains scalar separation. $\blacksquare$
