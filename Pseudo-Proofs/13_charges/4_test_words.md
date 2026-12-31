---
namespace: 13_charges/4_test_words
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../10_scales/1_parameters.md
  - ../10_scales/2_mother.md
  - ../11_residuals/1_generation.md
  - ../11_residuals/2_quotients.md
---

# Test words in a residual subgroup

A large simple quotient supplies a word which is nontrivial in the group and close to the identity on every almost invariant subspace of small dimension. We use it to weight a family of tests. Their pairwise differences will be averaged using one probability law on conjugators.

---

<a id="13_charges/4_test_words::as::test_group"></a>`as::test_group` << [11_residuals/2_quotients::as::ambient](../11_residuals/2_quotients.md#11_residuals/2_quotients::as::ambient), [11_residuals/1_generation::def::residual](../11_residuals/1_generation.md#11_residuals/1_generation::def::residual), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [10_scales/2_mother::def::mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales)

**Assumption (Group and lengths for the tests).**
With the fixed original model, let $1\ne L\le G$ satisfy $\mathcal P(L)=L$. Let $F=F^{-1}\ni1$ generate $L$, with $F\subseteq B_{P^{10}}$. Put

$$
 r_0=\lfloor W^{1/5}\rfloor,\qquad \delta=r_0^{-10},\qquad
 k=\lfloor W^{1/20}\rfloor,\qquad C_1=2/\gamma_* .
$$

Write $U_x=\pi_*(x)$ for the original matrices. We can use every word in $F^{P^{50}}\subseteq B_{P^{60}}$ and every prefix of such a word. For matrices on $\mathbb C^d$ set

$$
 \tau(A)=\operatorname{tr}(A)/d,\qquad
 \|A\|_{\rm av}^2=\tau(A^*A),\qquad [A,B]_{\rm add}=AB-BA .
$$

All lengths in $F$ count letters in that alphabet. The estimates are uniform in $L,F$ for sufficiently large sequence indices.

---

<a id="13_charges/4_test_words::lem::root_word"></a>`lem::root_word` << [as::test_group](#13_charges/4_test_words::as::test_group)

**Lemma (A word on almost invariant subspaces).**
One can choose a symmetric alphabet $F_1$ with $F\subseteq F_1\subseteq F^{P^{o(1)}}$ and a word $1\ne w\in F_1$ such that every orthogonal projection $E$ of rank at most $2r_0$ satisfies

$$
 \max_{x\in F_1}\|[E,U_x]_{\rm add}\|\le P^{-2}
 \quad\Longrightarrow\quad \|(I-U_w)E\|\le 2\delta .
$$

**Proof.**

1. **The simple quotient.** Take the quotient $T$ by a maximal proper normal subgroup of $L$. By [functoriality](../11_residuals/1_generation.md#11_residuals/1_generation::lem::functoriality), $\mathcal P(T)=T\ne1$. Thus $T$ is nonabelian simple and lies outside $\mathcal C$. In particular the [residual](../11_residuals/1_generation.md#11_residuals/1_generation::def::residual) cutoff gives

   $$
    \log|T|>(\log 2)W^{5/2}>1000r_0^2\log(2r_0)+1,
   $$

   since $r_0^2\log(2r_0)=O(W^{2/5}\log W)$. Put $l=\lceil\exp(1000r_0^2\log(2r_0))\rceil$. Then $l<|T|$ and $\log l=o(W)$. Choose $l$ words of $F$-length at most $l$ with distinct images in $T$. In the image alphabet every ball grows by at least one until it fills $T$, since equality of successive balls implies stability under the generators.

2. **A tree of commutators.** Use the left differences $u^{-1}v$ of the chosen words, one per unordered pair in a fixed order, as leaves. Repeat leaves to reach the next power of two and form a balanced binary tree. Every leaf has nonidentity image. Given two children $b,c$ with nonidentity images, set

   $$
                  v=[b,c^g],\qquad p=[v,v^{g'}],
   $$

   and use $p$ as parent. We take $c^g=gcg^{-1}$ and $[b,a]=bab^{-1}a^{-1}$. By [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack), $\log|T|\le X<Y$. Apply [normal_generation](../1_foundations/1_notation.md#1_foundations/1_notation::lem::normal_generation) in $T$ first to the images of $b,c$ and then to the image of $v$ paired with itself. Lifting the conjugating words letter by letter gives $g,g'$ of length at most $J=\lceil3Y\rceil$ in $F$, with both $v$ and $p$ nonidentity in the quotient.

   If both children have length at most $t$, these expansions have lengths at most $4t+4J$ and $16t+20J$, respectively. Starting at $2l$ and iterating for $O(\log l)$ levels gives length $(lY)^{O(1)}=P^{o(1)}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Let $w$ be the root. It has nonidentity image.

   Enlarge $F$ by the chosen words, all nodes, all $v,g,g'$ and their inverses. For each left difference and each of the two commutators at a node, also include every prefix of its expansion and the inverse of every prefix. Here an input word or a conjugator counts as one factor, so each expansion has at most eight factors. The length bounds just obtained apply to these prefixes as well. This gives $F_1$.

3. **Compression and covering.** Assume the commutator bound for $E$ and put $a=\operatorname{rank}E$. Rank zero gives the assertion, so take $1\le a\le2r_0$. Use [polar](../1_foundations/1_notation.md#1_foundations/1_notation::lem::polar) on $F_1$ with $\eta=P^{-2}$. On the range of $E$ the resulting unitaries $T_x$ differ from the compressions by at most $P^{-4}$. For each expansion above, the unitary of the result differs from the product of the corresponding $T_x$ by at most

   $$
                    \zeta=7(\epsilon+4P^{-4}),
   $$

   by the prefix rule for a [model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model). Inverses are exact.

   Take a maximal $\delta/4$-separated subset of $\mathrm U(a)$ in operator norm. The open balls of radius $\delta/8$ about its points are disjoint in the real normed space of complex $a\times a$ matrices, and are contained in the ball of radius $1+\delta/8$ about zero. Lebesgue volume scales as radius to the power $2a^2$, so the subset has size at most

   $$
           (1+8/\delta)^{2a^2}
            \le (1+8r_0^{10})^{8r_0^2}<l .
   $$

   The strict inequality follows from $1+8r_0^{10}\le(2r_0)^{10}$. Maximality gives a cover of the unitary group by balls of radius $\delta/4$. Two of the $l$ initial unitaries are therefore within $\delta/2$, and the corresponding leaf has unitary within $\delta/2+\zeta\le\delta$ of $I$.

4. **Propagation to the root.** For unitaries $A,B$, the distance of $ABA^*B^*$ from $I$ is $\|AB-BA\|$. Subtracting $I$ from one input gives the upper bound $2\min(\|A-I\|,\|B-I\|)$, and subtracting it from both gives $2\|A-I\|\|B-I\|$. Unitary conjugation preserves distance from $I$. Thus if either child is within $\delta$ of $I$ after compression and polar correction, then

   $$
               \|T_v-I\|\le 2\delta+\zeta,\qquad
               \|T_p-I\|\le 2(2\delta+\zeta)^2+\zeta<\delta .
   $$

   Indeed $\zeta=o(\delta)$ and $\delta\to0$. Induction along the path from the selected leaf gives $\|T_w-I\|\le\delta$. The polar correction and the off-diagonal block of $U_w$ give $\|(I-U_w)E\|\le\delta+P^{-4}+P^{-2}\le2\delta$. $\blacksquare$

---

<a id="13_charges/4_test_words::lem::differences"></a>`lem::differences` << [as::test_group](#13_charges/4_test_words::as::test_group), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Lemma (A weighted estimate for random differences).**
One can choose a symmetric alphabet $F\subseteq F_1\subseteq F^{P^{o(1)}}$, a word $1\ne w\in F_1$ and a probability law $\mu$ on $F_1^{P^{12}}$ with the following properties. Put

$$
 B=\frac{2I-U_w-U_w^*}{2-2\operatorname{Re}\tau(U_w)} .
$$

We have $\tau(B)=1$ and $0\preceq B\preceq C_1I$. If $\omega$ is the law of $z=b^{-1}a$ for independent $a,b\sim\mu$, then

$$
          \sup_{\theta}\mathbb E_{z\sim\omega}
           |\operatorname{tr}(\theta U_z B)|^2\ll r_0^{-1},
$$

where $\theta$ runs over all states on $\mathbb C^d$.

**Proof.**
Take $F_1,w$ from [root_word](#13_charges/4_test_words::lem::root_word). All words of $F_1$-length at most $P^{30}$ are in $F^{P^{50}}$. The denominator defining $B$ is at least $2\gamma_*$ by the original trace gap<sup>[mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother)</sup>. The numerator is $(I-U_w)^*(I-U_w)$ of norm at most four, so the two claims about $B$ follow. Each projection satisfying the rank and commutator bounds in [root_word](#13_charges/4_test_words::lem::root_word) obeys

$$
          \|EB\|=\|BE\|\le \frac{2\|(I-U_w)E\|}{2\gamma_*}
                         \le C_1\delta .
$$

For some integer $0\le t<P^{12}$ we have $|F_1^{t+1}|\le (1+P^{-10})|F_1^t|$. Otherwise the logarithmic growth would exceed $P^2/2$, whereas $\log|L|\le Y=P^{o(1)}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Let $\mu$ be uniform on $F_1^t$. For $s\in F_1$ the law of $as$ differs from $\mu$ in total variation<sup>[information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)</sup> by at most $P^{-10}$, since the union of the two equal-sized supports lies in $F_1^{t+1}$.

For a unit vector $v$ let $A_v=\mathbb E_a U_a^*vv^*U_a$. It is a state and

$$
 \|[A_v,U_s]_{\rm add}\|
 =\|U_s^*A_vU_s-A_v\|\le2\epsilon+2P^{-10}.
$$

Indeed, replacing $U_aU_s$ by $U_{as}$ costs at most $\epsilon$ in each factor of the conjugation by the local product rule<sup>[model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)</sup>. The change in law costs at most its $\ell^1$ distance.

Choose $\alpha\in[1/(2r_0),1/r_0]$ at distance at least $1/(100r_0^2)$ from the spectrum of $A_v$. There are at most $4r_0$ eigenvalues at least $1/(4r_0)$, whose excluded intervals have total length at most $8/(100r_0)$. Smaller eigenvalues do not interfere.

The projection $E=\mathbf 1_{[\alpha,\infty)}(A_v)$ has rank at most $2r_0$. In an eigenbasis of $A_v$ with eigenvalues $\lambda_i$, an entry across the cut satisfies

$$
   |([E,U_s]_{\rm add})_{ij}|=|(U_s)_{ij}|
    =\frac{|([A_v,U_s]_{\rm add})_{ij}|}{|\lambda_i-\lambda_j|}.
$$

Entries of the first commutator on the same side vanish. Thus

$$
 \|[E,U_s]_{\rm add}\|
 \le 100d r_0^2 (2\epsilon+2P^{-10})\le P^{-2},
$$

since operator norm is bounded by $d$ times the maximum entry and $d\le Y^2=P^{o(1)}$. As $A_v\preceq E+I/r_0$, we get

$$
                   \|BA_vB\|\le\|EB\|^2+C_1^2/r_0\ll r_0^{-1}.
$$

For a unit vector $u$ fix $b$ and take $v=U_bu$. The error in replacing $U_{b^{-1}a}$ by $U_b^*U_a$ is at most $\epsilon$. As both scalar coefficients have modulus at most $C_1$ and differ by at most $C_1\epsilon$,

$$
 \mathbb E_a |u^*U_{b^{-1}a}Bu|^2
 \le u^*B A_v B u +2C_1^2\epsilon \ll r_0^{-1}.
$$

Average over $b$. For a general state use its spectral decomposition into a convex combination of $uu^*$ and the convexity of the squared modulus. $\blacksquare$

---

<a id="13_charges/4_test_words::lem::sequential"></a>`lem::sequential` << [as::test_group](#13_charges/4_test_words::as::test_group), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Correlation under successive binary measurements).**
Let $\omega$ be any finite law, with self-adjoint contractions $A_z,T_z$ on $\mathbb C^d$ indexed by its support. Suppose

$$
 \sup_{\theta}\mathbb E_{z\sim\omega}|\operatorname{tr}(\theta T_z)|\le \xi,\qquad
 \sup_{z'}\mathbb E_{z\sim\omega}\|[A_z,T_{z'}]_{\rm add}\|\le P^{-4},
$$

with the first supremum over states. Then for any positive integer $n_0$,

$$
   \mathbb E_z\tau(A_zT_z)
        \le \xi+n_0/P+\sqrt{2\log d/n_0}.
$$

**Proof.**

1. **Effect on a fixed observable.** For $e\in\{-1,1\}$ set

   $$
      K_{z,e}=\sqrt{(I+e A_z)/2},\qquad
      \Phi(T)=\mathbb E_z\sum_e K_{z,e}T K_{z,e}.
   $$

   Since $\sum_e K_{z,e}^2=I$, the map $\Phi$ is positive and unital. Applying it to $-\|T\|I\preceq T\preceq\|T\|I$ gives contractivity on self-adjoint matrices.

   Fix $z'$ and write $T=T_{z'}$. In an eigenbasis of $A_z$ with eigenvalues $a_i$, we have

   $$
   \begin{aligned}
     |([K_{z,e},T]_{\rm add})_{ij}|^2
        &\le \tfrac12 |a_i-a_j|\, |T_{ij}|^2\\
        &\le \|[A_z,T]_{\rm add}\|.
   \end{aligned}
   $$

   Here $(\sqrt u-\sqrt v)^2\le |u-v|$ for $u,v\ge0$ and $|T_{ij}|\le1$. Use $\Phi(T)-T=\mathbb E_z\sum_e [K_{z,e},T]_{\rm add} K_{z,e}$ and bound operator norm by $d$ times maximum entry for each commutator. Cauchy–Schwarz gives

   $$
   \|\Phi(T)-T\|\le2d\left(\mathbb E_z\|[A_z,T]_{\rm add}\|\right)^{1/2}
       \le2dP^{-2}\le P^{-1}.
   $$

   The last inequality uses $d\le Y^2=P^{o(1)}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). Telescoping with contractivity yields $\|\Phi^u(T_{z'})-T_{z'}\|\le u/P$ for all integers $u\ge0$.

2. **Histories and states.** Starting with $K_\varnothing=I$, at each step draw a fresh $z\sim\omega$ independently of the history $h$. For a history extended by $(z,e)$ put

   $$
      K_{h,z,e}=K_{z,e}K_h,\qquad
      p_h=\operatorname{tr}(K_h^*K_h),\qquad
      \theta_h=K_h^*K_h/p_h .
   $$

   Given $h,z$, choose $e$ with probability $p_{h,z,e}/p_h$, omitting zero-probability histories. Indeed $\sum_e K_{h,z,e}^*K_{h,z,e}=K_h^*K_h$, so the probabilities sum to one and

   $$
                  \mathbb E_{e\mid h,z}\theta_{h,z,e}=\theta_h .
   $$

   Fix the past $u$ samples and the next sample $z$. The conditional probability of a past sequence of signs is $p_h/d$ by cancellation of successive ratios. Multiply by the new sign probability and substitute the new state. For each past sign sequence, its contribution after summing the new sign is

   $$
   \begin{aligned}
     \sum_e\frac{p_{h,z,e}}{d}\,e\,\operatorname{tr}(T_z\theta_{h,z,e})
       &=\tau\left(T_zK_h^*\left(\sum_e e K_{z,e}^2\right)K_h\right)\\
       &=\tau(A_zK_h T_z K_h^*).
   \end{aligned}
   $$

   Terms of zero weight contribute zero also on the right. In $K_h T_z K_h^*$ the factors from the earliest step flank $T_z$. Summing their sign and averaging their sample applies $\Phi$ to $T_z$. Repeating in chronological order and finally averaging $z$ gives

   $$
    \mathbb E_{h,z,e}\,e\,\operatorname{tr}(T_z\theta_{h,z,e})
     =\mathbb E_z\tau(A_z\Phi^u(T_z))
     \ge\mathbb E_z\tau(A_zT_z)-u/P .
   $$

   The commutator estimate here averages the independent past samples with the new $z$ fixed. This argument never needs a bound on the diagonal mean $\mathbb E_z\|[A_z,T_z]_{\rm add}\|$. Also $\theta_h$ is fixed before the new sample, so

   $$
     \left|\mathbb E_{h,z,e}\,e\,\operatorname{tr}(T_z\theta_h)\right|
       \le \mathbb E_{h,z}|\operatorname{tr}(T_z\theta_h)|\le \xi .
   $$

   This uses only $|e|=1$, allowing the sign to depend on $z$.

3. **Summing the entropy loss.** For each fixed $h,z$ the conditional states have mean $\theta_h$. Part 1 of [binary](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::binary), applied to $T_z$, gives

   $$
   \mathbb E_{e\mid h,z}
       |\operatorname{tr}(T_z(\theta_{h,z,e}-\theta_h))|^2
       \le 2\left(S(\theta_h)-\mathbb E_{e\mid h,z} S(\theta_{h,z,e})\right).
   $$

   After averaging and summing over $u=0,\ldots,n_0-1$ the right sides telescope to at most $2\log d$, since $\theta_\varnothing=I/d$ and the final entropy is nonnegative. Choose a step uniformly among these $n_0$ steps and include this choice in the expectation below. Subtracting the old signed term from the new one, then applying Cauchy–Schwarz, gives

   $$
   \begin{aligned}
        \mathbb E_z\tau(A_zT_z)-n_0/P-\xi
           &\le\mathbb E\, e\,\operatorname{tr}(T_z(\theta_{h,z,e}-\theta_h))\\
           &\le\left(\mathbb E|\operatorname{tr}(T_z(\theta_{h,z,e}-\theta_h))|^2\right)^{1/2}
              \le \sqrt{2\log d/n_0} .\qquad\blacksquare
   \end{aligned}
   $$

---

<a id="13_charges/4_test_words::prop::test_words"></a>`prop::test_words` << [as::test_group](#13_charges/4_test_words::as::test_group)

**Proposition (One conjugating law for all pairs).**
One can choose a matrix $0\preceq B\preceq C_1 I$ with $\tau(B)=1$, a probability law $\nu$ on $F^{P^{50}}$, and elements $x_1,\ldots,x_k\in F^{P^{50}}$ so that the matrices

$$
 D'_{ba}=\mathbb E_{y\sim\nu} U_y^*U_{x_b}^*U_{x_a} B U_y
$$

satisfy $\sum_{a,b=1}^k\|D'_{ba}\|_{\rm av}^2\ll k$. The elements may repeat.

**Proof.**

1. **A single convex combination.** Use $F_1,w,B,\mu,\omega$ from [differences](#13_charges/4_test_words::lem::differences). Write $D_z=U_z B/C_1$ for $z$ in the support of $\omega$. These matrices are contractions. On families indexed by this support take the real Hilbert space with

   $$
       (C,D)_\omega=\operatorname{Re}\mathbb E_{z\sim\omega}
                         \tau(C_z^*D_z),\qquad
       \|C\|_\omega^2=(C,C)_\omega .
   $$

   For each integer $0\le t\le P^{25}$ take the compact convex hull

   $$
       \mathcal K_t=\operatorname{conv}
         \{(U_y^*D_z U_y)_z:y\in F_1^t\}.
   $$

   All words used here and below of $F_1$-length up to $P^{30}$ have $F$-length at most $P^{50}$. Let $C(t)$ be the point in $\mathcal K_t$ nearest zero. The hulls are increasing by inclusion and all contain $D$. The values $\|C(t)\|_\omega^2$ form a nonincreasing sequence in $[0,1]$.

   Comparing at the $P^{12}+1$ multiples of $q=P^{13}$ from $0$ to $P^{25}$ yields a $t$ with

   $$
      t+q\le P^{25},\qquad
      \|C(t)\|_\omega^2-\|C(t+q)\|_\omega^2\le P^{-12}.
   $$

   Put $C=C(t)$. Membership in the convex hull of the families supplies a single law $\nu$ on $F_1^t$ for which $C_z=\mathbb E_{y\sim\nu}U_y^*D_zU_y$ for every $z$. Each $C_z$ is a contraction. For $F'\in\mathcal K_t$, taking the right derivative of the squared norm on the segment from $C$ to $F'$ gives $(C,F'-C)_\omega\ge0$. In particular

   $$
                      (C,D)_\omega\ge \|C\|_\omega^2 .
   $$

2. **Commutation in mean.** For a fixed $g\in F_1^q$ put $\widetilde C_z=U_g^*C_z U_g$. Replacing $U_yU_g$ by $U_{yg}$ inside this average gives a point $F'$ of $\mathcal K_{t+q}$ with $\|\widetilde C-F'\|_\omega\le2\epsilon$, by local multiplication<sup>[model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model)</sup>. Write $C_+=C(t+q)$. The segment inequality at $C_+$ gives

   $$
                 \|F''-C_+\|_\omega^2
                  \le\|F''\|_\omega^2-\|C_+\|_\omega^2
                       \qquad(F''\in\mathcal K_{t+q}).
   $$

   For $F''=C$ the upper bound is at most $P^{-12}$. For $F''=F'$ use $\|F'\|_\omega\le\|C\|_\omega+2\epsilon$ since conjugation preserves this norm. The bound is then at most $P^{-12}+4\epsilon+4\epsilon^2$. Thus $\|\widetilde C-C\|_\omega\ll P^{-6}$, uniformly in $g$. By Cauchy–Schwarz and $d\le Y^2=P^{o(1)}$,

   $$
     \mathbb E_z\|[C_z,U_g]_{\rm add}\|
              \le\sqrt d\,\|\widetilde C-C\|_\omega\le P^{-5}.
   $$

   Taking adjoints and using $g^{-1}$ gives the same conclusion for $C_z^*$. For each fixed $z'$ in the support of $\omega$, we have $z'\in F_1^{2P^{12}}\subseteq F_1^q$. The matrix $B$ is a linear combination of $I,U_w,U_{w^{-1}}$ with bounded coefficients by the trace gap<sup>[mother](../10_scales/2_mother.md#10_scales/2_mother::def::mother)</sup>. The product rule $[A,BC]_{\rm add}=[A,B]_{\rm add} C+B[A,C]_{\rm add}$ therefore gives

   $$
     \mathbb E_z\|[C_z,D_{z'}]_{\rm add}\|\ll P^{-5}
   $$

   and the same estimate with either or both matrices replaced by their adjoints. The estimate is uniform in the fixed $z'$.

3. **Estimating the family.** For a matrix $A$ put $\operatorname{Re}A=(A+A^*)/2$ and $\operatorname{Im}A=(A-A^*)/(2\mathrm i)$. We have

   $$
   (C,D)_\omega
     =\mathbb E_z\tau((\operatorname{Re} C_z)(\operatorname{Re} D_z))
       +\mathbb E_z\tau((\operatorname{Im} C_z)(\operatorname{Im} D_z)),
   $$

   since the trace of a product of two self-adjoint matrices is real. Select the larger of the two expectations and use its pair of self-adjoint contractions $A_z,T_z$ for all $z$. Then

   $$
     \tfrac12\|C\|_\omega^2\le\mathbb E_z\tau(A_z T_z),\qquad
     \sup_{z'}\mathbb E_z\|[A_z,T_{z'}]_{\rm add}\|\le P^{-4}.
   $$

   For every state $\theta$, $|\operatorname{tr}(\theta T_z)|\le|\operatorname{tr}(\theta D_z)|$. By Cauchy–Schwarz and [differences](#13_charges/4_test_words::lem::differences), the expectation of this last modulus is $O(r_0^{-1/2})$. Apply [sequential](#13_charges/4_test_words::lem::sequential) with $n_0=\lceil P^{1/3}\rceil$. Since $\log d\le2\log Y=O(W)$ and $W=P^{o(1)}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack),

   $$
       \tfrac12\|C\|_\omega^2
          \le O(r_0^{-1/2})+n_0/P+\sqrt{2\log d/n_0}
          \ll r_0^{-1/2} .
   $$

   By the definition of $C$ this gives

   $$
     \mathbb E_{z\sim\omega}
       \left\|\mathbb E_{y\sim\nu}U_y^* U_z B U_y\right\|_{\rm av}^2
       \ll r_0^{-1/2}.
   $$

4. **Fixing the tests.** With $\nu$ now fixed, sample $x_1,\ldots,x_k$ independently from $\mu$. For $a\ne b$ the difference $x_b^{-1}x_a$ has law $\omega$. Replacing its matrix by $U_{x_b}^*U_{x_a}$ changes the inner average by at most $C_1\epsilon$ in operator norm, hence also in $\|\cdot\|_{\rm av}$. The two averages have norm at most $C_1$, so their squared norms differ by at most $2C_1^2\epsilon$. For $a=b$ the bound $\|D'_{aa}\|_{\rm av}\le C_1$ suffices. By linearity of expectation,

   $$
       \mathbb E_{x_1,\ldots,x_k}\sum_{a,b}\|D'_{ba}\|_{\rm av}^2
        \ll k+k^2(r_0^{-1/2}+\epsilon)\ll k ,
   $$

   since $k^2 r_0^{-1/2}=O(1)$. Choose one realization with squared sum at most its expectation. No independence between different pairs was used. $\blacksquare$
