---
namespace: 21_separation/1_states
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../8_moments/1_tests.md
  - ../8_moments/3_detection.md
  - ../10_scales/1_parameters.md
  - ../11_residuals/2_quotients.md
  - ../11_residuals/4_tests.md
  - ../12_states/1_state.md
  - ../12_states/3_disjoint.md
  - ../19_paths/3_rank.md
  - ../19_paths/5_setting.md
---

# States on a separating segment

A spectral projection of the path gives a space on which to test short words. We first obtain a common lower bound for displacement in a matrix state. When the centralizer intersections are small enough, a second construction gives a gap for the absolute values of the coefficients.

We use $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$. In both the group and the corresponding matrix words we write factors in the same order, with the rightmost acting first.

---

<a id="21_separation/1_states::as::separated"></a>`as::separated` << [19_paths/5_setting::as::active](../19_paths/5_setting.md#19_paths/5_setting::as::active), [19_paths/3_rank::def::path](../19_paths/3_rank.md#19_paths/3_rank::def::path), [19_paths/3_rank::def::separation](../19_paths/3_rank.md#19_paths/3_rank::def::separation), [12_states/1_state::def::state](../12_states/1_state.md#12_states/1_state::def::state), [12_states/1_state::as::ready](../12_states/1_state.md#12_states/1_state::as::ready), [10_scales/1_parameters::as::scales](../10_scales/1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Assumption (Choice of segment).**
Assume [active](../19_paths/5_setting.md#19_paths/5_setting::as::active) and that the path separates. By [large](../19_paths/5_setting.md#19_paths/5_setting::as::large) the generating table is $A_0=D_1$, with $b=f=h(D_1)\ge b_*$, and we have the query bound of [ready](../12_states/1_state.md#12_states/1_state::as::ready). Fix a separating segment and use the complexification of the exact action $x\mapsto U_x$ on the coset space. Write $\Pi$ for the projection of this segment and set

$$
 \mathcal E=\operatorname{im}\Pi,\qquad d=\dim\mathcal E,\qquad \nu=fR^{-200}.
$$

We identify matrices on $\mathcal E$ with their extensions by zero when used with the full action. A matrix state $\omega$ is a positive semidefinite matrix of trace one. We call it admissible here if it is supported on $\mathcal E$ and satisfies $\nu\|\omega\|\le1$. All conclusions are for sufficiently large indices under these assumptions.

---

<a id="21_separation/1_states::def::intersections"></a>`def::intersections` << [as::separated](#21_separation/1_states::as::separated), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Definition (Maximum centralizer intersection).**
For $t>0$ put

$$
 \Gamma(t)=\max_{1\ne x\in D_t} h(C_Q(x)\cap D_t),\qquad
 \Gamma_a=\Gamma(R^a),\qquad \eta=\frac1{\ell\sqrt j}.
$$

Use zero for an empty maximum. Both the set of tests and the set intersected with each centralizer increase with $t$, so $\Gamma(t)$ is nondecreasing.

---

<a id="21_separation/1_states::lem::compression"></a>`lem::compression` << [as::separated](#21_separation/1_states::as::separated), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Compression and comparison of words).**
We have

$$
 \nu<\tfrac14 fR^{-180}<d\ll\frac f{j\ell},\qquad
 \|\Pi U_g-U_g\Pi\|_2\le R^{-249}\sqrt f\quad(g\in D_R).
$$

There are unitaries $\pi(g)$ on $\mathcal E$ for $g\in D_R$, preserving identity and inversion, with

$$
 \begin{aligned}
 \|U_{g_1\cdots g_n}\Pi-\pi(g_1)\cdots\pi(g_n)\Pi\|_2
   &\le 2n R^{-249}\sqrt f &&(g_1,\ldots,g_n\in D_R),\\
 \|\pi(x)\pi(y)-\pi(xy)\|_2&\le 6R^{-249}\sqrt f &&(x,y,xy\in D_R).
 \end{aligned}
$$

The word estimate requires only the letters to lie in $D_R$. For a matrix state $\omega=\Pi\omega\Pi$ and $g\in D_R$,

$$
 \|(U_g-\pi(g))\sqrt\omega\|_2\le 2 R^{-149}\sqrt{\nu\|\omega\|},\qquad
 \|(I-\Pi)U_g\sqrt\omega\|_2\le R^{-149}\sqrt{\nu\|\omega\|}.
$$

**Proof.**
Use parts 2 and 3 of [paths](../19_paths/3_rank.md#19_paths/3_rank::prop::paths) at the initial center $v$, with $J\le .001 f$. This gives the upper bound on $d$ and the commutator estimate. Since $h(D_1)=f>0$, there exists $1\ne y\in D_1$. By [separation](../19_paths/3_rank.md#19_paths/3_rank::def::separation),

$$
         2\sqrt d\ge\|(U_y-I)\Pi\|_2>R^{-90}\sqrt f .
$$

The lower bounds follow, so in particular $\Pi/d$ is admissible.

On $\mathcal E$ put $T_g=\Pi U_g\Pi$. In a singular value decomposition of $T_g$ replace every singular value by one to obtain $\pi(g)$. Do this once for each pair of distinct inverses, using the adjoint for the other member. For $g=g^{-1}$ use the signs of the eigenvalues of the self-adjoint $T_g$, choosing $+1$ on the kernel. This also gives $\pi(1)=I$ on $\mathcal E$. Since $0\le s\le1$ implies $(1-s)^2\le1-s^2$, summing over the singular values gives

$$
 \|T_g-\pi(g)\|_2^2\le d-\|T_g\|_2^2
   =\|(I-\Pi)U_g\Pi\|_2^2
   \le\|U_g\Pi-\Pi U_g\|_2^2 .
$$

Thus $\|U_g\Pi-\pi(g)\Pi\|_2\le2R^{-249}\sqrt f$. In an ordered product replace the letters from right to left. At each replacement the suffix acts unitarily on $\mathcal E$ and the prefix unitarily on the full space, so the same bound applies to the change. Summing gives the word estimate. Comparing the two letters $x,y$ and the one letter $xy$ with the same exact product gives the second bound.

For the last estimates multiply on the right by $\sqrt\omega=\Pi\sqrt\omega$, using $\|\sqrt\omega\|=\sqrt{\|\omega\|}$ and $R^{-249}\sqrt f=R^{-149}\sqrt\nu$. $\blacksquare$

---

<a id="21_separation/1_states::lem::alternative"></a>`lem::alternative` << [as::separated](#21_separation/1_states::as::separated), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Averaging the tests).**
Let $0<\theta<1$ and let $B_i$ be any collection of matrices on $\mathcal E$ with $0\preceq B_i\preceq4I$. If no admissible state has $\operatorname{tr}(\omega B_i)\ge\theta$ for all $i$, then a probability law with finite support on the indices satisfies

$$
        \mathbb E B_i\preceq 2\theta I+Z,\qquad
        Z\succeq0,\qquad \operatorname{tr} Z\le4\nu .
$$

**Proof.**
The admissible states form a nonempty compact convex set by [compression](#21_separation/1_states::lem::compression). Each test gives a closed constraint, so finitely many already have no common solution. For these $n$ tests the compact convex set of expectation vectors is disjoint from $[\theta,\infty)^n$. Choose nearest points $z$ in the first set and $z^+$ in the second, and put $u=z^+-z$. Coordinatewise $z_i^+=\max(z_i,\theta)$, so $u\ge0$, $u\ne0$ and $u\cdot z^+=\theta\sum_i u_i$.

For every expectation vector $z'$ we have $u\cdot(z'-z)\le0$ by differentiating the squared distance to $z^+$ on the segment from $z$ to $z'$. Thus $u\cdot z'\le u\cdot z<u\cdot z^+$. With probabilities proportional to $u_i$, the average $B=\mathbb E B_i$ has expectation less than $\theta$ in every admissible state.

The spectral subspace of $B$ for eigenvalues above $2\theta$ has dimension less than $\nu$. Otherwise its normalized projection would be admissible and have expectation greater than $2\theta$. Taking $Z$ to be four times its projection proves the assertion, including when $\nu<1$. $\blacksquare$

---

<a id="21_separation/1_states::lem::weak"></a>`lem::weak` << [as::separated](#21_separation/1_states::as::separated), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Displacement on the larger ball).**
There is an admissible matrix state $\omega$ such that

$$
       \|(U_x-I)\sqrt\omega\|_2\ge W^{-2}
                   \qquad(1\ne x\in D_{R^{.1}}).
$$

**Proof.**

1. **Selecting a conjugate.**
   Put $A_0=D_1$ and use the bound $M=O(W)$ of [limit](../11_residuals/2_quotients.md#11_residuals/2_quotients::def::limit). For every $1\ne y\in D_{R^{.115}}$ and every law on $D_{R^{.1}}\setminus\{1\}$ there exists $g\in A_0^M$ with

   $$
                       \Pr_x([x,y^g]\ne1)\ge1/M .
   $$

   Indeed $A_0$ generates $Q$. Its members, $y$, and all the candidates $x$ have lengths at most $2P^5$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack) and [representatives](../12_states/1_state.md#12_states/1_state::lem::representatives). If $[x,y^Q]=1$ then $[x^Q,y]=1$ by [disjoint](../12_states/3_disjoint.md#12_states/3_disjoint::def::disjoint), contradicting [active](../19_paths/5_setting.md#19_paths/5_setting::as::active). Thus [orbit](../11_residuals/4_tests.md#11_residuals/4_tests::lem::orbit) supplies fewer than $M$ conjugators in $A_0^M$ whose noncommutation events cover the candidates. The probability bound follows by summing.

2. **Reducing the displacement of a word.**
   Use the unitaries of [compression](#21_separation/1_states::lem::compression) and put $B_x=\pi(x)-I$ on $\mathcal E$. Suppose no admissible $\omega$ satisfies $\|B_x\sqrt\omega\|_2\ge2W^{-2}$ for all these $x$. Since $B_x$ is normal, [alternative](#21_separation/1_states::lem::alternative) for the tests $B_x^*B_x$ at $\theta=4W^{-4}$ gives a law with

   $$
      \mathbb E B_x^*B_x=\mathbb E B_xB_x^*
            \preceq 8W^{-4}I+Z,\qquad Z\succeq0,\qquad
      \operatorname{tr}Z\le4\nu .
   $$

   Take a word in letters from $D_R$ representing a nonidentity $y$ in the range of step 1. Denote the product of the corresponding unitaries $\pi$ in the same order by $V$ and put $\lambda_V=\|V-I\|_2^2$. Choose $g$ by step 1 for this law. Since $g\in A_0^M\subseteq D_M\subseteq D_R$, we can form

   $$
          T=\pi(g)(V-I)\pi(g)^*,\qquad
          y'=[x,y^g],\qquad V'=[\pi(x),I+T] .
   $$

   The brackets here are multiplicative commutators. Inversion is exact, so $V'$ is the matrix product for the expanded word representing $y'$. Then $\|T\|\le2$ and $\|T\|_2^2=\lambda_V$. We have

   $$
       V'-I=(B_xT-TB_x)\pi(x)^*(I+T)^* .
   $$

   The right factors are unitary. From the two orders of the preceding matrix bound,

   $$
    \begin{aligned}
     \mathbb E\|B_xT\|_2^2
         &=\operatorname{tr}\big(T^*(\mathbb E B_x^*B_x)T\big)
             \le8W^{-4}\lambda_V+4\operatorname{tr}Z,\\
     \mathbb E\|TB_x\|_2^2
         &=\operatorname{tr}\big(T(\mathbb E B_xB_x^*)T^*\big)
             \le8W^{-4}\lambda_V+4\operatorname{tr}Z .
    \end{aligned}
   $$

   Twice the sum bounds $\mathbb E\lambda_{V'}$ by the squared triangle inequality. Since $y'\ne1$ with probability at least $1/M$, some such choice has

   $$
            \lambda_{V'}\le 32MW^{-4}\lambda_V+64M\nu .
   $$

3. **Iteration and comparison with the exact action.**
   Start with one nonidentity letter in $D_1$ and perform $n=\lfloor .01\log R\rfloor$ steps. Count $g$ as one letter of displacement at most $M$ by [displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement). Each of $x,g$ and their inverses is in $D_{R^{.1}}$ eventually. Length in these letters grows by the rule $l\mapsto2l+6$, from $l=1$. Thus every intermediate word has displacement at most

   $$
       7\cdot2^n R^{.1}\le 7R^{.1+.01\log2}<R^{.115}
   $$

   by the product rule for [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls). This verifies the repeated use of step 1.

   Initially $\lambda_V\le4d$, and $32MW^{-4}\le W^{-2}$ eventually. Summing the error terms as a geometric series gives for the last matrix $V$

   $$
          \lambda_V\le4d W^{-2n}+128M\nu=o(fR^{-180}).
   $$

   In fact $2n\log W/\log R\to\infty$, while $M=R^{o(1)}$ by [slack](../10_scales/1_parameters.md#10_scales/1_parameters::lem::slack). The word estimate of [compression](#21_separation/1_states::lem::compression), using exact inversion, gives for its nonidentity group element $y$

   $$
       \|(U_y-I)\Pi\|_2\le\sqrt{\lambda_V}+14\cdot2^n R^{-249}\sqrt f
                       =o(R^{-90}\sqrt f).
   $$

   This contradicts [separation](../19_paths/3_rank.md#19_paths/3_rank::def::separation), since $.115<1/8$. Hence a common admissible $\omega$ exists for the compressed tests. By [compression](#21_separation/1_states::lem::compression), returning to $U_x$ costs at most $2R^{-149}=o(W^{-2})$, which proves the result. $\blacksquare$

---

<a id="21_separation/1_states::lem::strong"></a>`lem::strong` << [as::separated](#21_separation/1_states::as::separated), [def::intersections](#21_separation/1_states::def::intersections), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient)

**Lemma (An absolute coefficient gap).**
Suppose $\Gamma_{.08}<.1 f$. For the unitaries of [compression](#21_separation/1_states::lem::compression) there exists an admissible matrix state $\omega_0$ satisfying

$$
 \big|\operatorname{tr}(\omega_0\pi(x))\big|\le1-1/64,\qquad
 \|(U_x-I)\sqrt{\omega_0}\|_2\ge1/8
                    \qquad(1\ne x\in D_{R^{.05}}).
$$

**Proof.**

1. **Tests over all phases.**
   For a unitary $V$ and a matrix state $\omega$ on $\mathcal E$,

   $$
    \min_{|\zeta|=1}\operatorname{tr}\big(\omega(V-\zeta I)(V-\zeta I)^*\big)
        =2-2|\operatorname{tr}(\omega V)| .
   $$

   Indeed the trace before minimization equals $2-2\operatorname{Re}(\bar\zeta\operatorname{tr}(\omega V))$. Suppose the asserted coefficient bound fails for every admissible state. By [alternative](#21_separation/1_states::lem::alternative) with $\theta=1/32$, there is a finite law on triples $(x,V,\zeta)$, with $1\ne x\in D_{R^{.05}}$, $V=\pi(x)$ and $|\zeta|=1$, for which

   $$
     M_0=\mathbb E(V-\zeta I)(V-\zeta I)^*
          \preceq I/16+Z_0,\qquad Z_0\succeq0,\qquad
     \operatorname{tr} Z_0\le4\nu .
   $$

2. **Combining two independent words.**
   From a law at level $i$, take independent triples $(x,V,\zeta)$ and $(y,V',\xi)$ of this law. Given the triples, take $g$ uniform on $D_1$ conditioned on $[x^g,y]\ne1$. Use as the new triple

   $$
              \big([x^g,y],\ [\pi(g)V\pi(g)^*,V'],\ 1\big).
   $$

   Here again the commutators are multiplicative. We do this up to level $n=\lceil\log_2(400\log R)\rceil$. Each matrix is the product for the corresponding group word, with one factor for each initial letter or conjugator and with adjoints for inverses. Starting at length one, an upper bound on the length changes by $l\mapsto4l+4$. The lengths are $O(4^n)=O((\log R)^2)$. Hence all words and the conjugates $x^g$ lie in $D_{R^{.08}}$ by [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), since each letter lies in $D_{R^{.05}}$.

   For fixed triples with both labels nonidentity, failure of the condition requires $x^g\in C_Q(y)\cap D_{R^{.08}}$, giving at most $e^{\Gamma_{.08}}$ possible images. For each image fix one $g_0$ giving it. Then $g_0^{-1}g\in C_Q(x)\cap D_2$, leaving at most $e^{\Gamma_{.08}}$ choices of $g$. The failure probability before conditioning is thus at most

   $$
                    \exp(2\Gamma_{.08}-f)\le e^{-.8f}<1/10 .
   $$

   This proves inductively that the construction is possible and that every new label is nonidentity. For any positive semidefinite matrix depending on the triples and $g$, its average under this procedure is bounded above by $10/9$ times the average with independent uniform $g$. This follows for each pair of triples by inserting the indicator of success and dividing by its conditional probability.

3. **Second moments.**
   Denote the moment in step 1 for the law at level $i$ by $M_i$ and suppose $M_i\preceq c_i I+Z_i$, $Z_i\succeq0$, $0<c_i\le1/16$. Before conditioning, fix $g$ and write

   $$
         T_1=\pi(g)(V-\zeta I)\pi(g)^*,\qquad T_2=V'-\xi I,
         \qquad Z_i^g=\pi(g)Z_i\pi(g)^* .
   $$

   The parent matrix minus $I$ is $(T_1T_2-T_2T_1)$ times a unitary on the right, since subtracting scalar matrices preserves the additive commutator. Its product with its adjoint is bounded by

   $$
             2T_1T_2T_2^*T_1^*+2T_2T_1T_1^*T_2^* ,
   $$

   by positivity of $(T_1T_2+T_2T_1)(T_1T_2+T_2T_1)^*$. The two triples are independent. Averaging from the inside out gives

   $$
    \begin{aligned}
    \mathbb E T_1T_2T_2^*T_1^*
      &\preceq c_i^2 I+c_i Z_i^g+\mathbb E T_1 Z_i T_1^*,\\
    \mathbb E T_2T_1T_1^*T_2^*
      &\preceq c_i^2 I+c_i Z_i+\mathbb E T_2 Z_i^g T_2^* .
    \end{aligned}
   $$

   The positive terms after the scalar on each line have total trace at most $(c_i+4)\operatorname{tr} Z_i$ since $\|T_1\|,\|T_2\|\le2$. Average over uniform $g$ and use the factor $10/9$ from step 2. Since $(10/9)\cdot4<8$ and $(10/9)\cdot4(c_i+4)<32$, we may take

   $$
       c_0=1/16,\qquad c_{i+1}=8c_i^2,\qquad
       Z_{i+1}\succeq0,\qquad
       \operatorname{tr} Z_{i+1}\le32\operatorname{tr}Z_i .
   $$

   In particular $c_i=2^{-2^i}/8$ remains at most $1/16$.

4. **The final word.**
   The phase at level $n$ is one. By [compression](#21_separation/1_states::lem::compression),

   $$
     \mathbb E\|V-I\|_2^2=\operatorname{tr}M_n
           \le d\cdot2^{-2^n}/8+4\cdot32^n fR^{-200}
           <fR^{-190}.
   $$

   Indeed $2^{-2^n}\le R^{-400\log 2}$ and $32^n=O((\log R)^5)$. Some word satisfies $\|V-I\|_2^2<fR^{-190}$, and its nonidentity label $x$ satisfies

   $$
     \|(U_x-I)\Pi\|_2
         \le \sqrt f\big(R^{-95}+O(4^nR^{-249})\big)
         <R^{-90}\sqrt f
   $$

   by the same word comparison. This contradicts [separation](../19_paths/3_rank.md#19_paths/3_rank::def::separation). Hence the coefficient bound holds for some admissible $\omega_0$. With $\zeta=1$ in step 1 it gives $\|(\pi(x)-I)\sqrt{\omega_0}\|_2\ge1/\sqrt{32}$. Transferring by [compression](#21_separation/1_states::lem::compression) costs at most $2R^{-149}$, giving the stated displacement bound. $\blacksquare$

---

<a id="21_separation/1_states::lem::coefficients"></a>`lem::coefficients` << [as::separated](#21_separation/1_states::as::separated), [def::intersections](#21_separation/1_states::def::intersections), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Small coefficients on a fixed ball).**
Assume $\Gamma_{.08}<.1 f$. Along a sequence take $w\to\infty$ with $w=o(\log R)$ and $w^2=o(f)$. Suppose $t\ge1$ and

$$
   tw^6\le R^{.05},\qquad
   h(D_{tw^6})-h(D_t)=o(f),\qquad w\Gamma(tw^6)=o(f).
$$

Then for all sufficiently large indices there exists a matrix state $\sigma=\Pi\sigma\Pi$, which can be chosen real, such that

$$
 \begin{aligned}
    \nu\|\sigma\|&=O(1),\\
    |\operatorname{tr}(\sigma U_z)|&\le3e^{-w} &&(1\ne z\in D_{R^{.05}}),\\
    \|(I-\Pi)U_z\sqrt\sigma\|_2&\ll R^{-149} &&(z\in D_R).
 \end{aligned}
$$

**Proof.**
Take $V_z=D_{tz}$ and $\Omega=D_R$. Use the unitaries from [compression](#21_separation/1_states::lem::compression), density scale $a_0=\nu$ and radius $L=w^6$ with $n=\lceil w^2\rceil$ in [screen](../8_moments/1_tests.md#8_moments/1_tests::as::screen). The balls are increasing by [displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement). Their first logarithmic size is $H_0=h(D_t)\ge f$, and the stated increment gives $h(V_L)=H_0+o(H_0)$. We have $L\ge20n^2$ eventually and $V_L\subseteq\Omega$.

For a unit matrix vector $v_0$ and contraction $T$, [density](../8_moments/1_tests.md#8_moments/1_tests::def::density) bounds the multiplication error on $Tv_0$ by

$$
       6R^{-249}\sqrt{f/\nu}\sqrt{\beta(v_0)}
             =6R^{-149}\sqrt{\beta(v_0)},\qquad
       \beta(v_0)=\nu\|v_0v_0^*\| .
$$

This suffices since $6R^{-149}=o(e^{-100w})$. The hypothesis on $\Gamma(tw^6)$ gives the full ball bound in [fibers](../8_moments/1_tests.md#8_moments/1_tests::as::fibers). By [strong](#21_separation/1_states::lem::strong) an initial state of density at most one has absolute coefficient gap $1/64$ on every nonidentity element of $V_2\subseteq D_{R^{.05}}$, hence on all the [retained](../8_moments/1_tests.md#8_moments/1_tests::def::retained) tests.

Put $s=R^{.05}$, so $2t\le s$ eventually. Use part 1 of [detection](../8_moments/3_detection.md#8_moments/3_detection::thm::detection) with both the averaging and the output radius equal to $s/t$. The required larger ball is $D_{3s+t}\subseteq D_{4s}\subseteq\Omega$. Since $4s\le R^{.08}$, [large](../19_paths/5_setting.md#19_paths/5_setting::as::large) and [intersections](#21_separation/1_states::def::intersections) give

$$
 \begin{aligned}
  \log\frac{|D_{3s+t}|}{|D_s|}+\max_{1\ne z\in D_s}h(C_Q(z)\cap D_{2s})
   &\le h(D_{4s})-h(D_s)+\Gamma(4s)\\
   &\le(.001+.1)f<H_0/4 .
 \end{aligned}
$$

Thus a single state $\sigma$ on $\mathcal E$ has $\nu\|\sigma\|=O(1)$ and $|\operatorname{tr}(\sigma\pi(z))|\le2e^{-w}$ throughout $D_s\setminus\{1\}$. The coefficient error on returning to $U_z$ is at most

$$
       \|\sqrt\sigma\|_2\|(U_z-\pi(z))\sqrt\sigma\|_2
               \ll R^{-149}=o(e^{-w})
$$

by [compression](#21_separation/1_states::lem::compression). In the original real basis $U_z$ is real by [state](../12_states/1_state.md#12_states/1_state::def::state), and $\Pi$ is a spectral projection of a real symmetric matrix by [path](../19_paths/3_rank.md#19_paths/3_rank::def::path). Hence averaging this state with its complex conjugate retains the support and norm bounds and takes the real part of each exact coefficient. The last estimate follows directly from [compression](#21_separation/1_states::lem::compression) for the resulting state. $\blacksquare$
