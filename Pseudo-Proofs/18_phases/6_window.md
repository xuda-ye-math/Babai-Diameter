---
namespace: 18_phases/6_window
imports:
  - 1_data.md
  - 3_characters.md
  - 4_peak.md
  - 5_forms.md
  - ../17_shifts/4_cyclotomic.md
---

# Bounding the height by counting in the abelian subgroup

A point may give a small quotient if many slots in its multilinear form are frozen. We select two nearby numbers of free slots for which the logarithms of the quotient orders are comparable. This lets one prescribed zero suppress all later contributions, while the smaller quotient still supplies many choices.

---

<a id="18_phases/6_window::lem::height_bound"></a>`lem::height_bound` << [18_phases/1_data::as::phase_data](1_data.md#18_phases/1_data::as::phase_data), [18_phases/1_data::as::correction](1_data.md#18_phases/1_data::as::correction), [18_phases/4_peak::def::height](4_peak.md#18_phases/4_peak::def::height)

**Lemma (Single-axis height bound).**
Under the block and phase assumptions and correction at prescribed quotients, uniformly over the axes,

$$
                h\ll W'\log(2W')+\frac{\Gamma}{W'\Lambda}.
$$

In particular $h\le T_*=\lceil W_+K^{100t}\rceil$ for all sufficiently large $X$.

**Proof.**

1. **Producing an integral expression for each degree.**
   Put

   $$
      a=\lceil W'\rceil,\qquad
      m=\lceil\log_2(2+W'/\log 2)\rceil,\qquad s=(m+1)a .
   $$

   We may assume $h\ge8s+40$, as otherwise the first term of the estimate suffices. In particular $h\to\infty$ on these cases, so use [high_axis](5_forms.md#18_phases/5_forms::as::high_axis) and choose the seed $x$ of [high_differences](5_forms.md#18_phases/5_forms::lem::high_differences). Write $I=I_{\mathcal A}$.

   Take all odd $n$ with $1\le n\le\lfloor h/4\rfloor$. Fix one, and take $P_n$ from [factorial_difference](../17_shifts/4_cyclotomic.md#17_shifts/4_cyclotomic::lem::factorial_difference). It satisfies

   $$
       P_n(b)\equiv (b-1)^n\big(c+d_*(b-1)\big)\pmod{I^{n+2}},
                        \qquad c=n!.
   $$

   Both $|c|$ and $|d_*|$ are at most $\exp(O(h\log(2h)))$. Indeed the coefficient at $(T-1)^{n+1}$ is bounded by the coefficient one-norm of $P_n$ times $(1+\deg P_n)^{n+1}$. Thus we may use [orbit_forms](5_forms.md#18_phases/5_forms::lem::orbit_forms) with these $s,c,d_*$ to obtain $\mathcal T$ and $B_y$.

   Put $r=n+a$ and, for $a$ variable words $v_i$, use

   $$
        u(\mathbf v)=xP_n(b)\prod_{i=1}^a\delta_{v_i}
                      \in M I^r .
   $$

   For $s-a$ further words $w_j$ set

   $$
        D(\mathbf w)=e D_{s+n}\prod_{j=1}^{s-a}\delta_{w_j}.
   $$

   Since $s+n\le\lfloor h/2\rfloor-3$, part 1 of [high_differences](5_forms.md#18_phases/5_forms::lem::high_differences) gives

   $$
           M I^{r+2}D(\mathbf w)=0,\qquad
           u(\mathbf v)D(\mathbf w)=\mathcal T(\mathbf v,\mathbf w).
   $$

   For the second identity insert the displayed congruence for $P_n$. The remainder is killed by $e M I^{s+n+2}D_{s+n}=0$. These identities use the actual module action. The operator $D(\mathbf w)$ will only be applied for testing equality.

2. **Selecting the quotients.**
   By part 3 of [orbit_forms](5_forms.md#18_phases/5_forms::lem::orbit_forms), choose an anchor point $y_*$ with $B_{y_*}(b,\ldots,b)\ne0$, suppressing the maps to $L_y$ in the arguments of $B_y$. In $a$ rounds we choose words $t_1,\ldots,t_a$ agreeing with $b$ at $y_*$. Suppose $t_1,\ldots,t_{i-1}$ have been chosen of lengths at most $R^{C_1}$. The points satisfying

   $$
               B_y(t_1,\ldots,t_{i-1},b,\ldots,b)\ne0
   $$

   have mass at least $\gamma/4$. Indeed the anchor value is still nonzero, which forces nonvanishing in $M$ and hence detection on this mass. All the word lengths here are $R^{O(1)}<X^3$.

   For each such point $y$ and $0\le j\le ma$, define $Q_y(j)$ as the image of the homomorphism from $L_y$ given by

   $$
       v\longmapsto
        \left(B_y(t_1,\ldots,t_{i-1},v,z_1,\ldots,z_j,b,\ldots,b)
                                     \right)_{\mathbf z\in L_y^j}.
   $$

   There are enough slots since $i\le a$. Freezing later variables to $b$ gives surjections $Q_y(j+1)\to Q_y(j)$. In particular

   $$
          \log 2\le\log|Q_y(0)|\le\log|Q_y(ma)|\le W' .
   $$

   Since $2^m\log 2>W'$, some $j_y\in\{0,a,\ldots,(m-1)a\}$ satisfies

   $$
                   \log |Q_y(j_y+a)|\le 2\log |Q_y(j_y)|.
   $$

   Start a fresh list for round $i$ using [correction](1_data.md#18_phases/1_data::as::correction). At each step use a point as above outside the excluded mass $\gamma/1000$, with quotient $Q_y(j_y+a)$. Continue until the cost first reaches $\Lambda/2$. Each entry costs between $\log 2$ and $W'=o(\Lambda)$, so this is possible within the allowed cost. The sum of the logarithms of the smaller orders $|Q_y(j_y)|$ in this list is at least $\Lambda/4$.

   Choose $t_i$ realizing zero in every larger quotient in the list and agreeing with $b$ at the anchor. Also, for each assignment of values in the smaller quotients, choose a word $v_i$ realizing them and agreeing with $b$ at the anchor, by lifting the assignment to the larger quotients. Use lengths at most $R^{C_1}$ for all these words. The lists and words $t_i$ depend on earlier $t_j$ but are fixed independently of the subsequent choices among the possible $v_i$.

3. **Counting distinct classes.**
   For each $i$ take one of the words $v_i$ just obtained and set

   $$
          U_i(v_i)=u(t_1,\ldots,t_{i-1},v_i,b,\ldots,b)\in M I^r.
   $$

   We show that the sums $\sum_{i=1}^a U_i(v_i)$ have distinct classes modulo $M I^{r+2}$, as the assignments vary. Compare two sets of choices and take the first differing round $i$. There is a point $y$ on its list and a tuple of $j_y$ elements of $L_y$ detecting a difference in the smaller quotient. Let the first $j_y$ words of $\mathbf w$ be representatives of these elements of length at most $R$. Fill its other slots with $b$.

   Multiply both sums by $D(\mathbf w)$ and apply $\lambda_y$. By the identity of step 1 and part 2 of [orbit_forms](5_forms.md#18_phases/5_forms::lem::orbit_forms), each term is within $X^{-h}$ of its value under $B_y$. For a later round $l>i$ that value is zero. Indeed the slot at $i$ is $t_i$, and among the following slots at most $j_y+(l-i)\le j_y+a$ have to be left free, with all others equal to $b$. By symmetry these are covered by the larger quotient on which $t_i$ has value zero.

   The earlier terms agree and the values at round $i$ differ by at least $1/R$ in circle distance because of the grid. Thus the tested sums differ by at least $1/R-2aX^{-h}>0$. Since the test vanishes on $M I^{r+2}$, the classes are distinct.

   This gives at least $\exp(a\Lambda/4)$ classes for the fixed $n$. Make the choices independently for the different odd $n$ and add the resulting representatives in $M$. The earliest differing $r$ still distinguishes the sums, since every later summand is in $M I^{r+2}$. Thus the logarithm of the number of sums is $\gg h a\Lambda$.

4. **Length and volume.**
   By [maximal_character](4_peak.md#18_phases/4_peak::lem::maximal_character) we have $h\le D=\lceil R^4\rceil$. Each $U_i$ above uses at most $(2n)^{O(1)}2^a$ signed translates of $x$, and each translating word has length at most $\big((2n)^{O(1)}+a-i\big)|b|+iR^{C_1}$. These estimates follow by expanding $P_n$ and the centered differences, without expanding any of the tests. Since $2^a=R^{O(1)}$ and the seed and individual letter lifts have $Y$ lengths $R^{O(1)}$, every full sum has $Y$ length $R^{O(1)}$ after all $O(ha)$ terms. All sums are in $C$.

   Hence $ha\Lambda\ll2\Gamma$ by the assumed volume bound. This proves the first conclusion. The second follows from $W'\asymp W_+$, $E\le W_+ K^t$ and

   $$
             \frac{\Gamma}{W'\Lambda}
                 =\frac{E W_+ K^{60t}}{W'}
                 =O(W_+ K^{61t})=o(W_+K^{100t}),
   $$

   since $\log K=o(K^{100t})$ for fixed $t>0$. $\blacksquare$

---

<a id="18_phases/6_window::def::common_polynomial"></a>`def::common_polynomial` << [18_phases/1_data::as::phase_data](1_data.md#18_phases/1_data::as::phase_data)

**Definition (Common integer polynomial).**
Put

$$
        T_*=\lceil W_+ K^{100t}\rceil,\qquad
        F(Z)=\prod_{j=1}^{T_*}(1-Z^j),\qquad G(Z)=(1-Z)F(Z).
$$

These polynomials have constant term one and vanish at one. Their degrees are at most $1+T_*(T_*+1)/2$ and their coefficient one-norms are at most $2^{T_*+1}=X^{o(1)}$.

---

<a id="18_phases/6_window::lem::axis_annihilator"></a>`lem::axis_annihilator` << [def::common_polynomial](#18_phases/6_window::def::common_polynomial), [18_phases/3_characters::def::axis_module](3_characters.md#18_phases/3_characters::def::axis_module), [18_phases/1_data::as::correction](1_data.md#18_phases/1_data::as::correction)

**Lemma (Annihilation modulo the short kernel).**
On each axis, for every $a\in\mathcal A$ one has $M F(a)\subseteq U$.

**Proof.**

1. **A relation on every letter.**
   By [height_bound](#18_phases/6_window::lem::height_bound), $F(T_a)=0$ on the rational shift space for every $a$. Indeed on a joint generalized space for $\chi$ the order $j$ of $\chi(a)$ divides $n_\chi$. Each of the $\lfloor T_*/j\rfloor$ factors with index a multiple of $j$ contributes at least one unipotent difference. There are at least $h_\chi$ of them since $n_\chi h_\chi\le h\le T_*$. This includes the zero space case by vacuity. For a single letter $s$, [axis_frequencies](4_peak.md#18_phases/4_peak::lem::axis_frequencies) thus gives $M F(s)\subseteq U$.

2. **Reducing long relations.**
   The genuine abelian group of axis lifts in $H$ is generated by some $l\le\lceil2X\rceil$ letters $s_i$, since $\log |H|\le X$. Represent the image of $a$ there by a word $a'$ in these letters with nonnegative exponents, possible by finiteness and commutativity. In the commuting polynomial ring on $s_1,\ldots,s_l$ reduce $F(a')$ successively by the $F(s_i)$, using their leading coefficients $\pm1$.

   This yields a polynomial $Q$ of support length at most $l\deg F<2L$ with the same action as $F(a)$ on $M/U$. It also satisfies $Q(T)=F(T_{a'})=0$, since all the letter relations used hold for the rational matrices. The representation of $a'$ was required to match $a$ only in the genuine lift group. Applying [axis_frequencies](4_peak.md#18_phases/4_peak::lem::axis_frequencies) to $Q$ proves the claim. $\blacksquare$
