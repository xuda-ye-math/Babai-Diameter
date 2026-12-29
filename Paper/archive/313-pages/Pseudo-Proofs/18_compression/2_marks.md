---
namespace: 18_compression/2_marks
imports:
  - 1_compression.md
  - ../1_foundations/1_notation.md
---

# Recording conjugates from local spectral data

---

<a id="18_compression/2_marks::as::table"></a>`as::table` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [18_compression/1_compression::def::local](1_compression.md#18_compression/1_compression::def::local)

**Assumption (A normal abelian subgroup and a local projection).**
Let $K\to\infty$, $L=\lceil\exp(K^{.47})\rceil$. Take $1\in S=S^{-1}\subseteq V_s$ in a finite group with increasing balls, and a nonempty $Y\subseteq S$. Suppose $H=\langle S\rangle$ is soluble of derived length $d\le K^{.35}$. Let $H$ normalize an abelian group $A$ and take a nonempty $D\subseteq A\cap V_t$. Put

$$
 Z=\{(y^{-1}ay)a^{-1}:a\in D,\ y\in Y\}.
$$

On $V_{1000(t+sL)}$ take an exact local action $U$ and a projection $P$ of rank $1\le p\le e^{3K}$ with

$$
 c_P(U_g)\le\epsilon=\exp(-K^{.37})\quad(g\in S^L\cup D),\qquad
 d_P(U_{z^{-1}z'})\ge\gamma\quad(z\ne z'\in Z),
$$

where $0<\gamma<1$ is fixed. Use the parameters

$$
 \begin{aligned}
   &b\ge1+\log|D|+\log|Z|,\qquad \log(2+p/b)\le K^{.115},\\
   &m=\lceil C_\gamma b\rceil,\qquad M=\lceil K^{10}(1+p/m)\rceil,\qquad
   R=M^{40},\qquad \rho=M^{-200},\qquad \delta=M^{-1000},
 \end{aligned}
$$

with $C_\gamma$ a sufficiently large constant. Thus $\log M=O(K^{.115})$.

---

<a id="18_compression/2_marks::def::readings"></a>`def::readings` << [as::table](#18_compression/2_marks::as::table)

**Definition (Short coordinates).**
On the array space $\mathbb T^{D\times H}$, for $\mathbb T$ the unit circle, use the left action $(g\omega)_{a,x}=\omega_{a,xg}$. A function reads radius $j$ if it only uses $x\in S^j$. For $a\in D$ and $x\in S^{100L}$ take the matrices

$$
                      U_{x^{-1}ax}.
$$

They commute by normality, commutativity and exact local multiplication, since products of two such words are in the domain. Resolve $I$ into their joint spectral projections $E_\omega$, indexed by the arrays of eigenvalues completed by ones elsewhere. Let $\mu(\omega)=p^{-1}\operatorname{tr}(PE_\omega)$ and $E(C)=\sum_{\omega\in C}E_\omega$ for an event $C$, summing over actual spectral points.

---

<a id="18_compression/2_marks::lem::shift"></a>`lem::shift` << [def::readings](#18_compression/2_marks::def::readings)

**Lemma (Translation on short coordinates).**
If $g\in S^L$ and $C$ reads radius at most $99L$, then

$$
        E(g^{-1}C)=U_g^*E(C)U_g,\qquad |(g\mu)(C)-\mu(C)|\le\epsilon .
$$

For $z=(y^{-1}ay)a^{-1}\in Z$ put $v_z(\omega)=\omega_{a,y}\overline{\omega_{a,1}}$ on the spectral points. This is independent of the expression, and $\mathbb E_\mu|v_z-v_{z'}|^2\ge\gamma^2$ for distinct $z,z'$.

**Proof.**
On the coordinates used, conjugating by $U_g$ replaces $x$ by $xg$ by exact multiplication. Joint functional calculus gives the first identity. The probability difference is at most $\|U_gPU_g^*-P\|_1/(2p)$ by trace zero. Rank at most $2p$ bounds this by $c_P(U_g)/\sqrt2$. The coordinate monomial is the eigenvalue of $U_z$, since all partial products stay in the domain. Applying the same fact to the quotient gives the asserted expectation as $d_P(U_{z^{-1}z'})^2$. $\blacksquare$

---

<a id="18_compression/2_marks::lem::labels"></a>`lem::labels` << [def::readings](#18_compression/2_marks::def::readings), [18_compression/1_compression::def::partition](1_compression.md#18_compression/1_compression::def::partition)

**Lemma (Seven labels).**
There are labels $\lambda_i(\omega)\in\{0,\ldots,2p\}$ reading radius $iL$, $0\le i\le6$, phase functions $\alpha_a$ and prediction functions $F_{g,i}$ such that

$$
 \begin{aligned}
 \mathbb P_\mu\big(|\omega_{a,1}-\alpha_a(\lambda_0(\omega))|>\gamma/20\big)
                &\le\delta &&(a\in D),\\
 \mathbb P_\mu\big(F_{g,i}(\lambda_{i+1}(\omega))\ne\lambda_i(g\omega)\big)
                &\le\delta &&(g\in S^L,\ 0\le i<6).
 \end{aligned}
$$

A fixed translation of the argument by a word of length at most $20L$ increases either bound to at most $2\delta$.

**Proof.**
Apply [partition](1_compression.md#18_compression/1_compression::lem::partition) to the values $\omega_{a,1}$ with $\tau=\delta^{10}$. Its numerical hypothesis holds since $\log M=O(K^{.115})$ and $\log p\le3K$. Merge all classes of mass less than $1/(2p)$ into label $0$. This only decreases $e$ and changes the phase estimate on mass at most $2e$ by [entropy](1_compression.md#18_compression/1_compression::lem::entropy). Markov's inequality then gives the first assertion. All cuts and mergers use only the indicated coordinates and define labels on the whole array space. Unseen values can be assigned arbitrarily within the same rule.

Given $\lambda_i$, start with one class. Until each $\lambda_i(g\omega)$ is predictable from the current class with error at most $\delta/2$, take a violating $g$. Two conditionally independent points inside a random class have different outputs with probability greater than $\delta/2$, since the maximal label probability dominates the sum of squared probabilities.

Split all classes by the inverse image under $\lambda_i(g\omega)$ of a random subset of labels chosen with independent fair coins. Expected entropy gain is greater than $\delta/4$ by the binary disagreement bound. This cut reads radius $(i+1)L$. Its projection has the form $U_g^*EU_g$ by [shift](#18_compression/2_marks::lem::shift), with $E$ a sum of label projections for $\lambda_i$. Thus the increase of $e$ is at most

$$
       c_P(U_g^*EU_g)^2\le 2 e(\lambda_i)+8\epsilon^2.
$$

Indeed the new off-class entries are among the entries across the cut, and $p^{-1}\|PE-EP\|_2^2\le e(\lambda_i)$. Choose a cut with the stated entropy gain. At each of at most six levels, in the first $N=\lceil20\log(4p)/\delta\rceil$ steps the recurrence bounds $e$ by $O((10N)^6\tau^2)=o(\delta^2)$, since $\epsilon=o(\tau)$. Completing $N$ steps contradicts [entropy](1_compression.md#18_compression/1_compression::lem::entropy). Merge the small classes as before, losing at most $2e$ in prediction probability. This constructs $\lambda_{i+1}$ and the predictors. The last assertion follows by applying [shift](#18_compression/2_marks::lem::shift) up to twenty times, since the events before translation read at most $7L$. $\blacksquare$

---

<a id="18_compression/2_marks::def::rows"></a>`def::rows` << [def::readings](#18_compression/2_marks::def::readings)

**Definition (Rows along derived subgroups).**
Fix the labels and functions of [labels](#18_compression/2_marks::lem::labels). Write $H_j=H^{(j)}$. For a distribution $\nu$ on short elements of $H_j$ and a label $\lambda_i$, write $Q(\omega)$ for the law of $\lambda_i(a\omega)$ under $a\sim\nu$. For a probability vector $Q$ set $\operatorname{tail}(Q,t)=\sum_{v:Q(v)<t}Q(v)$. Total variation is half the $\ell^1$ distance.

---

<a id="18_compression/2_marks::lem::rows"></a>`lem::rows` << [def::rows](#18_compression/2_marks::def::rows)

**Lemma (Smoothing by right multiplication).**
For each $0\le j\le d$ one can take three distributions $\nu_j^a,\nu_j^b,\nu_j^c$ on $H_j$, with rows $A_j,B_j,C_j$ using respectively $\lambda_1,\lambda_6,\lambda_4$. Give these distributions input lengths $u$ in the order displayed and by increasing $j$, starting at $10$ and multiplying by $10M^{405}$ at each step. Each is supported on $S^{uM^{405}}$ and its row satisfies

$$
           \mathbb E_\mu\|Q(c\omega)-Q(\omega)\|_{\rm TV}\le\rho
           \qquad(c\in H_j\cap S^u).
$$

The support and input lengths are all less than $L/100$.

**Proof.**
The length bound follows from

$$
          \log\big(100(10M^{405})^{3d+4}\big)
               =O(K^{.35+.115})=o(K^{.47}).
$$

For each distribution start at the identity. For a violating $c$, average the distribution with its right translate by $c$. The new row is the average of $Q(\omega)$ and $Q(c\omega)$. For laws $q,r$, entropy of their average exceeds or equals the average of their entropies plus $\|q-r\|_{\rm TV}^2/2$. Indeed for two coordinates $x,y$ the Jensen difference for $x\log x$ is at least $(x-y)^2/(4(x+y))$ for $x+y>0$.

To see this, put $z=(x-y)/(x+y)$ and use $(1+z)\log(1+z)+(1-z)\log(1-z)\ge z^2$ by two derivatives. Sum and apply Cauchy–Schwarz. Row entropies lie in $[0,\log(2p+1)]$ and read radius at most $7L$ through $M^{405}$ steps. Thus [shift](#18_compression/2_marks::lem::shift) and Jensen's inequality give mean entropy increase at least $\rho^2/2-\epsilon\log(2p+1)>\rho^2/3$ at a violation. The procedure stops before $M^{405}$ steps. $\blacksquare$

---

<a id="18_compression/2_marks::lem::list"></a>`lem::list` << [def::rows](#18_compression/2_marks::def::rows)

**Lemma (Reversing a concentrated row).**
Fix the distributions of [rows](#18_compression/2_marks::lem::rows) and put $\eta=K^{-2}$. For each $i$ there is a list $\mathcal L_i$ of at most $3R$ possible labels per input label. Given fixed $y\in Y$, $\omega=y\xi$ with $\xi\sim\mu$, and $c\in H_i$ of length at most the input of $\nu_i^a$, outside probability $O(R\rho)$ one has

$$
     \operatorname{tail}(A_i(\omega),1/R)<\eta
     \quad\Longrightarrow\quad
      \lambda_0(\omega)\in\mathcal L_i(\lambda_2(c^{-1}\omega)).
$$

**Proof.**
For input $v$ let $\widetilde A$ be the law of $F_{a,1}(v)$ for $a\sim\nu_i^a$. Draw independently a fresh $a\sim\nu_i^a$ and $u\sim\widetilde A$. List the labels with probability at least $1/(3R)$ under $F_{a^{-1},0}(u)$. For $v=\lambda_2(c^{-1}\omega)$, the mean distance in total variation of $\widetilde A$ from $A_i(\omega)$ is at most $2\delta+\rho+2\epsilon$ by [labels](#18_compression/2_marks::lem::labels), [rows](#18_compression/2_marks::lem::rows) and [shift](#18_compression/2_marks::lem::shift).

For this estimate compare first with $A_i(c^{-1}\omega)$, then transfer the row bound to the translated argument. The mean failure of $F_{a^{-1},0}(\lambda_1(a\omega))=\lambda_0(\omega)$ is at most $2\delta$. All translated row comparisons here and below read radius at most $30L$, since rows take a single translate of length less than $L$, and the additional translations use fewer than twenty such words.

By Markov's inequality, off the stated exception the row distance is at most $1/(10R)$ and the latter failure conditional on $\xi$ is at most $1/10$. When the tail is small, a fraction at least $9/10-\eta$ of the $a$ both decode correctly and yield a label of mass at least $1/R$ in $A_i(\omega)$. The independent draw hits this label with probability at least $9/(10R)$. This puts the desired output on the list. $\blacksquare$

---

<a id="18_compression/2_marks::lem::spread"></a>`lem::spread` << [def::rows](#18_compression/2_marks::def::rows)

**Lemma (Two large tails).**
Use [rows](#18_compression/2_marks::lem::rows) and fix $y\in Y$, $0\le j<d$, $\omega=y\xi$ with $\xi\sim\mu$, and $g\in\operatorname{supp}\nu_j^b$. Put $\eta=K^{-2}$. Except on a set of draws of $\xi$ of probability $O(\rho/\eta)$, the inequality $\operatorname{tail}(A_j(\omega),1/R)\ge\eta$ implies both bounds below.

$$
    \operatorname{tail}(B_j(\xi),R^{-1/2})\ge\eta/2,\qquad
    \operatorname{tail}(C_j(yg\xi),R^{-1/2})\ge\eta/2.
$$

The exception for the first bound is independent of $g$.

**Proof.**
Draw independent $a,h,r$ from $\nu_j^a,\nu_j^b,\nu_j^c$. Compare $B_j(\xi)$ with the law of $\lambda_6(hy^{-1}a\omega)$ conditional on $\xi$. Their mean distance is at most $\rho$ using the right shift $y^{-1}ay\in H_j$ in [rows](#18_compression/2_marks::lem::rows). For fixed $h$, five predictions by [labels](#18_compression/2_marks::lem::labels), first with $yh^{-1}$ and then four identities, recover $\lambda_1(a\omega)$ from the latter label except with average probability $O(\delta)$.

For $x=yg\xi$, compare $C_j(x)$ with the conditional law of $\lambda_4(ra\omega)$, using the right shift $ayg^{-1}y^{-1}\in H_j$. The distance has mean at most $\rho+\epsilon$ by [shift](#18_compression/2_marks::lem::shift). For fixed $r$, use $r^{-1}$ and two identities to recover $\lambda_1(a\omega)$ with the same average error. Both shifts are inside the respective input lengths, by the factor $10$ between support and next input.

In either comparison, outside probability $O(\rho/\eta)$ the row distance and the conditional prediction error are each at most $\eta/10$. The labels of mass at least $R^{-1/2}$ in the first row of the comparison form a set of size at most $\sqrt R$. For each fixed $h$ or $r$, at most $\sqrt R$ outputs can be predicted from it. Independence from $a$ bounds the chance that $\lambda_1(a\omega)$ belongs to these outputs by $1-\eta+R^{-1/2}$. Adding the two errors leaves mass at least $\eta/2$ outside the set, as claimed. $\blacksquare$

---

<a id="18_compression/2_marks::lem::freeze"></a>`lem::freeze` << [as::table](#18_compression/2_marks::as::table)

**Lemma (Freezing conjugation).**
There is $Y'\subseteq Y$ with $[D,Y'(Y')^{-1}]=1$ and

$$
           \log |Y'|\ge\log|Y|-O_\gamma\big(b\log(K+Kp/b)\big).
$$

**Proof.**
Use [labels](#18_compression/2_marks::lem::labels) and [rows](#18_compression/2_marks::lem::rows). For each $j<d$ take public independent samples of $M^2$ elements $g$ from $\nu_j^b$ and $M^6$ elements $r$ from $\nu_j^c$. Also take random sets $I_j,J_j$ of labels by independent inclusion with probabilities $M^{-1},M^{-4}$ respectively. The common record for $y$ stores the tables

$$
       F_{y,5}|_{I_j},\qquad F_{h_g,3}|_{J_j}
               \quad(h_g=yg^{-1}y^{-1},\ g\text{ in the first sample})
$$

for all $j$. Expected length in bits is

$$
       O\big(d(2p+1)(M^{-1}+M^{-2})\log(2p+1)\big)=o(m).
$$

For a public point $\xi\sim\mu$, put $\omega=y\xi$. Record the last $j$ with $\operatorname{tail}(A_j(\omega),1/R)\ge\eta=K^{-2}$, using $-1$ if none. Always $j<d$ since $H_d=1$. If $j=-1$, recover $\lambda_0(\omega)$ from [list](#18_compression/2_marks::lem::list) at $i=0$, $c=y$ by its index in the list for $\lambda_2(\xi)$.

For $j\ge0$ seek sampled $g,r$ with $\lambda_6(g\xi)\in I_j$ and $\lambda_4(ryg\xi)\in J_j$. By [spread](#18_compression/2_marks::lem::spread) the two rows supplying these labels have mass at least $\eta/2$ on labels of probability below $M^{-20}$, subject to the exceptions there. For a fixed such row and inclusion probability $q$, the selected mass on those labels has expectation at least $q\eta/2$ and variance at most $qM^{-20}$.

The probability it falls below $q\eta/4$ is $O(M^{-20}/(q\eta^2))$. With $N$ draws the additional failure probability is at most $\exp(-Nq\eta/4)$. For $(q,N)=(M^{-1},M^2)$ and $(M^{-4},M^6)$ the total is $O(M^{-14})$ each. For the second choice apply this conditionally for every first sample entry, before choosing a successful pair.

Record the two sample indices. Put $x=yg\xi$. From the public label $\lambda_6(g\xi)$ apply in order the four functions

$$
       F_{y,5},\quad F_{r,4},\quad F_{h_g,3},\quad F_{r^{-1},2}.
$$

The first and third use the common record, the others are public. On correct predictions the successive labels are

$$
      \lambda_5(x),\quad\lambda_4(rx),\quad\lambda_3(h_g r x),
           \quad\lambda_2(z),\qquad z=r^{-1}h_g r x .
$$

Since $h_g x=\omega$, we have $\omega=c z$ with $c=h_g r^{-1}h_g^{-1}r\in H_{j+1}$. Its length is within the input of $\nu_{j+1}^a$. Thus [list](#18_compression/2_marks::lem::list) at $i=j+1$ recovers $\lambda_0(\omega)$ by one more list index.

For fixed $y$ and independent public randomness the total failure probability for one point is

$$
 O\big(d(1+M^2)(\rho/\eta+M^{-14})+
               (1+dM^8)(R\rho+\delta)\big)=O(K^{-5}).
$$

Indeed use a union bound over all levels and first entries for the tails and sampled hits, then all sampled pairs for the four predictions and lists. These bounds precede selection of any indices. A flag permits writing the label directly on failure at cost $O(K)$ bits. Otherwise all indices together take $O(\log M)$ bits.

Draw $m$ independent public points, using the common samples and tables throughout. By [shift](#18_compression/2_marks::lem::shift) any distinct $z,z'\in Z$ have $|v_z-v_{z'}|\ge\gamma/2$ with probability at least $\gamma^2/8$, since the squared distance is at most four. With probability at least $.99$ every such pair has distance at least $\gamma/2$ on at least $\gamma^2m/16$ points. Indeed for the count $N$ of successes the lower tail is bounded by

$$
       e^{\gamma^2m/16}\mathbb E e^{-N}
       \le \exp\big((1/2-(1-e^{-1}))\gamma^2m/8\big),
$$

and $|Z|^2\le e^{2b}$. Increase $C_\gamma$ as necessary. For each fixed $y$, prediction of $\xi_{a,y}$ by $\alpha_a(\lambda_0(y\xi))$ has failure probability at most $2\delta$ per point at tolerance $\gamma/20$. Outside probability $o(1)$ every $a\in D$ has fewer than $\gamma^2m/100$ failures by the bound $e^b 2^m(2\delta)^{\gamma^2m/100}$.

The expected record length averaged over public data and uniform $y$ is $O(m\log M)$. By Markov's inequality choose the implied length cutoff so the chance of exceeding it is less than $1/10$. Thus some public choice has the pair separation property and at least half the $y$ satisfy both the prediction and length bounds. Using fixed width entries with the stated flags gives at most $\exp(O(m\log M))$ records among them.

Take the largest class $Y'$ with identical records. For $y,y'\in Y'$ all recovered labels agree. For each $a$, the readings of $(y^{-1}ay)a^{-1}$ and $((y')^{-1}ay')a^{-1}$ differ by at most $\gamma/10$ except on fewer than $2\gamma^2m/100$ points. Pair separation forces equality, so $y'y^{-1}$ centralizes $a$. This proves the lemma since $m\log M=O_\gamma(b\log(K+Kp/b))$. $\blacksquare$
