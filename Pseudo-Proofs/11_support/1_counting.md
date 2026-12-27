---
namespace: 11_support/1_counting
imports:
  - ../1_foundations/3_classical.md
  - ../3_support/1_subspaces.md
---

# Counting separated elements of small support

A product of independently conjugated letters can encode several letters at once. To recover the first place where two inputs differ, we compare the ranks of their suffix products. We first prove an estimate that controls all possible intersections with those suffixes.

---

<a id="11_support/1_counting::as::single"></a>`as::single` << [3_support/1_subspaces::as::natural](../3_support/1_subspaces.md#3_support/1_subspaces::as::natural), [1_foundations/3_classical::def::support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)

**Assumption (One classical factor).**
Use the natural action and word balls of [natural](../3_support/1_subspaces.md#3_support/1_subspaces::as::natural). Write $T$ for the simple group, $V$ for its natural module over the full scalar field and $N$ for the dimension. Write $p(x)$ for the projective support<sup>[support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support)</sup>. Thus

$$
 B_s=S^{\lfloor s\rfloor},\qquad H(s)=\log |B_s|,
 \qquad t_0=40(2N^2+1)N^2,
$$

where $S$ is a symmetric generating set containing the identity. When $p(x)<N/2$, the normalized representative of $x$ is the unique scalar multiple $Y$ of a lift with $\operatorname{rank}(Y-I)=p(x)$. It exists over the scalar field because the unique eigenvalue of geometric multiplicity greater than $N/2$ is fixed by Frobenius.

---

<a id="11_support/1_counting::lem::intersection_tail"></a>`lem::intersection_tail`

**Lemma (Intersections with every sufficiently large subspace).**
Let $E$ be an $N$-dimensional vector space. Suppose $W_1,\ldots,W_b$ are independent random subspaces with finite distributions, and for every fixed $D\le E$ and each $i$,

$$
                \mathbb E\dim(D\cap W_i)\le \rho\dim D
                          \qquad(0\le\rho\le1).
$$

For $1\le u\le N$ and $0<\theta<1$ one has

$$
 \Pr\left\{\exists D\le E,\ \dim D\ge u,\quad
            \sum_{i=1}^b\dim(D\cap W_i)\ge\theta b\dim D\right\}
 \le \frac{N}{u}\big(1+\rho(\mathrm e-1)\big)^b \exp(-\theta b).
$$

**Proof.**
Fix the first $j$ subspaces and put $f(D)=\sum_{i=1}^j\dim(D\cap W_i)$. This function is supermodular,

$$
             f(A+B)+f(A\cap B)\ge f(A)+f(B).
$$

Indeed the sum of $A\cap W_i$ and $B\cap W_i$ lies in $(A+B)\cap W_i$, and their intersection is $(A\cap B)\cap W_i$.

Starting with $V_0=0$, choose $V_l$ of greatest dimension among the maximizers defining

$$
 \lambda_l=\max_{D>V_{l-1}}
       \frac{f(D)-f(V_{l-1})}{\dim D-\dim V_{l-1}}.
$$

The maximum exists because the numerator and denominator take finitely many integer values. Stop at $E$. Consecutive slopes strictly decrease. Otherwise joining the two successive intervals would have improved the first slope or attained it at a greater dimension. Repeating each slope according to the dimension difference gives a nonincreasing sequence denoted by $s_1,\ldots,s_N$.

Refine the flag to a complete flag $E_0<\cdots<E_N$, and let

$$
     I_D=\{i:\dim(D\cap E_i)-\dim(D\cap E_{i-1})=1\}.
$$

For every $D\le E$ one has

$$
 \begin{aligned}
 f(D\cap V_l)-f(D\cap V_{l-1})
 &\le f((D\cap V_l)+V_{l-1})-f(V_{l-1})\\
 &\le\lambda_l\big(\dim(D\cap V_l)-\dim(D\cap V_{l-1})\big).
 \end{aligned}
$$

The first inequality uses supermodularity and the second uses the maximizing property, with zero increment allowed. Thus $f(D)\le\sum_{i\in I_D}s_i$ and $|I_D|=\dim D$. The partial sums of the $s_i$, linearly interpolated, give the least concave majorant of the points $(\dim D,f(D))$. In fact the sum over the first $\dim D$ terms dominates the sum over $I_D$, and the polygon passes through every point $(\dim V_l,f(V_l))$.

Now take $W=W_{j+1}$ and $c_i=\mathbf 1_{\{i\in I_W\}}$. The inclusion $I_{D\cap W}\subseteq I_D\cap I_W$ follows by taking a vector of $D\cap W$ in $E_i\setminus E_{i-1}$ at each jump. Consequently

$$
       f(D)+\dim(D\cap W)\le\sum_{i\in I_D}(s_i+c_i).
$$

The decreasing rearrangement of $s_i+c_i$ therefore has partial sums at least those of the new slopes $s'_i$. For any real $a$, the sum of the positive parts of the numbers $s'_i-a$ is the maximum of their partial sums including the empty sum. This gives

$$
       \sum_i(s'_i-a)_+\le\sum_i(s_i+c_i-a)_+ .
$$

Integration against $\mathrm e^a\,\mathrm da$ over the real line uses $\int_{-\infty}^x(x-a)\mathrm e^a\,\mathrm da=\mathrm e^x$. With $\Phi_j=\sum_i\mathrm e^{s_i}$ we obtain

$$
                 \Phi_{j+1}\le\Phi_j+(\mathrm e-1)\sum_i c_i\mathrm e^{s_i}.
$$

Conditionally on the first $j$ subspaces, we may fix the flag. Independence gives $\mathbb E\sum_{i\le l} c_i=\mathbb E\dim(W\cap E_l)\le\rho l$ under this conditioning. Summation by parts with $w_i=\exp(s_i)$ and $w_{N+1}=0$ gives

$$
  \mathbb E\sum_i c_i w_i
     \le \rho\sum_{l=1}^N l(w_l-w_{l+1})
     =\rho\Phi_j.
$$

At $j=0$ all slopes are zero. Iteration gives $\mathbb E\Phi_b\le N(1+\rho(\mathrm e-1))^b$. On the event in the lemma, the mean of the first $\dim D$ final slopes is at least $\theta b$. Convexity gives $\Phi_b\ge u\exp(\theta b)$. Markov's inequality finishes the proof. $\blacksquare$

---

<a id="11_support/1_counting::lem::rank_difference"></a>`lem::rank_difference`

**Lemma (Rank of a difference).**
Let $A,B$ be two linear maps with common domain and codomain, both finite dimensional. Write $\operatorname{row}(A)$ for the image of the dual map. Then

$$
 \begin{aligned}
 \operatorname{rank}(A-B)\ge{}&
    \operatorname{rank}A+\operatorname{rank}B\\
    &-\dim(\operatorname{im}A\cap\operatorname{im}B)
     -\dim(\operatorname{row}(A)\cap\operatorname{row}(B)).
 \end{aligned}
$$

**Proof.**
The map $v\mapsto(Av,Bv)$ has rank equal to the dimension of the sum of the row spaces. Subtraction of the two coordinates has kernel on this image contained in the diagonal copy of $\operatorname{im}A\cap\operatorname{im}B$. The dimension formula for the row spaces gives the result. $\blacksquare$

---

<a id="11_support/1_counting::lem::separated_count"></a>`lem::separated_count` << [as::single](#11_support/1_counting::as::single)

**Lemma (Counting separated labels by short conjugations).**
Under [single](#11_support/1_counting::as::single), take $s\ge1$, real $1\le u\le r$ and an integer $L\ge2$ with $Lr\le N/100$. Suppose $\varnothing\ne\mathcal A\subseteq B_s$ satisfies

$$
    p(x)\le r\quad(x\in\mathcal A),\qquad
    p(y^{-1}x)\ge u\quad(x,y\in\mathcal A,\ x\ne y).
$$

Then, with an absolute implicit constant,

$$
        \log|\mathcal A|\ll
          \frac{\log(2N/u)}{L}\,H(Ls+2Lt_0).
$$

**Proof.**
Set $q=\lceil100\log(2N/u)\rceil$. Independently for $1\le j\le q$, $1\le i\le L$, take a word from [walk](../3_support/1_subspaces.md#3_support/1_subspaces::lem::walk), and denote a lift by $G_{j,i}$. For an input $(x_1,\ldots,x_L)\in\mathcal A^L$ use the normalized representatives $X_i$. Record the projective classes of the $q$ products

$$
                P_j=\prod_{i=1}^L G_{j,i}X_i G_{j,i}^{-1},
$$

in increasing order of $i$. Each class belongs to $B_{Ls+2Lt_0}$. For invertible matrices $U,V'$ one has
$\operatorname{rank}(UV'-I)\le\operatorname{rank}(U-I)+\operatorname{rank}(V'-I)$ by expanding $(U-I)V'+(V'-I)$. Hence every product, including each suffix, differs from $I$ by a matrix of rank at most $Lr$. Two products with the same projective class are equal as matrices, since they both have eigenvalue one of geometric multiplicity greater than $N/2$.

For a fixed input and position $i$, let $B_{j,i}'$ be the suffix after position $i$ in $P_j$ and put

$$
       W_{j,i}=G_{j,i}^{-1}B_{j,i}'G_{j,i},\qquad
       C_{j,i}=\operatorname{im}(W_{j,i}-I),\qquad
       D_{j,i}=\operatorname{row}(W_{j,i}-I).
$$

Condition on all words at positions strictly beyond $i$. The suffixes are now fixed. For fixed $F\le V$ and $F^*\le V^*$ the walk estimate on both spaces gives

$$
 \begin{aligned}
 \mathbb E\dim(F\cap C_{j,i})&\le (2Lr/N)\dim F\le\dim F/50,\\
 \mathbb E\dim(F^*\cap D_{j,i})&\le (2Lr/N)\dim F^*\le\dim F^*/50.
 \end{aligned}
$$

Here columns transform by $G_{j,i}^{-1}$ and rows by right multiplication by $G_{j,i}$. On either side the subspaces are conditionally independent over $j$. Say the input is good when for every position $i$ both inequalities

$$
    \sum_{j=1}^q\dim(F\cap C_{j,i})\le q\dim F/4,\qquad
    \sum_{j=1}^q\dim(F^*\cap D_{j,i})\le q\dim F^*/4
$$

hold for all subspaces on the corresponding side of dimension at least $u$. Applying [intersection_tail](#11_support/1_counting::lem::intersection_tail) conditionally, then removing the conditioning and summing over the two sides and the positions, bounds the failure probability by

$$
  2L(N/u)(1+(\mathrm e-1)/50)^q\exp(-q/4)
       \le 2(N/u)^2\exp(-q/5)<1/2.
$$

By averaging over all inputs, fix the words so that at least half the inputs are good.

Take two good inputs with the same records. If they differ, choose the first differing position $i$ and use tildes for the second input. Cancel the equal prefixes in the matrix products and undo the conjugation at $i$. This gives

$$
   X_iW_{j,i}=\widetilde X_i\widetilde W_{j,i},\qquad
   \widetilde W_{j,i}=A W_{j,i},\qquad A=\widetilde X_i^{-1}X_i.
$$

The matrix $A$ is fixed over $j$ and $a=\operatorname{rank}(A-I)\ge u$. Apply [rank_difference](#11_support/1_counting::lem::rank_difference) to the sum

$$
           \widetilde W_{j,i}-I=(A-I)W_{j,i}+(W_{j,i}-I),
$$

negating the second summand in that lemma. The column intersection has dimension $\dim(\operatorname{im}(A-I)\cap C_{j,i})$. For the rows, right multiplication by $W_{j,i}^{-1}$ leaves $D_{j,i}$ invariant, since $W_{j,i}^{-1}$ commutes with $W_{j,i}-I$. The row intersection therefore has dimension $\dim(\operatorname{row}(A-I)\cap D_{j,i})$. The two bounds for a good input applied to the first tuple yield

$$
       \sum_j\operatorname{rank}(\widetilde W_{j,i}-I)
         \ge \sum_j\operatorname{rank}(W_{j,i}-I)+qa/2.
$$

Reversing the inputs replaces $A$ by $A^{-1}$ and gives the reverse inequality with the same positive increment. Thus the records are injective on good inputs. Counting the records gives

$$
                L\log|\mathcal A|\le\log 2+q H(Ls+2Lt_0).
$$

Since $H(Ls+2Lt_0)\ge\log 2$, this proves the asserted bound. $\blacksquare$

---

<a id="11_support/1_counting::cor::conjugate_records"></a>`cor::conjugate_records` << [as::single](#11_support/1_counting::as::single)

**Corollary (Recording a list of conjugates).**
Use [single](#11_support/1_counting::as::single). Let $K$ be sufficiently large and suppose

$$
    s\ge t_0,\qquad H(sK^{20})\le2H(s),\qquad
    p(z)\ge NK^{-2}\quad(1\ne z\in B_{6s}).
$$

Let $K^{-2}\le\rho\le1/200$ and let $g_1,\dots,g_b\in B_s$ have supports at most $\rho N$. The logarithm of the number of lists

$$
                     (yg_i y^{-1})_{i=1}^b
                              \qquad(y\in B_s)
$$

is $O(b\rho\log K)\,H(s)$, with an absolute constant. Consequently

$$
       \log\left|B_{2s}\cap\bigcap_{i=1}^b C_T(g_i)\right|
               \ge (1-O(b\rho\log K))H(s).
$$

**Proof.**
If $\rho N<1$, every test is the identity. Otherwise fix one index $i$ and take $\mathcal A=\{yg_i y^{-1}:y\in B_s\}\subseteq B_{3s}$. Distinct members have quotient in $B_{6s}$, so the separation is at least $u=\max(1,NK^{-2})$. The common support bound is $r=\rho N\ge u$. Use [separated_count](#11_support/1_counting::lem::separated_count) with $L=\lfloor1/(100\rho)\rfloor\ge2$. Then $Lr\le N/100$, $1/L\le200\rho$, and

$$
      L(3s+2t_0)\le 5Ls\le sK^{20},\qquad
                          \log(2N/u)\le\log(2K^2).
$$

Thus $\log|\mathcal A|\ll\rho(\log K)H(s)$. The product of the individual numbers of choices bounds the total number of lists. In a largest fiber fix $y_0$ and map every $y$ in the fiber to $y_0^{-1}y$. This is an injection into the indicated intersection, giving the last inequality. $\blacksquare$
