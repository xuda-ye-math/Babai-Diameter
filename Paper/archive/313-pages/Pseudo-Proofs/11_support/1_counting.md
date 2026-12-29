---
namespace: 11_support/1_counting
imports:
  - ../1_foundations/3_classical.md
  - ../3_support/1_subspaces.md
  - ../10_rank/1_slopes.md
---

# Counting separated elements of small support

A product of independently conjugated letters can encode several letters at once. To recover the first place where two inputs differ, we compare the ranks of their suffix products. The uniform intersection bound controls the suffixes on both the natural and the dual space.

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

hold for all subspaces on the corresponding side of dimension at least $u$. Taking the full test spaces above gives conditional mean dimensions at most $N/50$. Apply [uniform_intersections](../10_rank/1_slopes.md#10_rank/1_slopes::lem::uniform_intersections) conditionally with $P=N/50$ and threshold $u$, since $1/50<1/8$. Remove the conditioning and sum over the two sides and all positions. By $L\le N/u$ and $q\ge100\log(2N/u)$ the failure probability is at most

$$
   2L\cdot64\frac{N}{50u}\exp(-q/25)
      \le\frac{128}{50}(N/u)^2(2N/u)^{-4}
      \le\frac4{25}<\frac12.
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
