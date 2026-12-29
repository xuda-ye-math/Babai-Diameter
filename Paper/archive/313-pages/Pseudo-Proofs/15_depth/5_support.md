---
namespace: 15_depth/5_support
imports:
  - 3_tail.md
  - 4_depth.md
---

# Short permutations and derived length

---

<a id="15_depth/5_support::lem::stabilizers"></a>`lem::stabilizers` << [15_depth/4_depth::def::series](4_depth.md#15_depth/4_depth::def::series)

**Lemma (Derived length of a permutation group of prime power order).**
Suppose a finite $p$-group $P$ acts faithfully on a probability space of finitely many points with an invariant partition into sets of size at most $R\ge2$. Each set is preserved individually. Assume every nonidentity element moves mass at least $\kappa>0$. For each set $O$ suppose that, apart from points $y$ of total mass at most $\kappa/4$, the point stabilizer $P_y$ surjects onto $P_O$, the permutation image on $O$. Then, with $W=\log R$,

$$
          \operatorname{dl}P\ll_\kappa W^{2/3}\log^{1/3}(2+W).
$$

**Proof.**
Write $u=\log p$, $m=W/u$, $b=\log(2pm)$ and $d=\operatorname{dl}P$. We may assume $P\ne1$, so $m\ge1$. We have $d\le m$. Indeed a nontrivial transitive $p$-group image has a central element of order $p$. It has no fixed points by transitivity. The kernel on its orbits is abelian, as each orbit restriction centralizes a $p$-cycle. Induction on the number of points bounds the derived length by the base $p$ logarithm of the orbit size for each faithful transitive image. Their joint action is faithful.

**Choosing a derived group.**
Let

$$
   a=2+\lceil m+4pm^4\rceil,\qquad B=\lceil64(m+1)a\rceil,\qquad
   \ell=\lceil\log_2(B+1)\rceil=O(b).
$$

For $0\le j\le\lfloor(d-1)/2\rfloor$ use [series](4_depth.md#15_depth/4_depth::def::series) with $H=P^{(j)}$, indexing the resulting quantities additionally by $j$. The inclusions of [grading](4_depth.md#15_depth/4_depth::lem::grading) give

$$
  d_{1,j}(y)=\log_p\frac{|P^{(j)}y|}{|P^{(j+1)}y|},
  \qquad
  D_{B,j}(y)\le\log_p\frac{|P^{(j)}y|}{|P^{(j+\ell)}y|}.
$$

Summing over $j$ bounds these quantities in total by $m$ and $m\ell$, respectively. Fix a $j$ with

$$
           \mathbb E_y(d_1(y)+D_B(y)/\ell)\le4m/d .
$$

At $H=P^{(j)}$ the stabilizer hypothesis persists on the same good points, by taking the $j$th derived subgroup of $P_y$. The class $c$ of $H$ is at most $R=p^m$ since each restriction to a set has order dividing the $p$-part of $\lfloor R\rfloor !$ and the restrictions are jointly faithful. We also have $c\ge2^{d-j-1}\ge2^{(d-1)/2}$. If $c<128(m+1)a$, this gives $d=O(b)$.

**A point in the support.**
Assume $c\ge128(m+1)a$. Choose a last-layer bracket with nontrivial value under $w$ by [grading](4_depth.md#15_depth/4_depth::lem::grading). Among the points it moves choose $x$ with $D_B(x)\le8m\ell/(\kappa d)$, possible by the average and the support bound. Let $O$ contain $x$. Take the corresponding linear form $\beta$ and a detected bracket from [inputs](4_depth.md#15_depth/4_depth::lem::inputs).

Divide the first $c-1$ positions into $N=\lfloor(c-1)/a\rfloor$ consecutive full intervals of length $a$ and a remainder. At least $N/2$ intervals contain no exceptional position since $m+1+mc/B\le c/(128a)+c/(64a)<N/2$. In each such interval there are at most $D_B(x)$ different inputs. Choose lifts in $H$ of each degree one vector and evaluate the bracket as the corresponding nested group commutator followed by the power defining $w$.

**Independent substitutions.**
Within each selected interval replace all occurrences of each distinct input by one common random element of $H$, uniform subject to retaining the restriction of its lift on $O$. Make these choices independently for different inputs and different intervals. Keep all other lifts fixed. In every realization the resulting element moves $x$, hence moves mass at least $\kappa$.

Apart from mass at most $3\kappa/8$, the point $y$ has $H_y\to H_O$ surjective and $d_1(y)\le32m/(\kappa d)$. For such $y$ each substituted element has conditional probability $p^{-d_1(y)}$ of belonging to $H_y\gamma_2$, since that subgroup maps onto $H_O$ and all fibers have the same relative size. Thus in each selected interval the probability that all substituted elements lie in this subgroup is at least

$$
              p^{-256 m^2\ell/(\kappa^2 d^2)}.
$$

If this occurs the degree one inputs in that interval lie in $\mathfrak h_1(y)$. By [run](4_depth.md#15_depth/4_depth::lem::run) the bracket is then in $\mathfrak h_c(y)$, and the final power fixes $y$. Independence and expectation now give

$$
   \kappa\le3\kappa/8+
          \exp\big(-(N/2)p^{-256m^2\ell/(\kappa^2 d^2)}\big).
$$

This yields $d\ll\log c\ll_\kappa b+m^2ub/d^2$. Together with the earlier case $d=O(b)$ and $d\le m$, we obtain $d^3\ll_\kappa m^2ub$. Indeed if the first term dominates, $d^3\ll_\kappa m^2 b$ suffices. Finally $m^2ub=W^2 b/u\ll W^2\log(2+W)$. $\blacksquare$

---

<a id="15_depth/5_support::prop::depth"></a>`prop::depth`

**Proposition (Derived length under a short movement bound).**
Let $X\to\infty$, $K=\log X$, $W=\log R>0$, $\log K=o(W)$ and $W=o(K)$. A finite soluble permutation group $G=\langle S\rangle$ acts faithfully on at most $X^5$ points with an invariant probability, with $1\in S=S^{-1}$ and $\log|G|\le X^5$.

Suppose it preserves each member of a partition into sets of size at most $R$. Every nonidentity word of length at most $X^{3000}$ moves mass at least $\kappa>0$, fixed. For each $O$ the map $G\to G_O\times G_Q$ is onto except for $Q$ of total mass at most $\kappa/100$. Then

$$
              \operatorname{dl}G\ll_\kappa W^{2/3}\log^{1/3}(2+W).
$$

**Proof.**
By [short_tail](3_tail.md#15_depth/3_tail::thm::short_tail) some $J=O(\sqrt W)$ gives a nilpotent group $T=G^{(J)}$ whose elements all have length at most $X^{20}$. Joint surjectivity on each good pair passes to $T$, since derived groups commute with surjections and products. It passes also to each Sylow subgroup $P$ of $T$, since a Sylow subgroup of a product is the product of its projections. For every point $y$ of a good $Q$ the elements of $P$ fixing $Q$ pointwise already map onto $P_O$. Thus [stabilizers](#15_depth/5_support::lem::stabilizers) applies to each Sylow subgroup. Their direct product is $T$ and $J$ is absorbed by the claimed bound. $\blacksquare$
