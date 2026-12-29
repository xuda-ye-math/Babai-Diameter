---
namespace: 17_packing/1_clusters
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../3_sections/1_setup.md
  - ../14_orders/1_Gaussian.md
---

# Counting permutations and grouping weighted points

We first bound the number of permutations whose short relations are controlled by a soluble group. We then apply the bound to relations between Hilbert space points with arbitrary probability weights. All parameters in this module are local. Products act on the left, with the rightmost factor acting first.

---

<a id="17_packing/1_clusters::def::labels"></a>`def::labels` << [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Definition (Labelled permutations).**
A finite family consists of pairs $(p_x,h_x)$ indexed by $x$, with $p_x$ a permutation of a common $D$-point set with $D\ge1$ and $h_x$ in a common soluble group of derived length $t$. A relation of length at most $l$ is a word of at most $l$ letters and inverse letters whose product in the labels $h_x$ is $1$. Its permutation is obtained by substituting the corresponding $p_x$, with the same order and signs. Write $d_{\rm H}$ for normalized Hamming distance, the proportion of arguments on which two permutations disagree. This distance is unchanged by multiplying both permutations on the left or both on the right by the same permutation.

---

<a id="17_packing/1_clusters::lem::orbit_quotient"></a>`lem::orbit_quotient` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Lemma (Large orbits under stabilizers).**
There is an absolute $C_1$ with the following property. If a permutation group $K$ on $m$ points satisfies $h(K)>C_1m$, some orbit has a $K$-invariant partition whose set $Y$ of parts satisfies

$$
 |Y|\ge100,\qquad |K_{(A)}b|\ge100
       \quad(A\subseteq Y,\ |A|\le3,\ b\in Y\setminus A).
$$

Here $K_{(A)}$ fixes $A$ pointwise in the action on $Y$.

**Proof.**
The group embeds into the product of its images on its orbits. We bound the order of a transitive image on $n$ points when no such partition exists. The case $n<100$ costs at most $\log(n!)=O(n)$ in logarithmic order.

Take $n\ge100$. Let $r$ be the least size of an orbit of a point stabilizer on points other than the fixed point. The orbit of an ordered pair attaining this minimum gives an invariant directed graph of outdegree $r$. Its indegree is constant by transitivity and hence is also $r$. The undirected graph obtained by forgetting directions has degree between $r$ and $2r$. Its connected components form a system of blocks, each of size at least $r+1$.

We bound the logarithmic order of the kernel on the component set by $O(n)$ with an absolute constant. For $r<100$, choose a rooted spanning tree per component. Given the image of the parent, the child has at most $2r$ possible images. The root image has at most $|C|$ choices in its component $C$. This gives the bound.

Suppose $r\ge100$. Failure of the desired condition on the points themselves gives an ordered list $A$ of one to three distinct points and $b\notin A$ with $|K_{(A)}b|\le99$, using $K$ here for the transitive image. For each $z$ there are at least $r/9$ disjoint lists of the form $gA$ with $gb=z$.

Indeed, for $g$ uniform with $gb=z$ each coordinate of $gA$ is uniform on an orbit of $K_z$ of size at least $r$. After $l$ disjoint choices the probability of intersection is at most $9l/r$. If the images of the members of one such list are specified, the image of $z$ has at most $99$ possibilities by the stabilizer bound conjugated by $g$.

Choose points independently with probability $r^{-1/6}$. The probability that none of the disjoint lists for a given $z$ is entirely selected is at most $\exp(-\sqrt r/9)$. Add each such uncovered $z$. The expected size is $O(nr^{-1/6})$. Also choose a dominating set of size $O(n\log r/r)$ by sampling points with probability $2\log r/r$ and adding those with no selected point in their closed neighbourhood. The expected number of additions is at most $n(1-2\log r/r)^{r+1}\le n/r^2$. Fix choices with the stated size bounds and take their union.

In each component the chosen points are connected if points at distance at most three are joined. Indeed, map each vertex of a path to itself if chosen and otherwise to a chosen neighbour. The images of consecutive vertices have distance at most three. Use a spanning tree of this new graph and insert the intermediate vertices along its edges. This at most triples the number of chosen points and makes them connected in each original component. The rooted tree count on these sets costs at most

$$
       \sum_{\text{components }C}\log|C|+
           O(nr^{-1/6}\log(2r))=O(n).
$$

Each remaining point has a list whose images are already known, so its image costs at most $\log99$. This bounds the kernel.

The action on the components is transitive on at most $n/2$ points. A partition satisfying the condition there pulls back to a partition with the same action on the parts. We can thus continue with the image on components. Logarithmic orders add over the successive kernels and final image. The geometric sum is $O(n)$, proving the lemma after summing over the original orbits. $\blacksquare$

---

<a id="17_packing/1_clusters::lem::small_blocks"></a>`lem::small_blocks` << [def::labels](#17_packing/1_clusters::def::labels), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (Entropy on preserved small sets).**
Take labelled permutations with $B\ge\max(10,\log(2D),2^t)$. Suppose every relation of length at most $\Xi=B^{500}$ moves at most $\Xi^{-2}D$ points. Let $C$ run through disjoint nonempty sets, each preserved by every permutation and of size $m_C\le B^3$. Write $p_x|_C$ for the restriction of $p_x$ to $C$. For any law of the index $x$ we have

$$
        \sum_C\mathsf H(p_x|_C)
          \le C_0\left(\sum_C m_C+D/B\right)
$$

with an absolute constant $C_0$.

**Proof.**

1. **One random word for all the sets.**
   Draw $N=\lceil B^{100}\rceil$ independent indices under the given law. Given the resulting list, a random word $g$ has a number of steps uniform on $0,\ldots,H-1$, where $H=\lceil B^{400}\rceil$. Each step independently stays put with probability $1/2$ and otherwise uses a uniformly chosen list entry with a uniformly chosen sign. We use fresh choices of this word whenever specified.

   Fix $C$ and write $K$ for the permutation group on $C$ generated by this list. For now suppose the log order<sup>[scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)</sup> satisfies $h(K)>C_1m_C$ and let $Y$ be as in [orbit_quotient](#17_packing/1_clusters::lem::orbit_quotient). On any orbit of ordered tuples of at most four members of $Y$, there are at most $B^{12}$ points. Let $P_1$ be the symmetric single-step transition matrix and $v$ the column of the averaged transition from a point $a$. Then

   $$
      v=H^{-1}\sum_{i=0}^{H-1}P_1^i e_a,\qquad
      (I-P_1)v=H^{-1}(I-P_1^H)e_a,\qquad
      \langle v,(I-P_1)v\rangle\le2/H .
   $$

   The quadratic form is half the sum of squared differences over ordered pairs weighted by transition probabilities. Each generator edge has transition probability at least $1/(4N)$. By a path between any two vertices, their coordinates of $v$ differ by at most $4 B^{12}\sqrt{N/H}$. This bounds each coordinate error from uniform on the orbit.

   In particular the output law of $g$ on one point of $Y$ differs from uniform in total variation by at most $B^{-20}$. For fixed $s\in K$, the law of $gsg^{-1}$ on any one or two prescribed inputs differs from that of a uniformly random conjugate by at most $2B^{-20}$. For two inputs $a_1,a_2$ and prescribed outputs $b_1,b_2$, sum over the possible inverse images $c_1,c_2$. Each summand is the probability that $g$ sends

   $$
         (c_1,c_2,sc_1,sc_2)\quad\text{to}\quad(a_1,a_2,b_1,b_2).
   $$

   Unreachable tuples have zero probability under both laws. Multiplying the coordinate error by $|Y|^4\le B^{12}$ covers the sum over both inverse images and outputs. One input can be repeated to obtain the one-point assertion.

2. **A word in successive derived groups.**
   Write $w(s)$ for the fraction of $Y$ moved by $s$. For $w(s)\ge .9$ and $v_1=gsg^{-1}$ we have $\mathbb E w([s,v_1])\ge .7$. Indeed, $w([s,v_1])$ is the proportion of $a$ with $sv_1a\ne v_1sa$.

   Use first an exactly uniform conjugate. With $a$ uniform, discard $sa=a$ at cost at most $.1$. For $b=sa\ne a$, the probability of $v_1b=b$ is at most $.1$ by transitivity. That of $v_1b=a$ is at most $.01$ by invariance under the stabilizer of $b$.

   Given $v_1a$, the point $v_1b$ differs from it. At any prescribed point outside $\{a,b,v_1a\}$ the conditional probability is at most $.01$, by conjugation invariance under the pointwise stabilizer of those at most three points and the property of $Y$. This covers the remaining possibilities for $v_1b=sv_1a$. The two-point error of step 1 leaves the claimed lower bound.

   Consequently $c=[s,v_1]$ has $w(c)\ge1/2$ with probability at least $.4$. Given any such $c$, form $s'$ by multiplying ten independent conjugates $gcg^{-1}$, all using the word law of step 1. Each factor fixes any given point with probability at most $.51$ and sends it to any other prescribed point with probability at most $.011$. This follows from the one-point comparison and the stabilizer orbit condition. If the current probability of being at the starting point is $p$, the next is at most $.51p+.011$. After ten factors it is at most

   $$
              .51^{10}+.011/(1-.51)<.03.
   $$

   Thus $w(s')\ge .9$ with probability at least $.7$ by Markov's inequality for the fixed fraction.

   Start with a random word $g$ and repeat the operation $s\mapsto s'$ exactly $t$ times, always carrying out all ten conjugations. The initial probability of $w(g)\ge.9$ is at least $.8$, since the expected fixed fraction is at most $1/100+B^{-20}$. Each operation preserves success with conditional probability at least $.4\cdot .7=.28$. These estimates are for the given $C$ but the word law uses no choices from $C$ or $Y$.

3. **Counting moved points.**
   Each operation sends a label in the $i$-th derived group to one in the next, since derived groups are normal. Word length $l$ increases to at most $40l+60H$ by expanding the commutator and conjugations. Starting from length at most $H$, the last length is at most $3H\cdot 40^t\le\Xi$ since $2^t\le B$. Its label is $1$.

   Each set $C$ with $h(K)>C_1m_C$ has conditional probability at least $.8\cdot .28^t$ of a nontrivial action on its $Y$, which moves at least one point of $C$. Disjointness and the relation hypothesis give, for every list,

   $$
      \sum_{C:\ h(K)>C_1m_C}m_C
        \le \frac{B^3\Xi^{-2}D}{.8\cdot .28^t}\le B^{-10}D ,
   $$

   where $K$ is computed separately for each $C$.

4. **Entropy of a further draw.**
   Take a new independent index $x$. Let $\epsilon_C$ be the unconditional probability that $p_x|_C$ is outside $K$. The probability of enlarging the generated group decreases as the number of independent samples increases, since the groups are nested and the law of the next sample is fixed. Each strict increase at least doubles the order, so $\epsilon_C\le\log_2(m_C!)/N$.

   Condition on the list, record membership in $K$, and use the logarithm of the number of possibilities in each case. The entropy chain rule and concavity of binary entropy give

   $$
      \mathsf H(p_x|_C)
        \le h_2(\epsilon_C)+\epsilon_C\log(m_C!)+\mathbb E\log|K|.
   $$

   Here the chain rule follows by factoring joint probabilities into marginal and conditional probabilities in the entropy sum<sup>[information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)</sup>. The first term is at most $\log2$ and the second is $O(m_C)$ since $\log(m_C!)\le3m_C\log B$. For the last term sum $C_1m_C$ over the sets satisfying this order bound and use $3m_C\log B$ on the exceptions of step 3. This proves the asserted estimate. $\blacksquare$

---

<a id="17_packing/1_clusters::lem::spread"></a>`lem::spread` << [def::labels](#17_packing/1_clusters::def::labels)

**Lemma (Images outside a random sample).**
There is an absolute $C$ with the following property for all sufficiently large $B\ge\max(10,\log(2D),2^t)$. Let $E$ be a nonempty family of labelled permutations of $D$ points whose permutation coordinates $p_x$ are pairwise distinct. Suppose they fix the complement of a set $\Omega$ of size $n>D/B$. Suppose that relations of length at most $B^{2000001}$ move at most $B^{-2000001}D$ points. Assume that prescribing images at any $l$ distinct points of $\Omega$ leaves at most $|E|e^{-Cl}$ choices from $E$.

Set $\theta=B^{-10}$ and $\beta=B^{-200}$. Independently include each point of $\Omega$ in $S$ with probability $\zeta=1-(1-\theta)^3$. There is an integer $0\le j\le B^{4000}$ such that the product $G$ of $j$ independent uniform draws from $E$, independent of $S$, satisfies for an independent uniform $q\in\Omega$

$$
 \Pr\left\{\max_z \Pr(Gq=z\mid q,S,G|_S)>\beta\right\}\ll B^{-9}.
$$

**Proof.**
Use $C=10(C_0+1)$ with $C_0$ from [small_blocks](#17_packing/1_clusters::lem::small_blocks). Use the Hilbert–Schmidt norm<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup> on matrices and regard permutations as matrices on $\Omega$, sending $e_i$ to $e_{yi}$ for a permutation $y$. For the product $G_j$ of $j$ independent uniform draws, including the empty product at $j=0$, set

$$
         P_j=\mathbb E(G_j\mid S,G_j|_S),\qquad
         \phi_j=n^{-1}\mathbb E\|P_j\|_2^2 .
$$

1. **Two conditional means.**
   Let $G_{j+1}=G_j y$ for an independent uniform $y\in E$. Put $S'=yS$ and $F=\mathbb E(G_j\mid S',G_j|_{S'})$. Since $S'$ has the same law as $S$ independently of $y$, $F$ has the same law as $P_j$. Given $S,y,G_j|_{S'}$, the conditional mean of $G_{j+1}$ is $Fy$. These data determine $S,G_{j+1}|_S$. Projecting successively onto the two spaces of measurable matrices gives

   $$
       n^{-1}\mathbb E\|Fy-P_{j+1}\|_2^2=\phi_j-\phi_{j+1}.
   $$

   Indeed the conditional mean of $Fy$ with the coarser data is $P_{j+1}$ and right multiplication by $y$ preserves the norm. As $0\le\phi_j\le1$, fix $0\le j<\lfloor B^{4000}\rfloor$ with difference at most $2B^{-4000}$. Take $G=G_j$.

   The record $\mathcal L=(S,y|_S,G|_{S'})$ already determines $F$ and $P_{j+1}$. Given this record, $y$ stays uniform among the elements of $E$ giving $y|_S$, because $S'$ depends only on the first two entries and $G$ is independent of $S,y$. Draw a conditionally independent copy $y'$ of $y$. Subtract $Fy'$ from $Fy$, using $P_{j+1}$ between them. We get

   $$
   \begin{aligned}
     \mathbb E\|Fy(y')^{-1}-F\|_2^2 &\le8n B^{-4000},\\
     \mathsf H(y\mid\mathcal L)&\ge\log|E|-3\theta n\log D .
   \end{aligned}
   $$

   The last inequality for entropy<sup>[information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)</sup> follows since the images on $S$ cost at most $|S|\log D$ given $S$ and $\mathbb E|S|=\zeta n\le3\theta n$.

2. **Components of large columns.**
   Write $c_i=Fe_i$, $r=B^{400}$. The matrix $F$ is doubly stochastic. Choose $u\in[1/(2r),1/r]$ depending only on $F$ such that at most $20rB^{-900}n$ points have $|\|c_i\|^2-u|\le3B^{-900}$. Uniform averaging over this interval gives such a threshold. In

   $$
                  D_*=\{i:\|c_i\|^2\ge u\},
   $$

   join points whose columns have distance at most $1/(100r^2)$. Each connected component has size at most $\lceil8r\rceil$. Otherwise take the first $\lceil8r\rceil$ vertices of a rooted tree in connected order, starting at $a$. Each column so reached has inner product with $c_a$ at least $1/(2r)-\lceil8r\rceil/(100r^2)\ge1/(4r)$. This contradicts $\sum_i\langle c_a,c_i\rangle=1$ and nonnegativity.

   For $v=y(y')^{-1}$ mark the entire component of each $i\in D_*$ near the threshold as above or with $\|c_{vi}-c_i\|>B^{-900}$. Every unmarked component is preserved by $v$. Indeed the squared norm changes by at most $2B^{-900}$ and the two columns are joined if distinct. Step 1 and the column formula for the squared matrix norm show that the expected number of marked points is at most

   $$
          \lceil8r\rceil\big(20rB^{-900}+8B^{1800-4000}\big)n
                 \ll B^{-90} n.
   $$

   For each $\mathcal L$ fix $y'$ so the conditional expected number marked does not increase. In what follows $y'$ is this function of the record.

3. **Recovering images.**
   Given $\mathcal L$, record the marked set and its pointwise images under $v$. If the expected marked fraction is $p$, the conditional entropy averaged over $\mathcal L$ is at most

   $$
               n h_2(p)+pn\log D=O(B^{-80}n)
   $$

   by summing the entropies of the point indicators, using concavity and bounding $h_2(p)\le p\log(e/p)$, with value zero at $p=0$.

   Condition further on this record. Every possible $v$ preserves each of the same unmarked components. Retain $v$ on all $D$ points with label $h_y h_{y'}^{-1}$. Use [small_blocks](#17_packing/1_clusters::lem::small_blocks) at $B'=B^{2000}$ under the conditional law. The component bound is below $(B')^3$, the relations use at most $2(B')^{500}\le B^{2000001}$ letters of $E$, and $B^{-2000001}\le(B')^{-1000}$. Thus the entropy of the combined restrictions is at most $C_0|D_*|+C_0D/B'$.

   At this point the images under $y$ of the fixed inputs $(y')^{-1}D_*$ are known. The assumed bound for prescribed images leaves entropy at most $\log|E|-C|D_*|$. Using the chain rule for these records in the lower bound of step 1 gives

   $$
       (C-C_0)\mathbb E|D_*|\le3\theta n B+O(B^{-80}n),
   $$

   since $D<Bn$. A column containing an entry greater than $\beta$ has squared norm exceeding $\beta^2=1/r$ and belongs to $D_*$. The columns of $P_j$ are the conditional point laws and $P_j$ has the law of $F$. Dividing the bound by $n$ gives the conclusion. $\blacksquare$

---

<a id="17_packing/1_clusters::prop::permutations"></a>`prop::permutations` << [def::labels](#17_packing/1_clusters::def::labels), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale)

**Proposition (A linear bound for the logarithm of the number of permutations).**
Let $\mathcal B$ be a nonempty family of labelled permutations of $D$ points whose permutation coordinates $p_x$ are pairwise distinct. Put $C_*=3000000$ and take $B\ge\max(10,\log(2D),2^t)$. If each relation of length at most $B^{C_*}$ moves at most $B^{-C_*}D$ points, then

$$
                            h(\mathcal B)\ll D .
$$

**Proof.**
For bounded $B$ use $h(\mathcal B)\le D\log D$. We take $B$ sufficiently large and $C$ as in [spread](#17_packing/1_clusters::lem::spread).

1. **A subfamily with dispersed images.**
   Suppose $h(\mathcal B)>(C+1)D$. Call a point active for a nonempty subfamily if its image varies on that subfamily. Maximize log size minus $C$ times the number of active points. The maximum exceeds $D$. If $\Omega$ is the maximizing active set and $n=|\Omega|$, then $n\log D>D$, as specifying all active images determines the permutation in this subfamily. Hence $n>D/B$.

   Multiply the permutations of this subfamily on the left by the inverse of a fixed member, and do the same in the labels. The resulting $E$ fixes the complement of $\Omega$. Prescribing $l$ distinct active images removes at least $l$ active points, so maximality gives the fibre bound in [spread](#17_packing/1_clusters::lem::spread). Replacing each letter by two original letters gives its relation hypothesis. Take $G$ from that lemma and retain its random word in the original labelled permutations. It has length at most $2B^{4000}$.

2. **A commutator of random permutations.**
   Put $\alpha=B^{-100}$, $\theta=B^{-10}$, $\beta=B^{-200}$. For a random permutation $V$ of $\Omega$, write

   $$
           \Delta(V)=\frac1n
                 \sum_{a,b:\ \Pr(Va=b)>\alpha}\Pr(Va=b).
   $$

   These transitions of probability above $\alpha$ will be called heavy. Transposing the transition matrix gives $\Delta(V^{-1})=\Delta(V)$. Each input has at most $1/\alpha$ heavy targets. Outside the exceptional event of [spread](#17_packing/1_clusters::lem::spread), the conditional probability of landing in any fixed list of at most $1/\alpha$ targets for $q$ is at most $\beta/\alpha$. Hence $\Delta(G)\ll B^{-9}$.

   Let $b,s$ be independent copies of $V$, independent of $G$. For $U=[G^{-1}bG,s]$ we claim

   <a id="17_packing/1_clusters::ineq::transition"></a>`ineq::transition (?)`
   $$
                    \Delta(U)\le 2\Delta(V)+O(B^{-9}).
   $$

   For an independent uniform $q\in\Omega$, fix arbitrary lists $A(q)$ of at most $1/\alpha$ targets. Follow the inverse word in order,

   $$
     z=G^{-1}b^{-1}Gq,\qquad r_1=s^{-1}z,\qquad
     t_1=G^{-1}bG r_1,\qquad p=s t_1=U^{-1}q .
   $$

   Discard a heavy transition of $b^{-1}$ at $Gq$ or of $s^{-1}$ at $z$. The total probability discarded is at most $2\Delta(V)$, as each of those inputs is uniform independently of the next permutation. Call the remaining event light. For $x\in\{z,r_1,t_1\}$ and $i\in\Omega$ we have $\Pr(\text{light},x=i\mid G,q)\le\alpha$. For $z$ use the transition of $b^{-1}$. For $r_1,t_1$ first fix $b$, then use $s^{-1}$ and the fixed permutation $G^{-1}bG$.

3. **Three sampled positions.**
   Independently form three random sets $S_1,S_2,S_3$ by independent inclusion with probability $\theta$. Their union $S$ has the law of [spread](#17_packing/1_clusters::lem::spread). Say a trajectory is hit if $t_1\in S_1$, $r_1\in S_2$ and $z\in S_3$. Even for coincident positions the hit probability given the trajectory is $\theta^3$.

   If it is hit and $p\in A(q)$, the data $q,b,s,S_1,S_2,S_3,G|_S$ give at most $1/\alpha$ possibilities for $Gq$. Indeed, for each guess of $p$ use

   $$
                t_1=s^{-1}p,\qquad r_1=G^{-1}b^{-1}Gt_1,\qquad
                z=sr_1,\qquad Gq=bGz .
   $$

   Look up the inverse in the second step on the image of $S_2$, skipping any guess without the required entries. Given $q,S,G|_S$, the three subsets and $b,s$ give no further information about $G$. Off the exceptional event in [spread](#17_packing/1_clusters::lem::spread), the hit and $p\in A(q)$ thus have joint probability at most $\beta/\alpha$.

   To handle the exceptional event, fix $G,q$ and let $Z$ be the probability over $b,s$ of being light and hit, with all three sets given. Over the random sets,

   $$
             \mathbb E Z\le\theta^3,\qquad \operatorname{Var} Z\le3\alpha .
   $$

   For the variance, expand the square with two independent draws of $b,s$. For two light trajectories the hits are independent unless the two values in some one of the three positions agree. At each position the total probability of agreement with both trajectories light is at most $\alpha$, by the atom estimate of step 2. This proves the bound.

   The exceptional event depends only on $G,q$ and the sets. Its contribution to light hits is at most $\theta^3 O(B^{-9})+\sqrt{3\alpha}$, by subtracting the conditional mean of $Z$ over the sets and using Cauchy–Schwarz. Divide the light hit bound by $\theta^3$ and add the heavy transitions. This gives

   $$
      \Pr(p\in A(q))\le2\Delta(V)+O(B^{-9})
                       +\theta^{-3}(\beta/\alpha+\sqrt{3\alpha}) .
   $$

   The last term is $O(B^{-20})$. Use the heavy targets of $U^{-1}$ as the lists and invert to obtain [transition](#17_packing/1_clusters::ineq::transition).

4. **Termination in the label group.**
   Starting with $V_0=G$, use fresh independent samples in step 2 to construct $V_{i+1}$ from the law of $V_i$. The labels lie in the $i$-th derived group by normality, and word length increases from $l$ to at most $4l+8B^{4000}$. At step $t$, $4^t\le B^2$ gives length at most $10B^{4002}$. Hence each resulting word is a relation covered by the hypothesis.

   On $\Omega$ the expected fixed fraction is at least $1-B^{-C_*}D/n$. The contribution of light diagonal transitions is at most $\alpha$. Thus $\Delta(V_t)>1/2$. Iterating [transition](#17_packing/1_clusters::ineq::transition) gives $\Delta(V_t)\ll 2^t B^{-9}\le B^{-8}$ up to an absolute factor. This contradiction proves the bound. $\blacksquare$

---

<a id="17_packing/1_clusters::as::relations"></a>`as::relations` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Assumption (Weighted relations).**
Let $k$ be a positive integer tending to infinity. Fix $c_0\ge1$, and take a positive integer $d$ and a soluble subgroup $\Gamma$ of a group with increasing balls $(V_s)$, with

$$
      \log(2d)\le c_0k,\qquad
      t=\operatorname{dl}\Gamma\le c_0\log(2k),\qquad
      L=k^{C_L},\qquad C_L=\lceil10^{11}(1+c_0)\rceil .
$$

Take at most $d$ indices with probabilities $p_i>0$ summing to one. Each index gives a Hilbert space point $u_i$, and $\rho(i,j)=\|u_i-u_j\|\le2$. The points may coincide. Let $B_r(i)$ denote the closed ball of radius $r$ about $i$ for these distances. Put $\mathcal H=\Gamma\cap V_{2L}$.

For each $g\in\mathcal H$ take a relation $R_g$ on the indices. Within each relation we require

$$
          |\rho(i,i')-\rho(j,j')|\le L^{-1}
                  \quad((i,j),(i',j')\in R_g).
$$

A coupling of $p$ with itself is admissible for $g$ if it gives $R_g$ probability at least $1-L^{-1}$. Assume such a coupling exists for each $g$. Whenever $g,h,hg\in\mathcal H$, assume there is also a coupling $(i,j,l)$ of three copies of $p$ with

$$
       \Pr\{(i,j)\in R_g,\ (j,l)\in R_h,\ (i,l)\in R_{hg}\}
                       \ge1-L^{-1}.
$$

Its two-coordinate marginals may depend on all three group elements.

---

<a id="17_packing/1_clusters::lem::balance"></a>`lem::balance` << [as::relations](#17_packing/1_clusters::as::relations)

**Lemma (Dividing the points by local mass).**
Under the weighted relation assumptions the indices can be divided into high and low sets with the following properties. The high set is a union of $O(d/k^4)$ disjoint sets of diameter at most $k^{-30}$. Every low $i$ satisfies $p(B_{k^{-81}}(i))\le8k^4/d$. For every $g$ and every admissible coupling for it, except for mass at most $L^{-.08}$ the pair belongs to $R_g$ and the endpoints have the same designation.

**Proof.**

1. **A balanced kernel.**
   Put $a=k^{-40}$ and $Q_{ij}=\exp(-\rho(i,j)^2/a^2)$. The matrix $Q$ is positive semidefinite. Indeed, realify the points and factor $\exp(-\|u_i\|^2/a^2)$ from each row and the corresponding factor from each column. The remaining entries $\exp(2\langle u_i,u_j\rangle/a^2)$ are given by the convergent power series with nonnegative coefficients in the Gram matrices of tensor powers.

   Choose $b_i>0$ with

   $$
               b_i\sum_j Q_{ij}p_jb_j=1,\qquad m_i=b_i^{-2}.
   $$

   For existence, minimize $\frac12\sum_{i,j}p_ip_j Q_{ij}e^{t_i+t_j}-\sum_i p_i t_i$. The diagonal terms together with the linear terms already tend to infinity as $\max_i|t_i|\to\infty$. At a minimum the derivative equations give the required equalities with $b_i=e^{t_i}$. The diagonal contribution gives $m_i\ge p_i$, so $\sum_i p_i b_i\le\sqrt d$.

   For any index set $F$, the sum $\sum_{j,l\in F}p_jp_l b_jb_l Q_{jl}$ is at most $p(F)$ by normalization. Use Cauchy–Schwarz for $Q$ between the $i$-th coordinate and $(p_jb_j1_F(j))_j$, taking $F=B_{ka}(i)$. Estimating the other terms by the Gaussian tail gives

   $$
        \sqrt{m_i}=\sum_j Q_{ij}p_jb_j
                   \le\sqrt{p(B_{ka}(i))}+e^{-k^2}\sqrt d .
   $$

   If $\rho(i,j)\le a^2/k$, their kernel rows have entrywise ratios in $[e^{-4/k},e^{4/k}]$ since all distances are at most two. The same bounds hold for $b_i/b_j$ by normalization. In particular on this ball $b_j\ge b_i/2$ and $Q_{ij}\ge1/2$ for large $k$. Therefore

   $$
                  p(B_{a^2/k}(i))\le4m_i .
   $$

2. **Stability under any admissible coupling.**
   Fix such a coupling $\nu$ and let $G_0$ be the set of pairs satisfying its relation. Pull $Q$ back by the first and second coordinates to kernels $Q_1,Q_2$ acting by integration against $\nu$. On a pair $(i,j)$ write $u=b_i$, $v=b_j$. We have $u(Q_1u)=v(Q_2v)=1$ pointwise. On $G_0\times G_0$ the kernel ratios lie in $[e^{-\epsilon},e^\epsilon]$ with $\epsilon=4 L^{-1}a^{-2}\le L^{-.9}$ by the distortion bound.

   With inner products for $\nu$, positivity of $Q_1$ gives

   $$
   \begin{aligned}
     &\langle u1_{G_0},Q_1(v1_{G_0})\rangle+
           \langle v1_{G_0},Q_1(u1_{G_0})\rangle\\
     &\qquad\le\langle u1_{G_0},Q_1(u1_{G_0})\rangle+
           \langle v1_{G_0},Q_1(v1_{G_0})\rangle
                 \le 1+e^\epsilon .
   \end{aligned}
   $$

   For the last inequality replace $Q_1$ by $Q_2$ in the second term with factor $e^\epsilon$ and enlarge both sets of integration. The functions $uQ_1(u1_{G_0^c})$ and $vQ_2(v1_{G_0^c})$ have integrals at most $L^{-1}$ by symmetry and normalization. Within $G_0$ both are at most $L^{-1/2}$ on a set $F$ of mass at least $1-3L^{-1/2}$. On $F$ use $Q_1(v1_{G_0})\ge e^{-\epsilon}(1-L^{-1/2})/v$ and $Q_1(u1_{G_0})\ge(1-L^{-1/2})/u$. Thus

   $$
          (1-L^{-1/2})e^{-\epsilon}
          \int_F (u/v+v/u)\,d\nu \le1+e^\epsilon.
   $$

   Since $e^x+e^{-x}-2\ge x^2$, the integral of $\log^2(u/v)$ over $F$ is $O(L^{-1/2})$. Using $\log(m_i/m_j)=-2\log(u/v)$ we obtain

   $$
               \Pr_\nu\{|\log(m_i/m_j)|>L^{-.1}\}\ll L^{-.3}.
   $$

3. **A single threshold.**
   Choose $\tau\in[k^4/d,2k^4/d]$ such that the mass with $|\log(m_i/\tau)|\le2L^{-.1}$ is $O(L^{-.1})$, by averaging uniformly in $\log\tau$. Declare $i$ high if $m_i\ge\tau$ and low otherwise. A change of designation away from the threshold entails the exception of step 2, so its probability together with failure of the relation is at most $L^{-.08}$.

   The bound for low indices follows from $a^2/k=k^{-81}$. For each high index, $p(B_{ka}(i))\ge k^4/(4d)$ by step 1, since $\log(2d)=O(k)$. Take a maximal set of high indices at pairwise distances greater than $2ka$. Their $ka$ balls are disjoint, and their $2ka$ balls cover the high set. Assign every high index to one covering ball. This gives at most $4d/k^4$ classes of diameter at most $4ka\le k^{-30}$. $\blacksquare$

---

<a id="17_packing/1_clusters::prop::clusters"></a>`prop::clusters` << [as::relations](#17_packing/1_clusters::as::relations)

**Proposition (Clustering and counting).**
Under the weighted relation assumptions we can discard mass $O(k^{-40})$ and divide the remaining indices into a high set and a light set. The high set is partitioned into $O(d/k^4)$ classes of diameter at most $k^{-30}$. The elements of $\Gamma\cap V_2$ can be partitioned into at most $\exp(O(d))$ classes with the property below.

For each pair $g,h$ in the same class there is a subset of the light set of mass $O(k^{-30})$ such that for every light index $i$ outside this subset, each of $R_g,R_h$ has an image of $i$ and

$$
           \rho(j,l)\le k^{-30}
                 \quad\text{whenever } (i,j)\in R_g,\ (i,l)\in R_h .
$$

The constants may depend on $c_0$.

**Proof.**

1. **Blocks of low indices.**
   Use the high and low sets from [balance](#17_packing/1_clusters::lem::balance). For $r,\lambda,\xi>0$ let $D$ be the largest subset of the low set with

   $$
             p(B_r(i)\cap D)\ge\lambda/d\qquad(i\in D).
   $$

   It exists since unions preserve the property. Equivalently, successively remove any index violating the condition within the remaining set. Such an index cannot belong to any admissible subset. Its own mass is less than $\lambda/d$, so the total removed is at most $\lambda$. On $D$ join indices of distance at most $\xi$, taking the connected components as blocks.

   Choose parameters in the intervals

   $$
         r\in[L^{-.002},2L^{-.002}],\qquad
         \lambda\in[k^{-50},2k^{-50}],\qquad
         \xi\in[k^{-200},2k^{-200}].
   $$

   Write $D^\pm$ for the corresponding sets at the parameters

   $$
     (r^\pm,\lambda^\pm,\xi^\pm)
         =(r\pm2/L,\ \lambda\mp L^{-.04},\ \xi\pm10L^{-.002}).
   $$

   The plus choice relaxes the conditions and the minus choice tightens them. For either choice and all intermediate parameters every block $C$ satisfies

   $$
     \frac{k^{-50}}{2d}\le p(C)\le\frac{8k^4}{d},
          \qquad \operatorname{diam}C\le k^{-120}.
   $$

   The lower bound follows from $r^+<\xi^-$. For the diameter bound, suppose a path from $i$ reaches distance greater than $k^{-120}/2$. At the first crossing of each distance $10j k^{-200}$, $1\le j\le k^{60}$, the excess is at most $3k^{-200}$. Thus the selected points have pairwise distances greater than $2r^+$. Their disjoint $r$ balls with the parameters in use, intersected with the set in use, each have mass at least $k^{-50}/(2d)$. All are in $B_{k^{-81}}(i)$, contradicting [balance](#17_packing/1_clusters::lem::balance) since $k^{10}/2>8k^4$. The upper mass bound now follows from that same lemma.

2. **Stable blocks.**
   Under relaxation the set grows and old components can merge. The quantity

   $$
          F(r,\lambda,\xi)=2|D|-\#\{\text{blocks of }D\}
   $$

   is nondecreasing under relaxation and lies in $[0,2d]$. Each new point, first added as a singleton, increases it by one, and each merger of two components increases it again by one. Writing $F^\pm=F(r^\pm,\lambda^\pm,\xi^\pm)$, we see that $F^+-F^-$ is at least the number of blocks of $D^+$ that are not also blocks of $D^-$ with exactly the same members.

   Average the parameters independently and uniformly over their intervals. For a monotone function of range at most $2d$, the mean difference of two translates over an interval is at most $2d$ times the shift between them divided by the interval length, by cancellation of overlapping integrals. Changing the three parameters successively gives

   $$
       \mathbb E(F^+-F^-)
          \ll d\big(L^{-.998}+k^{50}L^{-.04}+k^{200}L^{-.002}\big)
               =o(dL^{-.0015})
   $$

   using the value of $C_L$ in [relations](#17_packing/1_clusters::as::relations). Fix a choice for which at most $dL^{-.0015}$ blocks of $D^+$ differ from blocks of $D^-$. Call each unchanged block stable. It is also a block of the intermediate $D$. Take $D$ for the light set, discarding low indices outside it.

3. **Transport of one block.**
   Fix $g\in\mathcal H$ and an admissible coupling. Call pairs of positive coupling mass good if they are in $R_g$ and both endpoints are low. A stable source block is qualified if the mass from it outside good pairs is at most $L^{-.04}/d$. By [balance](#17_packing/1_clusters::lem::balance) at most $dL^{-.04}$ stable blocks fail this condition. The same bound holds on the target side using the incoming mass.

   Let $C$ be a qualified stable source block and $F'$ the set of all targets of good pairs from $C$. For $j\in F'$ choose a corresponding $i\in C$. The $r^-$ ball of $i$ within $C$ has mass at least $\lambda^-/d$ as $C$ is a block of $D^-$.

   At least $(\lambda^--L^{-.04})/d=\lambda/d$ of this mass goes to $F'$ within $r^-+L^{-1}\le r^+$ of $j$ by distortion. The target marginal is $p$. This proves the relaxed mass condition within $F'$ and hence $F'\subseteq D^+$.

   Every point of $C$ is within $r^-$ of a point of $C$ having a good pair, since $\lambda^->L^{-.04}$. Follow a path of $C$ for the tighter parameters, replacing vertices having no good pair by such neighbours. Consecutive images in good pairs are at distance at most

   $$
                      \xi^-+2r^-+L^{-1}\le\xi^+ .
   $$

   Different images of one vertex have distance at most $L^{-1}$. Thus all of $F'$ lies in one block of $D^+$. Exchanging source and target gives the reverse assertion for a qualified stable target block.

4. **Partial bijections.**
   Keep only good pairs with both blocks stable and qualified on their respective sides. By step 3 the represented source and target blocks are in partial bijection. Among pairs with light source, the unretained mass is at most

   $$
        L^{-.08}+16k^4(L^{-.0015}+L^{-.04})\le L^{-.001}.
   $$

   Indeed, use [balance](#17_packing/1_clusters::lem::balance) for failure of goodness, then step 1 for the mass of unstable or unqualified source blocks. Each unstable block of $D$ is contained in a changed block of $D^+$, so the upper mass bound applies to their union by counting those larger blocks. The remaining good pairs have target in $D^+$, so the exceptions there cost at most the same bound using the target marginal.

   Fix one coupling for each $g$ and extend the corresponding partial bijection to a permutation $\pi_g$ of all light blocks. Except for light source points of mass at most $L^{-.001}$, a source has some $R_g$ image in its designated target block. Any other image is within $L^{-1}$ of that image and, if light, is in the same block since $L^{-1}<\xi$. This conclusion applies to images from other couplings as well.

5. **Multiplication.**
   Write $n$ for the number of light blocks. If $n<dk^{-50}$, their mass is at most $8 k^{-46}$, so discard them all and take one class of group elements. Otherwise use the three-coordinate coupling from [relations](#17_packing/1_clusters::as::relations) for $g,h,hg\in\mathcal H$. Starting from a light source, except for joint mass $O(L^{-.001})$ the other two indices are light and all three correspondences respect their chosen permutations. In fact each two-coordinate marginal is admissible. Step 4 bounds the mass leaving the light set on each leg, and the exceptions for the fixed permutations have the same bound by the prescribed marginals.

   If $\pi_h\pi_g$ and $\pi_{hg}$ disagree on a block, the whole probability of starting in it is exceptional. The lower mass bound and $n\ge dk^{-50}$ now give

   $$
             d_{\rm H}(\pi_h\pi_g,\pi_{hg})
                   \ll(d/n)k^{50}L^{-.001}=o(L^{-.0009}).
   $$

   Write $\epsilon=L^{-.0009}$. Taking both group elements equal to $1$ gives $d_{\rm H}(\pi_1,1)\le\epsilon$, and then inverse pairs give $d_{\rm H}(\pi_{g^{-1}},\pi_g^{-1})\le2\epsilon$.

6. **Counting the permutations.**
   Put $B=\max(10,k,\log(2d),2^t)$. For large $k$ we have $B\le k^{2(1+c_0)}$. With $C_*$ from [permutations](#17_packing/1_clusters::prop::permutations) the exponent $C_L$ ensures

   $$
           B^{C_*}\le L,\qquad 4B^{C_*}L^{-.0009}\le B^{-C_*}.
   $$

   Label $\pi_g$ by $g$ for $g\in\Gamma\cap V_2$, choosing one representative for each distinct permutation. Each prefix of a relation of length $l\le B^{C_*}$ lies in $\Gamma\cap V_{2L}$ by [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls). By bi-invariance of Hamming distance<sup>[labels](#17_packing/1_clusters::def::labels)</sup>, step 5 costs at most $2l\epsilon$ to replace inverse letters, $(l-1)\epsilon$ to multiply, and $\epsilon$ to compare with the identity for $l\ge1$. Hence [permutations](#17_packing/1_clusters::prop::permutations) bounds the number of distinct permutations by $\exp(O(n))$.

   Group by these permutations. For $g,h$ with the same permutation, remove the two sets of exceptional sources in step 4. For each remaining light source we can choose one image under each relation so that both lie in the same block. By the distortion bound, all possible images for the two relations are then within $k^{-120}+2/L\le k^{-30}$ of one another. The discarded low mass was at most $2k^{-50}$ before the optional removal of all light blocks. This proves every assertion. $\blacksquare$

---

<a id="17_packing/1_clusters::as::short"></a>`as::short` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Assumption (Radii and centralizers for a soluble subgroup).**
Let $k$ tend to infinity through positive integers. Fix $c_0\ge1$. In a finite group with increasing balls $(V_s)$ take a soluble subgroup $\Gamma$, and let $d\ge1$ and $M_0\ge0$ be integers satisfying

$$
    t=\operatorname{dl}\Gamma\le c_0\log(2k),\qquad
    \log(4d)\le c_0k,\qquad M_0\le c_0k .
$$

Use the following integer parameters, local to this setting,

$$
 \begin{aligned}
     C_L&=\lceil10^{11}(1+c_0)\rceil,\qquad
     L=k^{C_L},\qquad \mathcal H=\Gamma\cap V_{2L},\\
     m&=L^{1000},\qquad J=m^{100},\qquad N=10J,\qquad v=2000NL,\\
     s_0&=10^4(t+1)(M_0+1)v,\qquad r_0=4^t s_0,\\
     T&=m^{10^6},\qquad \mathcal R=T^{100}.
 \end{aligned}
$$

In particular $\mathcal R$ is a fixed power of $k$ depending only on $c_0$. Since $4^t\le k^{3c_0}$ for large $k$, the formulas give $r_0\le m^{102}$ and hence

$$
                 100r_0<T^{1/5},\qquad
                 N^3(100r_0+2L)<T .
$$

Assume that starting from any subset of $V_T$ and successively intersecting with centralizers of elements of $V_T$ gives at most $M_0$ strict decreases. Thus for any tests in $V_T$ and any candidate set in $V_T$, we may select at most $M_0$ of the tests with exactly the same common centralizer on the candidates. To do this, add a test causing a strict decrease whenever there is one. We write $C(A)$ for the common centralizer of a subset $A$ in the ambient group.

---

<a id="17_packing/1_clusters::as::invariant"></a>`as::invariant` << [as::short](#17_packing/1_clusters::as::short), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Assumption (A state of small rank).**
In the setting of [short](#17_packing/1_clusters::as::short), take $k^{-2}\le\delta\le1$, an exact unitary representation $U$ of the ambient group on a finite dimensional space and a state $\rho$ of rank at most $2d$. Assume

$$
 \begin{aligned}
        \|U_x\rho U_x^*-\rho\|_1&\le T^{-1} &&(x\in V_T),\\
        \|(U_x-I)\sqrt\rho\|_2&\ge\delta/3 &&(1\ne x\in V_T).
 \end{aligned}
$$

---

<a id="17_packing/1_clusters::lem::distances"></a>`lem::distances` << [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Trace norm and square roots).**
For two states $A,B$ with midpoint $M$,

$$
 \|\sqrt A-\sqrt B\|_2^2\le\|A-B\|_1\le 2\|\sqrt A-\sqrt B\|_2,\qquad
 \|A-B\|_1^2\le16\left(S(M)-\frac{S(A)+S(B)}2\right).
$$

**Proof.**
Set $D=\sqrt A-\sqrt B$, so $A-B=\sqrt A D+D\sqrt B$. Pair this with $\operatorname{sgn}D$ under the trace. By trace norm duality as in [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement) we obtain

$$
          \|A-B\|_1\ge\operatorname{tr}|D|(\sqrt A+\sqrt B)
                            \ge\operatorname{tr} D^2 .
$$

In an eigenbasis of $D$ the sum of the two nonnegative diagonal entries of the roots dominates the absolute value of their difference. For the reverse estimate use $\|XY\|_1\le\|X\|_2\|Y\|_2$ on the two terms, by testing against contractions and applying Cauchy–Schwarz. Both roots have Hilbert–Schmidt norm one. Now apply [square_roots](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::square_roots) to obtain the entropy inequality. $\blacksquare$

---

<a id="17_packing/1_clusters::lem::invariant_state"></a>`lem::invariant_state` << [as::short](#17_packing/1_clusters::as::short), [as::invariant](#17_packing/1_clusters::as::invariant), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (From small leakage to a common state).**
Under [short](#17_packing/1_clusters::as::short) take $k^{-2}\le\delta\le1$. Let $U$ be a finite dimensional unitary representation, $\Pi$ an orthogonal projection of rank $d$ and $\omega=\Pi\omega\Pi$ a state. Assume

$$
 \begin{aligned}
      \|(I-\Pi)U_x\sqrt\omega\|_2&\le\mathcal R^{-1}
                               &&(x\in V_{\mathcal R}),\\
      \|(U_x-I)\sqrt\omega\|_2&\ge\delta
                               &&(1\ne x\in V_{\mathcal R}).
 \end{aligned}
$$

After adjoining one trivial coordinate to the representation there is a state satisfying [invariant](#17_packing/1_clusters::as::invariant) with the given $d,\delta$.

**Proof.**
Take $\widetilde U=U\oplus1$, $\widetilde\Pi=\Pi\oplus1$ and $\sigma=(\omega\oplus1)/2$. The leakage bound is preserved. For $z=\operatorname{tr}(\omega U_x)$ with $1\ne x\in V_{\mathcal R}$ we have $|z|\le1$ and $2-2\operatorname{Re}z\ge\delta^2$. Therefore

$$
    |\operatorname{tr}(\sigma\widetilde U_x)|^2
       =|(1+z)/2|^2\le(1+\operatorname{Re}z)/2\le1-\delta^2/4 .
$$

Thus $|\operatorname{tr}(\sigma\widetilde U_x)|\le1-\delta^2/8$ by $\sqrt{1-u}\le1-u/2$ for $0\le u\le1$.

Apply [plateau](../14_orders/1_Gaussian.md#14_orders/1_Gaussian::lem::plateau) with state $\sigma$, projection $\widetilde\Pi$ of rank $d+1$, density parameter $d+1$, step radius $T$, number of steps $T^5$, leakage parameter $\mathcal R^{-1}$ and coefficient bound $1-\delta^2/8$. The required radius $(2T^5+1)T$ is less than $\mathcal R$. The resulting state $\rho$ has rank at most $d+1\le2d$ and satisfies

$$
 \begin{aligned}
 \|\sqrt\rho\,\widetilde U_x-\widetilde U_x\sqrt\rho\|_2^2
    &\ll \frac{\log(d+1)}{T^5}+
          \mathcal R^{-1}\log(2(d+1)\mathcal R)=o(T^{-2})
                                      &&(x\in V_T),\\
  |\operatorname{tr}(\rho\widetilde U_x)|
    &\le1-\delta^2/8+4\mathcal R^{-1}
                                      &&(1\ne x\in V_T).
 \end{aligned}
$$

The first estimate gives the trace norm bound by [distances](#17_packing/1_clusters::lem::distances). The squared displacement in the second case is at least $\delta^2/4-8\mathcal R^{-1}\ge\delta^2/9$, proving the claim. $\blacksquare$

---

<a id="17_packing/1_clusters::lem::spectral_blocks"></a>`lem::spectral_blocks` << [as::short](#17_packing/1_clusters::as::short), [as::invariant](#17_packing/1_clusters::as::invariant), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Coarse spectra of a commuting family).**
Assume [invariant](#17_packing/1_clusters::as::invariant). Let $\mathcal A\subseteq V_T$ consist of pairwise commuting elements. There is an orthogonal decomposition of the identity into projections $B_b$, each a sum of joint spectral projections for $(U_a)_{a\in\mathcal A}$. For $p_b=\operatorname{tr}(B_b\rho)>0$ set $\sigma_b=B_b\rho B_b/p_b$. There are projections $Q_b\le B_b$ of ranks $r_b$ and unit phases $\zeta_b(a)$ with

$$
 \begin{gathered}
      \sum_b r_b\le2d,\qquad
      \left\|\rho-\sum_b p_b\sigma_b\right\|_1+
          \sum_b p_b\operatorname{tr}((I-Q_b)\sigma_b)\le m^{-10},\\
      \sum_b p_b\|(U_a-\zeta_b(a)I)\sqrt{\sigma_b}\|_2^2
                            \ll m^{-1}\qquad (a\in\mathcal A).
 \end{gathered}
$$

For zero masses take $Q_b=0$ and arbitrary phases. The weighted sums omit these blocks. For joint spectral labels $\chi$, possibly refined by a larger commuting family, write $P_\chi$ for the projection and $p_\chi=\operatorname{tr}(\rho P_\chi)$. The last sum equals $\sum_\chi p_\chi|\chi(a)-\zeta_{b(\chi)}(a)|^2$, where $b(\chi)$ is the block containing the label.

**Proof.**

1. **Individual spectral cuts.**
   In a common eigenbasis, divide the unit circle into $m$ equal half-open arcs for each $U_a$. Choose the rotation separately for each $a$ so the spectral mass within angular distance $m^{-100}$ of an endpoint is $O(m^{-99})$, by averaging over rotations. With $P_l$ the spectral projections of these arcs for a fixed $a$,

   $$
   \begin{aligned}
         \sum_l\|P_l\sqrt\rho-\sqrt\rho P_l\|_2^2
          &\ll m^{-99}+m^{200}\|U_a\sqrt\rho-\sqrt\rho U_a\|_2^2\\
          &\ll m^{-98}.
   \end{aligned}
   $$

   On the left every squared entry of $\sqrt\rho$ crossing arcs is counted twice. Rows or columns at the excluded endpoints contribute at most a constant times their spectral mass, since row and column squared norms are the diagonal of $\rho$. Other crossing pairs have eigenvalue difference at least a constant times $m^{-100}$. The second bound uses [distances](#17_packing/1_clusters::lem::distances) and [invariant](#17_packing/1_clusters::as::invariant) together with $m^{200}/T=o(m^{-98})$.

2. **Rank after several cuts.**
   Use the law $p_\chi$ and regard each arc index as a random variable. After any $q\le m^4$ choices of these variables let $B_b$ be the projections associated to their joint values. Summing over entries that cross at least one of the chosen cuts gives

   $$
            \sum_b\|B_b\sqrt\rho-\sqrt\rho B_b\|_2^2
                    \ll q m^{-98}\le m^{-94}
   $$

   up to an absolute factor. Put $\mathcal D(F)=\sum_b B_b F B_b$. This map contracts trace norm since it is the average of conjugations by $\sum_b\epsilon_b B_b$ over independent signs. It is an orthogonal projection for the Hilbert–Schmidt norm. The squared distance from $\sqrt\rho$ to $Z=\mathcal D(\sqrt\rho)$ is half the last sum. Thus

   $$
       \|\rho-Z^2\|_1\le2\|\sqrt\rho-Z\|_2\ll m^{-47},
       \qquad
       \|\rho-\mathcal D(\rho)\|_1\le2\|\rho-Z^2\|_1 .
   $$

   The last inequality uses $\mathcal D(Z^2)=Z^2$. As the support of $\rho$ has dimension at most $2d$, the largest $2d$ eigenvalues of $\mathcal D(\rho)$, padded with zeros if needed, carry mass at least $1-O(m^{-47})$. Indeed projecting onto the support of $\rho$ already attains this bound by trace norm duality<sup>[measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement)</sup>, and in an eigenbasis the trace against a projection of rank at most $2d$ is at most the sum of that many leading eigenvalues.

   Choose the leading eigenvectors within the blocks, omitting zero eigenvalues and using all positive ones if fewer. Their block projections $Q_b$ satisfy the first line of the lemma for sufficiently large $k$.

3. **Stopping the cuts.**
   At each stage add an arc variable whose conditional entropy given the selected variables exceeds $m^{-1}$ if any exists. With $q\le m^4$ already selected, the joint entropy is at most

   $$
                 \log(4d)+O(m^{-47} q\log m).
   $$

   To see this, record whether $r_b>0$. At most $2d$ blocks have positive rank, and the other blocks have total mass $O(m^{-47})$ and at most $m^q$ labels. The entropy chain rule would give joint entropy greater than $m^3$ after $m^4$ selections, contradicting the bound since $\log(4d)\le c_0 k$. Thus the process stops sooner.

   For any $a$ predict its arc by a most probable arc given the block. For a probability vector with largest entry $p_*$ its entropy is at least $-\log p_*\ge1-p_*$. Hence the mean error probability is at most $m^{-1}$. Using the midpoint of the predicted arc as the phase gives mean squared error at most $4m^{-1}+\pi^2/m^2$. In the common eigenbasis the squared error within block $b$ is

   $$
       \|(U_a-\zeta_b(a)I)\sqrt{\sigma_b}\|_2^2
          =\sum_{\chi:\ b(\chi)=b}\frac{p_\chi}{p_b}
                           |\chi(a)-\zeta_b(a)|^2 .
   $$

   This proves both the estimate and its expression for refined labels. $\blacksquare$
