---
namespace: 29_selection/7_columns
imports:
  - 6_local.md
  - 1_data.md
  - ../20_rectangles/2_stability.md
  - ../22_caps/4_automorphisms.md
  - ../22_caps/3_pairs.md
  - ../4_sections/1_setup.md
---

# Centralizing a normal abelian subgroup

When a large set of differences centralizes the maximal short abelian subgroup, its actions on finite commutator columns can be restricted to give a group of class at most two. The estimates below use the local scale of [local_scale](6_local.md#29_selection/6_local::def::local_scale).

---

<a id="29_selection/7_columns::prop::central_case"></a>`prop::central_case` << [29_selection/6_local::def::local_scale](6_local.md#29_selection/6_local::def::local_scale), [29_selection/1_data::def::selection_data](1_data.md#29_selection/1_data::def::selection_data), [20_rectangles/2_stability::def::stable](../20_rectangles/2_stability.md#20_rectangles/2_stability::def::stable)

**Proposition (A centralizing set of differences).**
Let $S$ be a local alphabet with the corresponding maximal $A$. If $Y\subseteq S$ is nonempty with $[\partial Y,A]=1$ and $h(Y)\ge C_0 a_0 W$ for a sufficiently large $C_0=C_0(\gamma,C_d)$, there are a symmetric set $1\in S'\subseteq S^4$ and a commuting set $B$ such that

$$
    [B,S']=1,\qquad h(S')\ge h(Y)-C_0 a_0W/2,\qquad
    h(B)\ge a_0,\qquad B\subseteq S^{\lceil\exp(C_1W)\rceil} .
$$

The set $B$ is stable at cost $a_0$ on $U_{P^{10}}$, and $C_1$ depends only on $\gamma,C_d$.

**Proof.**
We use the proof of [central_case](../22_caps/4_automorphisms.md#22_caps/4_automorphisms::prop::central_case), with $W_g=W$, $K=k$, $a=a_0$ and $U_s$ as here. We give the transfer of the intermediate estimates. In particular we need a fixed bound on the total loss in comparison with $h(Y)$.

1. **Commuting sets and pair tests.** For any abelian subgroup and integer $n$ with $\log n=O(W)$, the alternative in [central_series](../22_caps/3_pairs.md#22_caps/3_pairs::lem::central_series) holds. Indeed the absence of its stable set gives a bound $2a_0W$ on the log size at length $n\lceil e^{10W}\rceil$ by [restrict](6_local.md#29_selection/6_local::lem::restrict). Those words are in $U_P$. The proof by doubling the length until a log increase at most $a_0$ therefore works, giving its chain of intersections with centralizers. At a nonfinal step at most $e^{2a_0}$ cosets meet the length $n$ set, and at the final step there are at most $e^{a_0}$ elements.

   Use the tests and potential $\Phi$ of [pairing_data](../22_caps/3_pairs.md#22_caps/3_pairs::def::pairing_data) with a partition from part 2 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools). The proof of [sample_pairs](../22_caps/3_pairs.md#22_caps/3_pairs::lem::sample_pairs) applies with these chains. Indeed the tests $z_j$ lie in $U_{P^{10}}$, the commutators being tested lie in $U_P$, and the discarded matrix entries below $P^{-10}$ have total normalized squared mass at most $dP^{-20}$. The phase errors on an admitted pair are $O(P^{-60})$, smaller than the spacing $2P^{-6}$ between distinct roots with the two allowed orders.

   Thus the phase ratios depend only on the coset. Every nontrivial coset has detecting mass at least $\gamma/4$ by the trace gap.

   The rank inequality of [rank_drop](../22_caps/3_pairs.md#22_caps/3_pairs::lem::rank_drop) and the two marginals bound the mean rank by twice the drop $\Delta$ defined there. The same sampling over at most $e^{2a_0}$ cosets gives $O_\gamma(a_0)$ tests of rank $O_\gamma(\Delta)$ each, sufficient to force all the tests.

   For a symmetric set of log size $b_1$ generating a class at most two group, as used below, the proof of [two_step](../22_caps/3_pairs.md#22_caps/3_pairs::lem::two_step) now gives its stable commuting set and continuing alphabet whenever $b_1$ exceeds a sufficiently large fixed multiple of $a_0W$. More precisely, take the chain in the center with $n=8$. The first outcome supplies the stable set directly. Otherwise recording phase columns on blocks larger than $R_g$ costs $O(kd/R_g)=o(a_0)$ by [prepare](1_data.md#29_selection/1_data::lem::prepare) and the order bound $2n_F^2$ on a block of size $n_F$. Hence the initial potential is at most $\log(2R_g^2)$.

   At each stage the records of the selected columns cost $O_\gamma(a_0\Delta)$. Equal records force all admissible pairings to vanish on the new differences against the old differences, by the test property above. Thus $\Delta$ is bounded by the actual decrease in $\Phi$, and the sums of the costs are $O_\gamma(a_0W)$.

   The final differences commute pairwise. Applying [restrict](6_local.md#29_selection/6_local::lem::restrict) to them loses $o(a_0W)$, leaving log size at least $a_0$. This is the only place in that argument needing a lower bound on $b_1$. The continuing alphabet is either the original one or contained in its square. All alphabets in this application are in $U_P$ and the incoming alphabet is contained in $S^2$. If necessary for its block calculation take base radius two, since $S^2\subseteq U_2$.

2. **Local column groups.** Part 3 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools) gives the class-two group $D_1$ and the set of tests $\mathcal T$ inside $C_H(A)$, of $S$-length at most $p=\exp(O_{\gamma,C_d}(W))$. In [ranges](../22_caps/4_automorphisms.md#22_caps/4_automorphisms::def::ranges) take

   $$
       h_0=\lceil100 W\rceil,\quad
       q=\lceil10^7\gamma^{-2}\log(2d)\rceil,\quad
       r=(h_0+3)q,\quad M=\lceil k^4\rceil .
   $$

   For $i=1,2$ take $T_i=\mathcal T^{S^{ir}}$ and $Z_i=(\partial Y)^{S^{ir}}$. Each $Z_i$ lies in $C_H(A)$ by normality. Use the blocks for $A$ with base radius one. The proof of [column_groups](../22_caps/4_automorphisms.md#22_caps/4_automorphisms::lem::column_groups) applies in both ranges. In detail, choose $L_*=\lceil e^{C_2W}\rceil$ so

   $$
       100(h_0+1)(M+1)+4^{\lceil C_d W\rceil} k^6=o(L_*).
   $$

   Choose $C_A$ so $N_A$ exceeds

   $$
       2^{2h_0+12}\big(p+10r+
                   2\lceil200(k+1)L_*\rceil(2+4r)\big).
   $$

   These choices depend only on $\gamma,C_d$ since $\log k=o(W)$. The tests, their products through the stated lengths and their pairwise commutators therefore have $S$-length at most $N_A=P^{o(1)}$. In particular all these commutators are in $A$ by $Z(D_1)\cap S^{N_A}\subseteq A$.

   The auxiliary products of at most $2n_F^2$ factors for counting columns lie in $U_{P^8}$ since $n_F\le d\le P^3$. Their commutators with the individual tests are products of the individual central commutators because $D_1$ has class at most two. Thus the column bound remains valid.

   The increasing lists $T_i^{Z_i^j}$ give at most $\log_2(2d^2)=O(k)$ strict order increases for each block. The interval through $\lceil200(k+1)L_*\rceil$ therefore provides the required $L_*$ steps of constant order for each individual block. Restriction of columns on those steps is an isomorphism and conjugation of the tests supplies the pairing-preserving automorphisms, with relations through length $L_*$.

   Each action has log order $O(k^2)$ by the order bound for the columns. Thus derived expressions at depth $\lceil C_d W\rceil$ have length $O(4^{\lceil C_dW\rceil}k^2)<L_*$ by [derived_words](../4_sections/1_setup.md#4_sections/1_setup::lem::derived_words) and lift to relations. The images are soluble. Generation of the column groups by conjugates through $M$ steps follows from order doubling, as does the normal generation in the automorphism groups with $M$ steps.

   The range-one action is obtained on a subquotient of the transported range-two action by restricting the pairing to the transported lists through $M+1$ steps and taking the quotient by its radical, exactly as in [column_groups](../22_caps/4_automorphisms.md#22_caps/4_automorphisms::lem::column_groups). Phase transport is covered by part 2 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools).

3. **Eliminating action on the columns.** Use [isotropic](../22_caps/4_automorphisms.md#22_caps/4_automorphisms::lem::isotropic) with the preceding two steps. For clarity, the only initial cost on large blocks is $O(k^2d/R_g)=o(a_0)$ by [prepare](1_data.md#29_selection/1_data::lem::prepare). This makes the actions of the retained differences trivial on these blocks. The remaining single column groups have order at most $2R_g^2$. For a test on two blocks the orders multiply, so the images after one difference have order at most $4R_g^4$. The iterated difference images stabilize within $h_0$ steps.

   More explicitly, for one or two blocks let $\theta$ be the joint column action of $Z_2$ and $\mathcal M$ the group generated by the joint columns of $T_2^{Z_2^M}$. This group is invariant by order doubling. For a subset $Y_j$ of the retained letters let $N_j$ be the normal closure of $\theta(\partial Y_j)$ in $\langle\theta(Z_2)\rangle$. On invariant subgroups write $\mathcal I(N)\mathcal M=\sum_{g\in N}(g-1)\mathcal M$.

   The group tests at stage $j$ are formed from $T_2^{Z_2^M}$ by taking $h_0$ successive differences $t\mapsto[z,t]$ with $z\in(\partial Y_j)^{Z_2^M}$. They have at most $2^{h_0}$ factors and conjugation lengths at most $M+h_0(2M+1)$ in $Z_2$, within step 2. Their joint columns generate $\mathcal M_j=\mathcal I(N_j)^{h_0}\mathcal M$, since the indicated letters generate $N_j$ in the action and $(xy-1)v=(x-1)yv+(y-1)v$.

   Upon restriction to $Y_{j+1}$, we have

   $$
      \mathcal I(N_{j+1})^{2h_0}\mathcal M
          \subseteq\mathcal I(N_{j+1})^{h_0}\mathcal M_j
          \subseteq\mathcal I(N_{j+1})^{h_0}\mathcal M .
   $$

   Both outer terms equal $\mathcal M_{j+1}$ by stabilization.

   Use the centralizer chain of step 1 for $A,n=N_A$. Its first outcome gives the required stable set centralizing $\partial Y$. Otherwise, as in [isotropic](../22_caps/4_automorphisms.md#22_caps/4_automorphisms::lem::isotropic), at each stage $j$ select the tests in step 1 and take the quotient of $\mathcal M_j$ by the radical of the selected pairing, using the ratio for a pair. This is an invariant pairing because the actions preserve the individual pairings. The quotient has log order equal to the rank of the test since the map from the free abelian group on the tests onto $\mathcal M_j$ pulls back the pairing to that test.

   Record the actions on the simple factors of this quotient, using the left differences from one anchor in $Y_j$. The actions are soluble, so the cost per test is $O_\gamma(\Delta)$ by [factors](../22_caps/4_automorphisms.md#22_caps/4_automorphisms::lem::factors) and the rank bound in step 1. Take $Y_{j+1}$ to be a largest common class.

   The short relations now make $\theta(\partial Y_{j+1})$ trivial on these factors, and hence also $N_{j+1}$. There are fewer than $h_0$ factors, so $\mathcal I(N_{j+1})^{h_0}\mathcal M_j=\mathcal M_{j+1}$ lies in the radical of each corresponding pairing on $\mathcal M_j$. Thus the selected tests vanish on the new group tests paired with the old ones. This forces vanishing of all admissible pairings on that rectangle, as in step 1.

   Consequently the same summation of potential drops as in step 1 costs $O_\gamma(a_0W)$, and the last test set commutes pairwise. The resulting stable image under repeated differences is isotropic in each range-two column group. On a single block, $\mathcal M$ is the full range-two group. If the final normal closure had a nontrivial action of order coprime to $\ell$ on an $\ell$-primary component, its difference image would be a nonzero nondegenerate subgroup of the stable image, by the averaging argument of [isotropic](../22_caps/4_automorphisms.md#22_caps/4_automorphisms::lem::isotropic). Thus on each $\ell$-primary part that normal closure acts as an $\ell$-group.

   Let $Y_*$ be the final class. Under transport by $g\in S^r$ the range-one action is induced on the subquotient in step 2 by $\langle\theta(Z_1^g)\rangle$. Intersect this last group with the final normal closure. Its image on the subquotient contains the action of $(\partial Y_*)^{g^{-1}}$. On each $\ell$-primary part this image is a normal $\ell$-subgroup in the range-one action. Their product over $g$ is an $\ell$-group by the product order formula. Thus $Y_*$ has the required range-one property at loss $O_\gamma(a_0W)$, including triviality on large blocks.

4. **Obtaining class two.** Put $B_*=\partial Y_*$. On a small block $h_0$ successive differences of the indicated actions vanish. Indeed, a group of prime power order acting on an abelian group of order a power of the same prime has a series with factors of prime order fixed pointwise, by successively counting orbits on elements killed by the prime. Its length is at most $\log_2(2R_g^2)<h_0$. The assertion also holds on large blocks by triviality.

   We spell out the last argument of [central_case](../22_caps/4_automorphisms.md#22_caps/4_automorphisms::prop::central_case). For $0\le l\le r$, form successive group differences $t\mapsto[x,t]$ starting in $\mathcal T$, with $x\in B_*^{S^l}$. Through depth $h_0$ these tests belong to $D_1$ and are covered by step 2. Membership in $A$ is equivalent to vanishing of the columns on every block. Indeed this vanishing forces commutation with $\mathcal T$, hence with $D_1$ by part 3 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools). The element is then in $Z(D_1)\cap S^{N_A}\subseteq A$. Conversely $A$ centralizes $D_1$.

   If $[B_*,\mathcal T]\not\subseteq A$, the largest depth giving some test outside $A$ is nondecreasing in $l$ and belongs to $\{1,\ldots,h_0-1\}$.

   Choose $l,l+q$ with equal largest depth $i$ by inspecting multiples of $q$ up to $r$. Take such a test $z\notin A$ at $l,i$. Its columns are fixed by $B_*^{S^{l+q}}$, since further differences belong to $A$.

   For every $g\in S^q$, the element $z^g$ is a difference of positive depth from $T_1$, with outer letter in $B_*^{S^{l+q}}$. Its column is orthogonal to that of $z$ by invariance of the pairing. Thus $[z,z^g]=1$ by the phase rules. The conjugation test of part 1 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools) now gives $[z,z^H]=1$. By maximality this puts $z$ in $A$, a contradiction.

   Thus $[B_*,\mathcal T]\subseteq A$. For $t\in\mathcal T$, $x\mapsto[x,t]$ on $\langle B_*\rangle$ is a homomorphism into $A$, since $B_*$ centralizes $A$. Each pairwise commutator in $B_*$ belongs to $C_H(A)\cap C_H(\mathcal T)\cap S^8\subseteq A$ by part 3 of [local_tools](6_local.md#29_selection/6_local::lem::local_tools). So $\langle B_*\rangle$ has class at most two. Apply the class-two argument of step 1 to $B_*\subseteq S^2$, with $h(B_*)\ge h(Y_*)$.

   All costs are bounded by fixed multiples of $a_0W$, with constants independent of the fixed $c$ in $a_0=c b/W$ for sufficiently large $k$. Choose $C_0$ larger than twice the sum of these bounds in units of $a_0W$ and large enough for step 1. The length of the resulting stable set is at most $\exp(O_{\gamma,C_d}(W))$ in $S$. The continuing alphabet lies in $S^4$, proving the proposition. $\blacksquare$
