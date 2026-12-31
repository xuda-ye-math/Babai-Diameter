---
namespace: 17_packing/2_phases
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/4_spectral.md
  - ../3_sections/1_setup.md
  - ../13_charges/1_channels.md
  - 1_clusters.md
---

# Conjugation and central phases on short tables

We use a common state and simultaneous eigenspaces to count two kinds of data. Conjugation on a commuting family can be recorded from weighted Hilbert space points. For an array of central commutators, small spectral blocks give both a rank bound and an approximation of the phases by roots of unity of bounded order. We combine the counts over the full derived series at once. Throughout, $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$.

---

<a id="17_packing/2_phases::as::conjugates"></a>`as::conjugates` << [17_packing/1_clusters::as::short](1_clusters.md#17_packing/1_clusters::as::short), [17_packing/1_clusters::as::invariant](1_clusters.md#17_packing/1_clusters::as::invariant)

**Assumption (Commuting conjugates).**
In the setting of [invariant](1_clusters.md#17_packing/1_clusters::as::invariant), let $1\in\mathcal A=\mathcal A^{-1}\subseteq V_q$ with $q\ge1$, and assume

$$
        N^3(q+2L)<T,\qquad
        \bigcup_{g\in\mathcal H^N}\mathcal A^g
                    \quad\text{is pairwise commuting}.
$$

Use the joint spectral decomposition for the conjugates with $g\in\mathcal H^{N-4}$. Write $P_\chi$ for its projections, with mass $p_\chi=\operatorname{tr}(\rho P_\chi)$. For any product $x$ of elements in this commuting family, $\chi(x)$ denotes the eigenvalue of $U_x$ on $P_\chi$. Set

$$
    \mathcal C_j=\left\{\prod_{i=1}^j a_i^{g_i}:
                    a_i\in\mathcal A,\ g_i\in\mathcal H^j\right\}
                         \qquad(1\le j\le J).
$$

The sets are nested by padding with $1$. Each is in $V_T$ since its elements have radius at most $j(q+4jL)$. Left multiplication by one $a\in\mathcal A$ or conjugation by one $g\in\mathcal H$ sends $\mathcal C_j$ into $\mathcal C_{j+1}$ for $j<J$.

---

<a id="17_packing/2_phases::lem::vectors"></a>`lem::vectors` << [as::conjugates](#17_packing/2_phases::as::conjugates), [17_packing/1_clusters::as::invariant](1_clusters.md#17_packing/1_clusters::as::invariant), [17_packing/1_clusters::as::short](1_clusters.md#17_packing/1_clusters::as::short), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/4_spectral::def::information](../1_foundations/4_spectral.md#1_foundations/4_spectral::def::information)

**Lemma (A finite collection of phase vectors).**
Under [conjugates](#17_packing/2_phases::as::conjugates) there are $1\le j<J$ and a probability law $\mu$ on $\mathcal C_j$ such that the unit vectors

$$
                  u_\chi=(\sqrt{\mu(x)}\chi(x))_{x\in\operatorname{supp}\mu}
$$

have the following properties, allowing the same padding by zeros for every vector. For each $a\in\mathcal A$ and $g\in\mathcal H$ there are unitaries $D_a,F_g$ on this space with

$$
 \begin{aligned}
   \mathbb E_\chi\|D_a u_\chi-\chi(a)u_\chi\|^2&\le m^{-30},\\
   \mathbb E_\chi\|F_g u_\chi-
          (\sqrt{\mu(x)}\chi(x^{g^{-1}}))_{x\in\operatorname{supp}\mu}\|^2
                &\le m^{-30}.
 \end{aligned}
$$

Here $\chi$ has law $p_\chi$.

**Proof.**

1. **Small entropy increment.**
   In the Hilbert space of matrices put $v_x=U_x\sqrt\rho$, a unit vector. For each $j$ maximize the entropy of the state

   $$
                  \Omega=\sum_x\mu(x)v_xv_x^*
   $$

   over probability laws on $\mathcal C_j$ supported on at most $2^j$ elements. The summands use outer products in the matrix space. The maximum $s_j$ exists by compactness of a finite union of simplices and continuity of entropy. These maxima are nondecreasing.

   Let $P$ project onto the support of $\rho$. We have $v_x=v_xP$ and

   $$
       \|(I-P)v_x\|_2^2
         =\operatorname{tr}((I-P)(U_x\rho U_x^*-\rho))\le T^{-1}
   $$

   by [invariant](1_clusters.md#17_packing/1_clusters::as::invariant) and trace norm duality<sup>[measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement)</sup>. Hence $\Omega$ gives mass at least $1-T^{-1}$ to the subspace of matrices $PAP$ of dimension at most $(2d)^2$. Thus the largest $(2d)^2$ eigenvalues, or all if fewer, carry at least that much mass. This follows by writing the trace against the subspace projection in an eigenbasis. Since the rank of $\Omega$ is at most $2^j$, separating these two parts of the spectrum gives

   $$
                    s_j\le\log2 +2\log(2d)+T^{-1}j\log2=O(k).
   $$

   Fix $j<J$ with $s_{j+1}-s_j\ll k/J$ and a maximizing $\mu$.

2. **Changing all vectors at once.**
   Form $\Omega'$ by replacing all $v_x$ by $v_{ax}$, or all by $v_{x^{g^{-1}}}$, with the same weights. The first replacement acts unitarily by left multiplication. For the second,

   $$
        \|v_{x^{g^{-1}}}-U_g^*v_xU_g\|_2
          =\|U_g\sqrt\rho-\sqrt\rho U_g\|_2\le T^{-1/2}
   $$

   by [distances](1_clusters.md#17_packing/1_clusters::lem::distances) and [invariant](1_clusters.md#17_packing/1_clusters::as::invariant). The corresponding state is within trace norm $2T^{-1/2}$ of a unitary image of $\Omega$ by the pure state estimate in [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement). The two states being compared have combined support dimension at most $2^{j+1}$ and operator norm at most one. Consequently [continuity](../13_charges/1_channels.md#13_charges/1_channels::lem::continuity) gives

   $$
             |S(\Omega')-s_j|\ll T^{-1/2}(J+\log T)=o(J^{-1}).
   $$

   By the sets in [conjugates](#17_packing/2_phases::as::conjugates), $(\Omega+\Omega')/2$ is admissible at the next index, including the support bound $2^{j+1}$. Hence [distances](1_clusters.md#17_packing/1_clusters::lem::distances) gives

   $$
        \|\Omega-\Omega'\|_1\ll\sqrt{k/J}\le m^{-40}
   $$

   for sufficiently large $k$, absorbing the implied constant.

3. **Reading the rows.**
   The matrices $P_\chi\sqrt\rho$ are pairwise orthogonal with squared norms $p_\chi$. Thus all vectors used in $\Omega,\Omega'$ can simultaneously be written isometrically as $(\sqrt{p_\chi}\chi(x))_\chi$ with the corresponding arguments $x$. Use these coordinates, omitting zero masses. Form a matrix $A$ with columns $\sqrt{\mu(x)}v_x$ and $A'$ with the changed columns. Pad to square matrices of the same size with zero rows or columns as needed, also padding the states by zeros. By singular value decomposition,

   $$
               A=\sqrt\Omega\, Q,\qquad A'=\sqrt{\Omega'}\, Q'
   $$

   with $Q,Q'$ unitary, since $AA^*=\Omega$ and $A'(A')^*=\Omega'$. Thus

   $$
          \|A Q^*Q'-A'\|_2^2
               =\|\sqrt\Omega-\sqrt{\Omega'}\|_2^2\le m^{-40}
   $$

   by [distances](1_clusters.md#17_packing/1_clusters::lem::distances). The row indexed by $\chi$ in $A$ is $\sqrt{p_\chi}\,u_\chi^{\mathsf T}$. Transposing the right factor $Q^*Q'$ gives a unitary acting on the column vectors $u_\chi$. The corresponding row of $A'$ gives the desired target in each case, since $\chi(ax)=\chi(a)\chi(x)$. Summing the squared row errors proves the lemma. $\blacksquare$

---

<a id="17_packing/2_phases::lem::conjugation"></a>`lem::conjugation` << [as::conjugates](#17_packing/2_phases::as::conjugates), [17_packing/1_clusters::as::short](1_clusters.md#17_packing/1_clusters::as::short), [17_packing/1_clusters::as::invariant](1_clusters.md#17_packing/1_clusters::as::invariant)

**Lemma (Counting simultaneous conjugates).**
Under [conjugates](#17_packing/2_phases::as::conjugates) the number of distinct lists

$$
                 (a^g)_{a\in\mathcal A}\qquad(g\in\Gamma\cap V_2)
$$

is at most $\exp(O(d))$, with a constant depending only on $c_0$.

**Proof.**

1. **At most $2d$ points.**
   Take $j,\mu,u_\chi,D_a,F_g$ from [vectors](#17_packing/2_phases::lem::vectors). Apply [spectral_blocks](1_clusters.md#17_packing/1_clusters::lem::spectral_blocks) to the commuting family $\mathcal C_j$, retaining the refined spectral labels in [conjugates](#17_packing/2_phases::as::conjugates). For each block of positive mass and rank choose one vector $u_\chi$ in it as representative. Map all positive-mass labels in rank-zero blocks to an arbitrary one of these representatives, which exist by the mass bound. The representatives $w_i$ and map $\chi\mapsto\tau(\chi)$ can be chosen so that

   $$
                    \mathbb E_\chi\|u_\chi-w_{\tau(\chi)}\|^2\ll m^{-1}.
   $$

   Indeed choose the representative in each positive-rank block by its conditional law. For two independent labels in a common block bound the squared difference at $x$ by twice each squared deviation from $\zeta_b(x)$, added together. Sum with the block weights, then average over $\mu(x)$. The bound of [spectral_blocks](1_clusters.md#17_packing/1_clusters::lem::spectral_blocks) applies to every $x$, and the rank-zero mass contributes at most $4m^{-10}$. Fix choices achieving this average bound. Give the indices the probabilities induced by $\tau$.

2. **Coupling three indices.**
   For $g\in\mathcal H$ use the relation

   $$
                      (i,l)\in R_g
                  \quad\text{if}\quad \|F_g w_i-w_l\|\le m^{-1/4}.
   $$

   Unitarity gives distortion at most $2m^{-1/4}\le L^{-1}$. To check the coupling condition of [relations](1_clusters.md#17_packing/1_clusters::as::relations) for $g,h,hg\in\mathcal H$, measure simultaneously on $\rho$ the three projection families

   $$
           P_\chi,\qquad U_g^*P_\psi U_g,\qquad
                            U_{hg}^*P_\xi U_{hg}.
   $$

   They commute because each consists of joint spectral projections for operators from the larger commuting family in [conjugates](#17_packing/2_phases::as::conjugates). Conjugating back adds at most two factors of $\mathcal H$ to the $N-4$ allowed in the initial spectral decomposition. Hence the probability of a triple is

   $$
          \operatorname{tr}(\rho P_\chi U_g^*P_\psi U_g U_{hg}^*P_\xi U_{hg}).
   $$

   Its first marginal is $p_\chi$. The other two marginals differ from the same law by total variation at most $1/T$, using [invariant](1_clusters.md#17_packing/1_clusters::as::invariant) and [measurement](../1_foundations/4_spectral.md#1_foundations/4_spectral::lem::measurement).

   Correct each of the last two labels to this law by a coupling changing it with probability at most $1/T$. Such a coupling keeps the minimum of the two masses at each label and matches the remaining masses arbitrarily. Use the associated conditional distributions given the measured labels, so both corrections succeed without change except on an event of probability at most $2/T$.

   On the unchanged triples of positive probability we have, for $x\in\mathcal C_j\cup\mathcal A$,

   $$
             \psi(x)=\chi(x^{g^{-1}}),\qquad
             \xi(x)=\psi(x^{h^{-1}})=\chi(x^{(hg)^{-1}}).
   $$

   In fact a vector in the joint range becomes a vector of label $\psi$ after $U_g$ and of label $\xi$ after $U_{hg}$. Use $U_xU_g=U_g U_{x^{g^{-1}}}$ and the corresponding identities for $h,hg$. The conjugated elements have defined eigenvalues on the initial labels since $j+2\le N-4$.

   Thus on the unchanged triples $u_\psi$ is exactly the target vector for $F_g u_\chi$ in [vectors](#17_packing/2_phases::lem::vectors), and the same holds on the other two legs. The corrected marginals are all the prescribed law, so the squared errors for each leg from [vectors](#17_packing/2_phases::lem::vectors) and step 1 have expectation $O(m^{-1})$ when restricted to unchanged triples. Markov's inequality and a union bound give failure probability $O(m^{-1/2})+2/T<L^{-1}$ for the three relations on the representative indices. This also gives the single-pair couplings, by setting $h=1$.

3. **Tests and phases.**
   By [short](1_clusters.md#17_packing/1_clusters::as::short) choose $a_1,\ldots,a_l\in\mathcal A$, $l\le M_0$, testing centralization of the whole family on $V_4$. If no tests are needed every $g\in\Gamma\cap V_2$ centralizes the family and the claim follows. For each such $g$ use the preceding coupling for $g^{-1}$ to select, for every possible source label $\chi$ except a set of mass $o(k^{-30})$, a label $\psi$ with

   $$
   \begin{gathered}
          (\tau(\chi),\tau(\psi))\in R_{g^{-1}},\qquad
          \psi(a_i)=\chi(a_i^g),\\
          \|D_{a_i} w_{\tau(\psi)}-\psi(a_i)w_{\tau(\psi)}\|
                      \le k^{-30} \qquad (1\le i\le l).
   \end{gathered}
   $$

   Indeed step 2 supplies the first line except on the relation or correction failures. The mean squared residual for each test in the second line is $O(m^{-1})$ by [vectors](#17_packing/2_phases::lem::vectors) and step 1 applied to the corrected output law. The sum of failure probabilities is $O(m^{-1/2}+1/T+k^{61}/m)=o(k^{-30})$. The source mass admitting no such output is at most this sum.

   Use [clusters](1_clusters.md#17_packing/1_clusters::prop::clusters) with $2d$ as its index bound. Its growth assumptions follow from [short](1_clusters.md#17_packing/1_clusters::as::short). Record the resulting class of $g^{-1}$. For each high class of indices select one of the outputs just obtained from a source there, if any. Record its $l$ phases $\psi(a_i)$ in arcs of diameter at most $k^{-20}$, using $O(k^{20})$ arcs per coordinate, or record absence. The log number of choices beyond the class of $g^{-1}$ is

   $$
                   O\left(\frac d{k^4}(1+l\log k)\right)=O(d).
   $$

4. **Equality from the record.**
   For unit vectors $w,w'$ with residuals at most $k^{-30}$ for the same unitary at phases $z,z'$, we have $|z-z'|\le2\|w-w'\|+2k^{-30}$ by subtraction. Consider $g,h$ with identical records. On the light set the selected representative outputs for the same input are within $k^{-30}$ by [clusters](1_clusters.md#17_packing/1_clusters::prop::clusters), outside its pairwise exception. Within each high class, for any fixed $g$ the selected outputs are within $k^{-30}+L^{-1}$ of each other by distortion. Comparing first to the chosen output within that class for each of $g,h$, then using the recorded arcs, gives phase differences $O(k^{-20})$.

   The mass discarded in [clusters](1_clusters.md#17_packing/1_clusters::prop::clusters), its light exception, and the two sets of failures in step 3 together have mass $O(k^{-30})$. For each $i$ we conclude

   $$
   \begin{aligned}
      \|(U_{(a_i^g)^{-1}a_i^h}-I)\sqrt\rho\|_2^2
        &=\mathbb E_\chi|\chi(a_i^g)-\chi(a_i^h)|^2\\
        &\ll k^{-30}+k^{-40}<\delta^2/9
   \end{aligned}
   $$

   for sufficiently large $k$. Both arguments act diagonally on the chosen spectral spaces and their left difference has radius at most $2q+8<T$. Therefore [invariant](1_clusters.md#17_packing/1_clusters::as::invariant) implies $a_i^g=a_i^h$. Now $h^{-1}g\in V_4$ centralizes the tests, hence all of $\mathcal A$. The total number of records is at most $\exp(O(d))$, giving the stated bound. $\blacksquare$

---

<a id="17_packing/2_phases::def::arrays"></a>`def::arrays` << [17_packing/1_clusters::as::short](1_clusters.md#17_packing/1_clusters::as::short)

**Definition (Arrays of central commutators).**
Use the parameters of [short](1_clusters.md#17_packing/1_clusters::as::short). Take a nonempty $Y\subseteq V_u$, $1\le u\le T^{1/5}$, and tests $x_i,z_j\in V_u$, at most $M_0$ of each kind. Take a commuting family $\mathcal Z\subseteq V_T$. All elements of $Y$ and all tests centralize $\mathcal Z$. Use one of the following arrays for $y\in Y$, requiring every entry to be in $\mathcal Z$,

$$
            A(y)=([y,x_i])_i
               \qquad\text{or}\qquad
            A(y)=([x_i^y,z_j])_{i,j}.
$$

In the vector case only the tests $x_i$ are used. An array with no entries has a single possible value.

---

<a id="17_packing/2_phases::lem::near_vectors"></a>`lem::near_vectors` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Separated approximate eigenvectors).**
Let $1\le r\le k^4$ and let $Q$ be an orthogonal projection of rank $r$. Consider an indexed family of unit vectors $w$ in the Hilbert space of matrices satisfying $\|w-QwQ\|_2\le k^{-70}$. Suppose that for every pair of distinct indices there is a unitary on the matrix space under which both are approximate eigenvectors with residual norms at most $k^{-70}$ and unit eigenvalue parameters at distance at least $k^{-30}$. The unitary may depend on the pair. For sufficiently large $k$ there are at most $r^2$ members.

**Proof.**
If $w,w'$ have parameters $z,z'$ for the chosen unitary, invariance of the inner product gives

$$
         |1-\bar z z'|\,|\langle w,w'\rangle|\le2k^{-70}.
$$

Thus the absolute inner products are at most $2k^{-40}$. If there were $r^2+1$ members, compress them to $Q$ on both sides. In their Gram matrix the diagonal entries are at least $(1-k^{-70})^2$ and the off-diagonal moduli are at most $2k^{-40}+2k^{-70}$. As $r^2\le k^8$, the matrix is strictly diagonally dominant, hence nonsingular by testing a kernel vector at a largest coordinate. The compressed space has dimension $r^2$, a contradiction. $\blacksquare$

---

<a id="17_packing/2_phases::lem::phase_rank"></a>`lem::phase_rank` << [def::arrays](#17_packing/2_phases::def::arrays), [17_packing/1_clusters::as::short](1_clusters.md#17_packing/1_clusters::as::short), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Lemma (Counting phase arrays in one block).**
Consider the data of [arrays](#17_packing/2_phases::def::arrays) with an exact unitary representation $U$. Let $S$ be a positive semidefinite matrix with $\|S\|_2=1$ and $Q$ an orthogonal projection of rank $r\ge1$. For each $a\in\mathcal Z$ let $\zeta(a)$ be a unit phase. Suppose for every $y\in Y$,

$$
 \begin{gathered}
       \|(I-Q)S\|_2\le k^{-100},\qquad
       \|U_b S-S U_b\|_2\le k^{-100}
                        \quad(b=y\ \text{or any test}),\\
       \|(U_a-\zeta(a)I)S\|_2\le k^{-100}
                         \quad(a\ \text{an entry of }A(y)).
 \end{gathered}
$$

The phase arrays obtained by applying $\zeta$ entrywise can be partitioned into $\exp(O(r))$ classes of diameter at most $k^{-10}$ in the maximum coordinate distance.

**Proof.**
If $r>k^4$, record every phase in arcs of diameter $k^{-20}$. There are $O(k^2)$ entries and the log cost $O(k^2\log k)$ is $O(r)$. Assume $r\le k^4$ and the array is nonempty.

1. **Vectors of phases.**
   For a group element $b$ set $w_b=U_b S$. If $b$ is a product of $l$ factors among tests and members of $Y$ and their inverses, then

   $$
         \|U_b S-S U_b\|_2\le l k^{-100},\qquad
         \|w_b-Q w_b Q\|_2\le(l+2) k^{-100}.
   $$

   The first follows by expanding the product and using unitarity. In the second estimate the right tail has norm $\|S(I-Q)\|_2=\|(I-Q)S\|_2$. For the left tail commute $S$ to the left first.

   For the vector $A(y)$ take a maximal set of phase vectors at pairwise distance at least $k^{-30}$ and one $y$ for each. Under conjugation by $U_{x_i}$ the vector $w_y$ has approximate eigenvalue $\overline{\zeta([y,x_i])}$ with residual at most $2k^{-100}$. Indeed, commute $S$ past $U_{x_i}^*$ and use

   $$
               x_i y x_i^{-1}=[y,x_i]^{-1}y=y[y,x_i]^{-1}.
   $$

   For an inverse unitary the residual at the conjugate phase has the same norm. Each pair is distinguished by one coordinate, so [near_vectors](#17_packing/2_phases::lem::near_vectors) gives at most $r^2$ choices. Assigning every vector to a nearest one gives diameter at most $2k^{-30}$. This settles the vector case.

2. **Rows and columns of a matrix.**
   Write $c_{ij}(y)=\zeta([x_i^y,z_j])$. Choose an inclusion-maximal row set $I_0$ such that the functions

   $$
           (j,y)\longmapsto\prod_{i\in F}c_{ij}(y),
                       \qquad F\subseteq I_0 ,
   $$

   indexed by different subsets are pairwise at distance at least $k^{-30}$ in the supremum norm. The empty product is one. We prove $2^{|I_0|}\le r^2$. In fixed index order let $x_F=\prod_{i\in F}x_i$ and take $w_{x_F}$. For each $j,y$,

   $$
          [x_i,z_j^{y^{-1}}]=[x_i^y,z_j]^{y^{-1}}=[x_i^y,z_j].
   $$

   The last equality uses centralization by $y$. These commutators commute with all factors. Thus $[x_F,z_j^{y^{-1}}]$ is their product, by moving $z_j^{y^{-1}}$ successively through the factors.

   Under conjugation by $U_{z_j^{y^{-1}}}$ the vector $w_{x_F}$ has approximate eigenvalue $\prod_{i\in F}\overline{c_{ij}(y)}$. The residual is at most $(3+|F|)k^{-100}$, from commuting $S$ past a three-letter word and replacing the inverse commutator factors on $S$ successively by their phases. Indeed, replacing the factors from right to left for unitaries $V_u$ and phases $\alpha_u$ gives

   $$
       \left\|\left(V_1\cdots V_l-\alpha_1\cdots\alpha_l I\right)S\right\|_2
          \le\sum_{u=1}^l\|(V_u-\alpha_u I)S\|_2 .
   $$

   Since $|F|\le M_0\le c_0k$, the compression error and residual are below $k^{-70}$. Applying [near_vectors](#17_packing/2_phases::lem::near_vectors) proves the row bound.

   Choose a column set $J_0$ maximal for the corresponding products of columns as functions of $(i,y)$. For a subset $F$ of these columns use $z_F=\prod_{j\in F}z_j$ and $w_{z_F}$. Conjugating $z_F$ by $x_i^y$ gives $\left(\prod_{j\in F}[x_i^y,z_j]\right)z_F$. The resulting approximate eigenvalue is $\prod_{j\in F}c_{ij}(y)$, with the same bound $(3+|F|)k^{-100}$ by expanding the product and the three-letter conjugating word. Hence $2^{|J_0|}\le r^2$ as well.

   By maximality, on adding any unchosen row two different subset products have distance less than $k^{-30}$. Exactly one product must use the new row, since a common new factor could be cancelled. Thus the new row, as a function of $(j,y)$, is within $k^{-30}$ of a product of the chosen rows with fixed exponents in $\{-1,0,1\}$. The same conclusion holds for columns as functions of $(i,y)$, with exponents independent of both variables.

   It follows that if two arrays agree within $k^{-30}$ on $I_0\times J_0$, then on any chosen row they differ by at most $(2+|J_0|)k^{-30}$ using the column expressions. On the entire matrix they differ by at most $(2+|I_0|)(2+|J_0|)k^{-30}<k^{-10}$. These bounds use the sum of the errors for products of unit numbers and include empty selected sets.

3. **Rounding to roots of unity.**
   We show that the selected entries can be recorded at a cost depending only on $r$. The largest $r$ eigenvalues of $S$ have sum of squares at least $1-k^{-200}$ since $\operatorname{tr}(QS^2)\ge1-k^{-200}$. There are at most $64r$ eigenvalues at least $1/(8\sqrt r)$. In the interval $[1/(4\sqrt r),1/(2\sqrt r)]$ choose a threshold of distance at least $c r^{-3/2}$ from every eigenvalue, with $c>0$ an absolute constant. Indeed the total lengths excluded by the $64r$ intervals are at most $128c/\sqrt r$, and smaller eigenvalues are already far enough away.

   Let $E$ project above the threshold, with rank $a$. We have $1\le a\le16r$ by the first $r$ eigenvalues and $\operatorname{tr}(S^2)=1$. This projection is common to all arrays. For the unitary $V$ of any test or member of $Y$, entrywise comparison across the cut in an eigenbasis of $S$ gives

   $$
           \|VE-EV\|_2\ll r^{3/2}\|VS-SV\|_2
                          \le r^{3/2} k^{-100}
   $$

   up to an absolute constant. The same holds for the adjoint. In particular $EVE$ on the range of $E$ has a unitary polar factor at operator distance $O(r^{3/2} k^{-100})$. Indeed its singular values $s$ satisfy $1-s^2\le\|(I-E)VE\|^2$. Use the inverse polar factor for inverse letters. Each such unitary, viewed as an operator from the range of $E$ into the full space, differs from the corresponding restriction by $O(r^{3/2} k^{-100})$ in operator norm, including leakage.

   For an array entry $b$ the bound on $(U_b-\zeta(b)I)S$ gives $\|(U_b-\zeta(b)I)E\|_2\le4\sqrt r\, k^{-100}$. Substitute the compressed unitaries in the commutator word for $b$, expanding $x_i^y$ if used. There are at most eight letters. Replacing them from right to left costs $O(r^{3/2} k^{-100})$ in operator norm since the replaced suffix preserves the range of $E$. We obtain a unitary of determinant one on that range at distance $O(r^{3/2} k^{-100})$ from $\zeta(b)I$. Its $a$ eigenvalues each have this error from the phase. Multiplying gives

   $$
                       |1-\zeta(b)^a|\ll r^{5/2} k^{-100}.
   $$

   The angular distance of $\zeta(b)$ to a nearest $a$-th root of unity is at most $\pi|1-\zeta(b)^a|/(2a)$, by taking the principal argument of $\zeta(b)^a$. This is less than $k^{-40}$ for large $k$. Record one such root per selected entry. Equal records give errors below $k^{-30}$ on the selected entries and thus below $k^{-10}$ everywhere by step 2. The log number of records is at most $|I_0||J_0|\log(16r)=O(\log^3(2r))=O(r)$. $\blacksquare$

---

<a id="17_packing/2_phases::lem::commutators"></a>`lem::commutators` << [def::arrays](#17_packing/2_phases::def::arrays), [17_packing/1_clusters::as::invariant](1_clusters.md#17_packing/1_clusters::as::invariant), [17_packing/1_clusters::as::short](1_clusters.md#17_packing/1_clusters::as::short)

**Lemma (Counting arrays of central commutators).**
Assume [invariant](1_clusters.md#17_packing/1_clusters::as::invariant) and the hypotheses of [arrays](#17_packing/2_phases::def::arrays). The number of distinct group-valued arrays $A(y)$ is at most $\exp(O(d))$.

**Proof.**
Apply [spectral_blocks](1_clusters.md#17_packing/1_clusters::lem::spectral_blocks) to $\mathcal Z$. Each $U_x$ with $x\in C(\mathcal Z)$ preserves the $B_b$ since these come from the joint spectrum of $\mathcal Z$. Write $S_b=\sqrt{\sigma_b}$. For $x\in C(\mathcal Z)\cap V_T$, the square root estimate of [distances](1_clusters.md#17_packing/1_clusters::lem::distances) gives

$$
 \begin{aligned}
     \sum_b p_b\|U_x S_b-S_b U_x\|_2^2
       &\le\sum_b p_b\|U_x\sigma_b U_x^*-\sigma_b\|_1\\
       &=\left\|\sum_b B_b(U_x\rho U_x^*-\rho)B_b\right\|_1
          \le T^{-1}.
 \end{aligned}
$$

The equality uses the direct sum and the last step uses trace norm contraction by block diagonalization as in [spectral_blocks](1_clusters.md#17_packing/1_clusters::lem::spectral_blocks), then [invariant](1_clusters.md#17_packing/1_clusters::as::invariant).

For each $y$, call a block of positive mass good if $r_b>0$ and all the bounds of [phase_rank](#17_packing/2_phases::lem::phase_rank) hold there for this $y$, using $S_b,Q_b$ and phases $\zeta_b$. The total mass of other blocks is $o(k^{-40})$. Indeed zero-rank blocks have mass at most $m^{-10}$, and Markov's inequality for the squared errors bounds the remaining bad mass by

$$
    O\left(k^{200}\left(m^{-10}+(1+2M_0)T^{-1}
                           +(M_0+M_0^2)m^{-1}\right)\right)
                               =o(k^{-40})
$$

using [short](1_clusters.md#17_packing/1_clusters::as::short), the preceding estimate and the two bounds in [spectral_blocks](1_clusters.md#17_packing/1_clusters::lem::spectral_blocks).

For each positive-mass, positive-rank block record whether it is good. On a good block use the class of [phase_rank](#17_packing/2_phases::lem::phase_rank) for the subfamily of all $y$ for which it is good, omitting the phase record if that subfamily is empty. There are at most $2d$ such blocks and $\sum_b r_b\le2d$, so these records have log count $O(d)$.

For $y,y'$ with the same records take corresponding array entries $a,a'$. Since both preserve every block we have

$$
 \begin{aligned}
   \|(U_a-U_{a'})\sqrt\rho\|_2^2
     &=\sum_b p_b\|(U_a-U_{a'})S_b\|_2^2\\
     &\le (2k^{-100}+k^{-10})^2+4o(k^{-40}) < \delta^2/9 .
 \end{aligned}
$$

Here the first equality follows by tracing the block diagonal operator $(U_a-U_{a'})^*(U_a-U_{a'})$ against $\rho$. The elements $a,a'$ are words of length at most eight in $V_u$, so $a^{-1}a'\in V_{16u}\subseteq V_T$. By [invariant](1_clusters.md#17_packing/1_clusters::as::invariant) this forces $a=a'$. The same holds at every entry. $\blacksquare$

---

<a id="17_packing/2_phases::lem::layers"></a>`lem::layers` << [17_packing/1_clusters::as::short](1_clusters.md#17_packing/1_clusters::as::short), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls)

**Lemma (Simultaneous tests for the derived series).**
Under [short](1_clusters.md#17_packing/1_clusters::as::short), suppose $t\ge1$. There are nested symmetric sets containing $1$,

$$
         B_0\subseteq B_1\subseteq\cdots\subseteq B_{16}
                              \subseteq\Gamma\cap V_{r_0},
$$

with the following properties. For $0\le l<16$ and $g\in\Gamma\cap V_{v/2}$, $B_l^g\subseteq B_{l+1}$. Every commutator of two members of $B_{16}$ is central in $\langle B_{16}\rangle$. Moreover $\Gamma\cap V_2\cap C(B_0)$ is pairwise commuting.

**Proof.**

1. **Choosing short leaves.**
   Set $\mathcal T_0(A)=A$ and define $\mathcal T_{j+1}(A)$ to be the set of single commutators of pairs in $\mathcal T_j(A)$. On symmetric sets containing $1$ the resulting sets also have these properties, since $[x,y]^{-1}=[y,x]$. If $A\subseteq\Gamma\cap V_b$, then $\mathcal T_j(A)\subseteq\Gamma^{(j)}\cap V_{4^j b}$ by the commutator formula and [balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls).

   For $i=0,\ldots,t-1$, in that order, define a subgroup $H_i$, sets $E_i(b)$ and then a radius $a_i$ using

   $$
          H_i=\Gamma\cap\bigcap_{j<i} C(E_j(a_j)),\qquad
          E_i(b)=\mathcal T_{t-1-i}(H_i\cap V_b).
   $$

   Give the successive $i$ disjoint intervals of length $1000(M_0+1)v$ in $[2,s_0]$ in decreasing order, possible by [short](1_clusters.md#17_packing/1_clusters::as::short). In the interval assigned to $i$, choose $[a_i,a_i+100v]$ such that

   <a id="17_packing/2_phases::eq::stable_tests"></a>`eq::stable_tests (?)`
   $$
       \Gamma\cap V_{s_0}\cap C(E_i(a_i))
            =\Gamma\cap V_{s_0}\cap C(E_i(a_i+100v)).
   $$

   The assigned interval contains $M_0+1$ disjoint candidate intervals of length $100v$. For every failed interval $[a,a+100v]$ choose a candidate in $\Gamma\cap V_{s_0}$ centralizing $E_i(a)$ and a test in $E_i(a+100v)$ failing to commute with it. Since $E_i(b)$ grows with $b$, all tests selected at earlier intervals in order of increasing radius commute with this candidate. Thus failure on all the intervals would give more than $M_0$ strict decreases. The tests lie in $V_{4^t s_0}=V_{r_0}$ and the candidates in $V_{s_0}$, so [short](1_clusters.md#17_packing/1_clusters::as::short) rules this out.

2. **Conjugation.**
   For $b\le s_0$ and $g\in\Gamma\cap V_{v/2}$ we have

   $$
             (H_i\cap V_b)^g\subseteq H_i\cap V_{b+v},\qquad
                         E_i(b)^g\subseteq E_i(b+v).
   $$

   Prove this in increasing order of $i$. For $i=0$ the first inclusion uses $H_0=\Gamma$. In general $x\in H_i\cap V_b$ centralizes each $E_j(a_j)$ for $j<i$, and hence $E_j(a_j+100v)$ by [stable_tests](#17_packing/2_phases::eq::stable_tests) applied to this short leaf. By induction $E_j(a_j)^{g^{-1}}\subseteq E_j(a_j+v)$. Thus $x^g$ centralizes every $E_j(a_j)$ for $j<i$ and its radius is at most $b+v$. This proves the first inclusion. Conjugating each leaf of a commutator tree proves the second. Only the leaves need to be in $V_{s_0}$ for [stable_tests](#17_packing/2_phases::eq::stable_tests).

3. **Assembling the sets.**
   Take $B_l=\bigcup_{0\le i<t} E_i(a_i+lv)$ for $0\le l\le16$. Step 2 gives the stated conjugation property. In $B_{16}$ the leaves of any later layer $i$ centralize the values in each earlier layer $j$, by the definition of $H_i$ and [stable_tests](#17_packing/2_phases::eq::stable_tests). Hence values from different layers commute.

   Within layer zero the values belong to $\Gamma^{(t-1)}$, an abelian group. Within layer $i\ge1$ a commutator of two values belongs to $E_{i-1}(a_{i-1})$, since its tree has height one greater, $H_i\le H_{i-1}$ and $a_i+16v\le a_{i-1}$ by the interval order. As a value in an earlier layer it centralizes layer $i$. As a commutator of layer $i$ it centralizes every other layer. This proves centrality.

   Finally any $x\in\Gamma\cap V_2\cap C(B_0)$ belongs to $H_{t-1}\cap V_{a_{t-1}}=E_{t-1}(a_{t-1})\subseteq B_0$. Since all such $x$ centralize $B_0$, they commute pairwise. $\blacksquare$

---

<a id="17_packing/2_phases::prop::packing"></a>`prop::packing` << [17_packing/1_clusters::as::short](1_clusters.md#17_packing/1_clusters::as::short), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [1_foundations/1_notation::def::coefficient](../1_foundations/1_notation.md#1_foundations/1_notation::def::coefficient), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [3_sections/1_setup::def::section](../3_sections/1_setup.md#3_sections/1_setup::def::section)

**Proposition (Packing a short soluble table).**
Assume [short](1_clusters.md#17_packing/1_clusters::as::short). Let $E\subseteq V_1$ be nonempty with $\Gamma=\langle E^{-1}E\rangle$. Suppose that in an exact finite dimensional unitary representation $U$ there are an orthogonal projection $\Pi$ of rank $d$, a state $\omega=\Pi\omega\Pi$ and $k^{-2}\le\delta\le1$ such that

$$
 \begin{aligned}
     \|(I-\Pi)U_g\sqrt\omega\|_2&\le\mathcal R^{-1}
                              &&(g\in V_{\mathcal R}),\\
     \|(U_g-I)\sqrt\omega\|_2&\ge\delta
                              &&(1\ne g\in V_{\mathcal R}).
 \end{aligned}
$$

For all sufficiently large $k$,

$$
                     h(E)\ll_{c_0} d(1+\log(1/\delta)).
$$

**Proof.**
If $t=0$, every left difference is $1$, so $|E|=1$. Otherwise use [invariant_state](1_clusters.md#17_packing/1_clusters::lem::invariant_state) and henceforth write $U$ for the enlarged representation with the state $\rho$ of [invariant](1_clusters.md#17_packing/1_clusters::as::invariant). Fix the sets of [layers](#17_packing/2_phases::lem::layers) for the original $\Gamma$.

At the start and after each selection of a largest class, multiply the current set on the left by the inverse of one of its members. Call the resulting table $Y$. It always consists of a subset of $E$ translated by the inverse of one of the members of that subset. Indeed, a further translation by $(a^{-1}b)^{-1}$ replaces $a^{-1}e$ by $b^{-1}e$. Hence

$$
                       Y\subseteq\Gamma\cap V_2,\qquad
                       Y^{-1}Y\subseteq E^{-1}E\subseteq V_2 .
$$

All log size losses at a selection are at most the log number of classes.

1. **Centralizing the commutators.**
   Let $\mathcal Z$ consist of all single commutators of pairs in $B_8$, their inverses and $1$. They have radius at most $4r_0$. An element of $\mathcal H^N$ has radius at most $2NL<v/2$. Its conjugates of elements of $\mathcal Z$ are commutators of pairs in $B_9$ or their inverses, or $1$. They all lie in the center of $\langle B_{16}\rangle$.

   Thus [conjugates](#17_packing/2_phases::as::conjugates) holds with $q=4r_0$ by the radius inequalities in [short](1_clusters.md#17_packing/1_clusters::as::short). Apply [conjugation](#17_packing/2_phases::lem::conjugation) to group $Y$ by the full list of conjugates of $\mathcal Z$. The loss is $O(d)$. After selection and translation $Y$ centralizes $\mathcal Z$ since elements giving the same conjugates have left difference in its centralizer.

2. **Comparing the conjugates of tests.**
   By [short](1_clusters.md#17_packing/1_clusters::as::short) select $x_i\in B_0$ and $z_j\in B_4$, at most $M_0$ each, testing centralization of $B_0$ and $B_4$ respectively on $V_{10r_0}$. We have $x_i^y\in B_1$ for $y\in Y$, so $[x_i^y,z_j]\in\mathcal Z$. All tests centralize $\mathcal Z$ by [layers](#17_packing/2_phases::lem::layers). Use [commutators](#17_packing/2_phases::lem::commutators) in the matrix case with $u=r_0$, selecting a largest class $Y_*$ at loss $O(d)$.

   For $y,y'\in Y_*$ put $a=x_i^y$, $b=x_i^{y'}$. Equality of the commutators with $z_j$ gives $az_ja^{-1}=bz_jb^{-1}$, so $a^{-1}b$ centralizes every $z_j$. It has radius at most $2r_0$, hence centralizes $B_4$. In particular it commutes with $a$, so $ba^{-1}=a^{-1}b$. Since $B_3^y\subseteq B_4$, conjugating by $y^{-1}$ gives

   $$
       [y^{-1}y',x_i]=(ba^{-1})^{y^{-1}}\in C(B_3)\cap B_1^2 .
   $$

   Membership in $B_1^2$ follows by writing the value as $x_i^{y^{-1}y'}x_i^{-1}$ and using $y^{-1}y'\in V_2$. Let $\mathcal A$ consist of all these values over all pairs in $Y_*$ and all $i$, together with their inverses and $1$.

3. **Centralizing the original tests.**
   For each $g\in\mathcal H^N$, $\mathcal A^g\subseteq B_2^2\cap C(B_2)$ since $B_1^g\subseteq B_2$ and $B_2^{g^{-1}}\subseteq B_3$. This last intersection is pairwise commuting. Thus [conjugates](#17_packing/2_phases::as::conjugates) holds for $\mathcal A$ with $q=2r_0$. Translate $Y_*$ as prescribed and use [conjugation](#17_packing/2_phases::lem::conjugation) to group the translated elements by their action on $\mathcal A$. After selection and translation at loss $O(d)$, $Y$ centralizes $\mathcal A$.

   Each current $y$ is a left difference of a pair from $Y_*$. Thus every $[y,x_i]$ belongs to $\mathcal A$. The $x_i$ centralize this family since $\mathcal A\subseteq C(B_3)$. Apply [commutators](#17_packing/2_phases::lem::commutators) in the vector case, using $\mathcal A$ as the central family and $u=r_0$. After one more selection and translation at loss $O(d)$, $Y$ centralizes all $x_i$, since equal commutators with $x_i$ give equal conjugates of $x_i$. The tests in step 2 imply $Y\subseteq C(B_0)$.

4. **The remaining commuting table.**
   By [layers](#17_packing/2_phases::lem::layers) the current $Y$ is pairwise commuting. Apply [spectral_blocks](1_clusters.md#17_packing/1_clusters::lem::spectral_blocks) to $Y$. For each positive-mass block of positive rank record the phase of an element in an arc of diameter at most $\delta/100$, using $O(1/\delta)$ arcs. There are at most $2d$ such blocks. For equal records of $y,y'$ the mean squared difference of their eigenvalues is at most

   $$
           O(m^{-1})+3(\delta/100)^2+4m^{-10}<\delta^2/9 .
   $$

   Indeed on the recorded blocks use the two mean squared phase errors and the distance between the recorded phases, squaring the sum with factor three. The remaining mass is at most $m^{-10}$. By the joint spectral formula this mean squared difference is $\|(U_{y^{-1}y'}-I)\sqrt\rho\|_2^2$. Since $y^{-1}y'\in V_2$, [invariant](1_clusters.md#17_packing/1_clusters::as::invariant) gives $y=y'$. Thus the final log size is $O(d(1+\log(1/\delta)))$. Adding the four earlier losses of $O(d)$ proves the result. $\blacksquare$
