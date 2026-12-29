---
namespace: 26_ranks/5_covers
imports:
  - 1_actions.md
  - 2_weights.md
---

# Increasing row and column spaces

A choice of a matrix of maximum rank gives a cover by rows and columns. To control a sequence of restrictions we need the covers to increase and to respect the symmetries of all choices made so far.

---

<a id="26_ranks/5_covers::def::pairing"></a>`def::pairing` << [26_ranks/2_weights::def::filtration](2_weights.md#26_ranks/2_weights::def::filtration)

**Definition (Pairing of weighted flags).**
For this calculation we allow arbitrary real weights. A pair $a$ of weighted flags is given on $E$ and $E^*$. Write $\operatorname{tr}a$ for the sum of all its weights, $\|a\|^2$ for the sum of their squares, and $\mathbf1$ for weight one on both spaces. For two pairs $a,b$, write $\langle a,b\rangle$ for the sum of the products of corresponding weights in common adapted bases. It is independent of the bases by the intersection description in [flags](1_actions.md#26_ranks/1_actions::lem::flags). Sums of weight lists in a specified basis are always taken in that basis.

---

<a id="26_ranks/5_covers::lem::concave"></a>`lem::concave` << [def::pairing](#26_ranks/5_covers::def::pairing)

**Lemma (Concavity in a fixed basis).**
In any fixed bases, with the weights of $a$ as variables, the function $\langle a,b\rangle$ for fixed $b$ is concave and positively homogeneous.

**Proof.**
On either space $b$ is the sum of a constant weight and a nonnegative combination of weight-one flags of nested subspaces. In a basis adapted to both flags the corresponding pairings add. For a subspace $S$ of dimension $r$ with weight one and zero elsewhere we have

$$
      \langle a,S\rangle
        =\min_I\sum_{i\in I}a_i,
$$

where $I$ ranges over sets of $r$ coordinate functionals independent on $S$. Indeed, scan the functionals by nondecreasing weight, retaining each that increases the span on $S$. The number retained below $c$ is $r-\dim(S\cap E_{\ge c}^a)$ on the space in question. These are exactly the counts in a common adapted basis. They are maximal at every threshold among independent choices, giving the formula. A minimum of linear functions has the required properties. $\blacksquare$

---

<a id="26_ranks/5_covers::lem::cover"></a>`lem::cover` << [def::pairing](#26_ranks/5_covers::def::pairing)

**Lemma (Covers chosen from prefixes).**
Let $0=B_1\le B_2\le\cdots\le B_m\le E\otimes E^*$ be matrix spaces. There exist increasing $L_i\le E$ and $L_i'\le E^*$, chosen using just $B_1,\ldots,B_i$, such that

$$
 \begin{gathered}
 L_1=L_1'=0,\qquad
 B_i\subseteq L_i\otimes E^*+E\otimes L_i',\\
                  \dim L_i+\dim L_i'\le8\operatorname{urk}B_i .
 \end{gathered}
$$

The choices are equivariant for independent invertible transformations of the two tensor factors.

**Proof.**

1. **Nearest flags.** Start with the two zero weight lists at $i=1$. Given the previous pair $a^-$, minimize

   $$
            \|a\|^2+\|a^-\|^2-2\langle a,a^-\rangle
   $$

   over pairs $a$ for which every nonzero position of $B_i$ has sum of weights at least one. This means that $B_i$ lies in the tensor filtration at one, independently of adapted bases. To see existence use bases adapted to both $a^-$ and the candidate $a$. There are only finitely many patterns of positions and permutations of the old weights. In each realized pattern fix such bases. The problem there is squared Euclidean distance to a nonempty closed polyhedron. For uniqueness, in bases adapted to two minimizers their average is feasible, and the objective is strictly convex by [concave](#26_ranks/5_covers::lem::concave). This also proves equivariance.

2. **Monotonicity.** In bases common with the previous flags no new weight is smaller than its old value. Raising such a weight to its previous value would preserve feasibility and strictly decrease the objective. All weights are therefore nonnegative and each threshold space increases. By induction all weights are at most one since truncating at one is now feasible and moves a larger weight closer to its previous value.

3. **The trace bound.** Fix a final index $t$ for this calculation. Take a matrix $b$ of maximum rank in $B_t$. Give weight one to $\operatorname{im}b$ and $(\ker b)^\circ$, zero elsewhere, to form the pair $\eta$. By the minor argument in [mass](2_weights.md#26_ranks/2_weights::lem::mass), $\eta$ is feasible for every $i\le t$ and $\operatorname{tr}\eta=2\operatorname{urk}B_t$. In bases adapted to $a,\eta$ consider $a+h(2\eta-\mathbf1)$ for $h>0$. At each active position the sum of tensor weights does not decrease. By superadditivity from [concave](#26_ranks/5_covers::lem::concave) and linearity for constant shifts, the pairing with $a^-$ increases by at least

   $$
               h(2\langle\eta,a^-\rangle-\operatorname{tr}a^-).
   $$

   Thus the objective changes by a nonnegative amount bounded above by

   $$
      2h(2\langle a,\eta\rangle-\operatorname{tr}a
                 -2\langle a^-,\eta\rangle+\operatorname{tr}a^-)+O(h^2).
   $$

   Divide by $2h$ and let $h\downarrow0$. Summing to step $t$ gives $\operatorname{tr}a^{(t)}\le2\langle a^{(t)},\eta\rangle\le2\operatorname{tr}\eta$. No common basis for three flags was needed.

4. **Threshold.** Take the two spaces of weights at least $1/2$ at each step. The filtration condition gives the cover and the trace bound gives the asserted total dimension. $\blacksquare$

---

<a id="26_ranks/5_covers::lem::deterministic"></a>`lem::deterministic`

**Lemma (Deterministic spaces from random ones).**
For a random subspace $D\le V$ with finite support let $C(D)$ be the largest maximizer under inclusion of

$$
                \mathbb E\dim(L\cap D)-\tfrac14\dim L.
$$

This space exists, is equivariant under change of basis, satisfies $\dim C(D)\le4\mathbb E\dim D$ and increases under pointwise enlargement of $D$. For any other random subspace $D'\le V'$ and fixed tensor $b\in V\otimes V'$, write $r_{L,L'}(b)$ for its rank in $(V/L)\otimes(V'/L')$. Then

$$
          r_{C(D),C(D')}(b)\le2\mathbb E r_{D,D'}(b).
$$

**Proof.**
The objective has finitely many values and is supermodular. For each fixed $D$, the sum of the two intersections with $D$ is contained in the intersection of the sum with $D$. The intersection of the two intersections is exact. Thus sums of maximizers are maximizers, giving the largest one by finite dimension. Equivariance follows by uniqueness and the dimension bound by comparison with zero.

On replacing $D$ by a larger random subspace $D_1$, the change in objective is increasing in $L$, since it is the expected dimension of the image of $L\cap D_1$ modulo $D$. Apply supermodularity to the two maximizers and add this increasing difference to deduce that their sum maximizes the new objective.

Write $C=C(D)$ and $\bar D=(D+C)/C$. For any fixed $F\le V/C$, comparison of its preimage with $C$ gives $\mathbb E\dim(F\cap\bar D)\le\dim F/4$.

In the tensor product of the two deterministic quotients, removing the further spaces $\bar D,\bar D'$ costs at most the dimensions of their intersections with the fixed column and row spaces, added together. Indeed, each quotient reduces the rank by its intersection dimension on the corresponding support, and taking a quotient on one side only shrinks the other support. In expectation this costs at most half the initial rank. The final tensor is a quotient of the one modulo $D,D'$, so the inequality holds without any independence assumption. $\blacksquare$
