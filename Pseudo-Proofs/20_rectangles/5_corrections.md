---
namespace: 20_rectangles/5_corrections
imports:
  - 3_potential.md
  - 4_axes.md
---

# Short corrections on several points

We work with the rectangle potential<sup>[rectangle](3_potential.md#20_rectangles/3_potential::def::rectangle)</sup> and measurable axes<sup>[axis](4_axes.md#20_rectangles/4_axes::def::axis)</sup>. A correction will be a word in the actual table of an axis. It can keep one prescribed permutation unchanged while fixing points chosen successively. We use a common optimal law, without requiring every table entry to have positive probability.

---

<a id="20_rectangles/5_corrections::def::correctable_axis"></a>`def::correctable_axis` << [20_rectangles/4_axes::def::axis](4_axes.md#20_rectangles/4_axes::def::axis), [20_rectangles/3_potential::def::labels](3_potential.md#20_rectangles/3_potential::def::labels)

**Definition (Orbit quotients and records).**
Set $R=\lceil\exp(3W_+)\rceil$, $W'=\log R$, $\vartheta=1-\sqrt{0.95}$. Use a partition of $\Omega$ into sets of size at most $R$ preserved individually by the axes considered. For a measurable axis with group $A_\ell$ write

$$
       L_y=A_\ell/\operatorname{Stab}_{A_\ell}(y).
$$

This abelian group has size at most $R$. The natural image in $L_y$ is determined by the image of $y$. Assume that for the chosen optimal law, every nontrivial character $\chi$ of $A_\ell$ satisfies $\max_z\Pr(\chi(T_\ell)=z)\le1-\vartheta$.

Fix an anchor set $O$ of the partition. For a list of points $y_j$ with chosen quotients $G_j$ of $L_{y_j}$, write $p_j:A_\ell\to G_j$ for the composite quotient map. The records for a prefix of length $m$ are the coordinate labels

$$
     Z_i=\left(t_{i,X_i}|_O,\, (p_j(t_{i,X_i}))_{1\le j\le m}\right).
$$

For each $y$ put $R_y$ equal to the image of $T_\ell$ in $L_y$. Call $y$ admissible after this prefix if

$$
     \mathbb E_z\operatorname{TV}
        \big(\mathcal L(R_y\mid\mathbf Z=z),\mathcal L(R_y)\big)
                        \le\vartheta/8 .
$$

This criterion is independent of the next quotient. It holds also for the image in every quotient of $L_y$, by contraction of variation.

---

<a id="20_rectangles/5_corrections::lem::excluded"></a>`lem::excluded` << [def::correctable_axis](#20_rectangles/5_corrections::def::correctable_axis)

**Lemma (Excluded mass).**
Put $a_m=R\log R+\sum_{j\le m}\log|G_j|$. The mass excluded by the admissibility test is

$$
    O_\vartheta(a_m/\lambda+X^{-90}),
$$

and it is also $O_\vartheta(K^{-15t})$ whenever $a_m\le\xi_{\rm m}$.

**Proof.**
Each record has at most $\exp(a_m)$ possible values. Apply [readout](4_axes.md#20_rectangles/4_axes::lem::readout) with this bound on label cost. Its second estimate and Markov's inequality give the assertion for $a_m\le\xi_{\rm m}$. For the first estimate use

$$
 \operatorname{TV}(p,q)^2\le
 \sum_j(\sqrt{p_j}-\sqrt{q_j})^2\le\sum_j p_j\log(p_j/q_j).
$$

The first inequality is Cauchy–Schwarz after factoring $p_j-q_j$ and the second follows from $-\log s\ge2(1-\sqrt s)$, with positive numerator over zero giving infinity. The mean of the last sum for conditional and unconditional laws is mutual information. Jensen and the first estimate of [readout](4_axes.md#20_rectangles/4_axes::lem::readout) therefore bound the mean square of the test statistic by $a_m/(2\lambda)+O(X^{-90})$. $\blacksquare$

---

<a id="20_rectangles/5_corrections::lem::exact_word"></a>`lem::exact_word` << [def::correctable_axis](#20_rectangles/5_corrections::def::correctable_axis)

**Lemma (Simultaneous prescriptions).**
Suppose each point of a list of length $n$ is admissible after its preceding prefix. Define

$$
          J_0=\left\lceil 10\vartheta^{-1}R^2
                 \big(W'+\log(20(n+1))\big)\right\rceil .
$$

For arbitrary $g_j\in G_j$ there is a word $u$ of length at most $qJ_0$ in $S_\ell$ such that $u|_O=1$ and $p_j(u)=g_j$ at every index.

**Proof.**

1. **Conditional characters.** Use additive notation in the quotient groups. At step $j$ let $Z=p_j(T_\ell)$, and let $\mathbf D$ be the full records before this step. Write $\mu_{\mathbf D}$ for the law of $Z$ conditional on $\mathbf D$. By admissibility at least $3/4$ of the record mass gives conditional variation at most $\vartheta/2$ from the unconditional law. For every nontrivial character $\chi$ of $G_j$ its pullback is nontrivial on $A_\ell$. Thus in these conditional laws the largest atom of $\chi(Z)$ is at most $1-\vartheta/2$.

   The probability of two independent such values differing is at least $\vartheta/2$. Their quotient, when nonidentity, has real part at most $1-8/R^2$, using $1-\cos(2\pi/r)=2\sin^2(\pi/r)\ge8/r^2$ for $2\le r\le R$. For $\widehat\mu(\chi)=\mathbb E_\mu\chi$ we obtain

   $$
       |\widehat\mu_{\mathbf D}(\chi)|^2\le1-4\vartheta/R^2
       \quad\text{on these records},\qquad
       \mathbb E_{\mathbf D}|\widehat\mu_{\mathbf D}(\chi)|
                            \le1-\vartheta/R^2 .
   $$

2. **Independent repetitions.** Take $J_0$ independent copies of the entire product sample. Let $Z_j^*$ be the sum of the corresponding $p_j(T_\ell)$, and let $\sigma_j$ be the uniform law on $G_j$. Given the preceding records of all copies, the conditional law is a convolution. On a finite abelian group the characters form an orthonormal basis for uniform measure, by the cyclic decomposition and the geometric sum on each cyclic group. Expanding the density relative to $\sigma_j$ and subtracting its constant term gives

   $$
    \begin{aligned}
     &\mathbb E\operatorname{TV}\big(\mathcal L(Z_j^*\mid
                  \mathbf D^{(1)},\ldots,\mathbf D^{(J_0)}),\sigma_j\big)\\
     &\qquad\le\tfrac12\sum_{\chi\ne1}
                    \big(\mathbb E_{\mathbf D}|\widehat\mu_{\mathbf D}(\chi)|\big)^{J_0}
          \le\tfrac R2 \exp(-J_0\vartheta/R^2)
          \le\frac1{20(n+1)} .
    \end{aligned}
   $$

   The estimate includes trivial quotients, whose character sum is empty. Keep as conditioning data only the complete vector $O_*$ of anchor records from all copies and the earlier sums $Z_1^*,\ldots,Z_{j-1}^*$. These are functions of the preceding records, so convexity of variation preserves the upper bound in expectation.

3. **Two realizations.** Replacing one conditional law at a time by its uniform law, the triangle inequality now gives

   $$
       \operatorname{TV}\left(\mathcal L(O_*,Z_1^*,\ldots,Z_n^*),
               \mathcal L(O_*)\otimes\bigotimes_{j=1}^n\sigma_j\right)\le1/20 .
   $$

   Indeed at each prefix the comparison with its previous marginal times the new uniform law costs exactly the expected conditional variation, and adjoining that uniform law preserves earlier distances. Some anchor record of positive probability therefore has conditional support containing more than half the quotient product. This support meets each of its translates. Choose two realizations with that anchor record whose sums differ by the prescribed vector.

   Pair corresponding copies and coordinates of the two realizations. Their differences $t_{i,x}^{-1}t_{i,x'}$ belong to $S_\ell$ and are identity on $O$. The product of these differences has all prescribed images. $\blacksquare$

---

<a id="20_rectangles/5_corrections::lem::single_correction"></a>`lem::single_correction` << [def::correctable_axis](#20_rectangles/5_corrections::def::correctable_axis)

**Lemma (A single axis and arbitrary point quotients).**
Fix a point $y_*$, a constant $\gamma>0$ and a budget $\Lambda$ with $R\log R+\Lambda\le\xi_{\rm m}$. At each step one may exclude mass at most $\gamma/1000$ depending on the anchor and the previous point and quotient choices. Any remaining point $y$ and any nontrivial quotient of $L_y$ may be appended at cost the logarithm of its order, up to total cost $\Lambda$. Every such list admits a word of length $R^{O(1)}$ in $S_\ell$ realizing arbitrary simultaneous prescriptions in $L_{y_*}$ and in the listed quotients.

**Proof.**
Use the set containing $y_*$ as $O$ and exclude precisely the inadmissible points of [excluded](#20_rectangles/5_corrections::lem::excluded). Their mass is $o(1)$ uniformly in all prefixes. The table generates $L_{y_*}$, so an element with the prescribed anchor value is represented by a word of length at most $|L_{y_*}|-1\le R$ by a shortest path. Use [exact_word](#20_rectangles/5_corrections::lem::exact_word) to supply all remaining discrepancies, leaving the entire action on $O$ unchanged. The length bound follows since $q=R^{O(1)}$, $n\le\xi_{\rm m}/\log2$, $\log(2+\xi_{\rm m})=O(K)$ and $\log K=o(W')$. $\blacksquare$

---

<a id="20_rectangles/5_corrections::lem::joint_correction"></a>`lem::joint_correction` << [def::correctable_axis](#20_rectangles/5_corrections::def::correctable_axis)

**Lemma (Joint choice for a family of axes).**
Take $O((1+W')^2)$ measurable axes on the same partition, each with the character bound in the orbit quotient definition. Fix a set $O$ of the partition and $0<\kappa<1$. For up to $N=\lfloor f/K^{15}\rfloor$ steps one can exclude at each step mass at most $\kappa/4$ depending only on $O$ and the preceding points, and select any remaining point. For any resulting list, for every axis and every $s\in S_\ell$ there is a word in that table of length $R^{O(1)}$ matching $s$ on all of $O$ and fixing every listed point.

**Proof.**
Use the full quotients $L_y$ of the individual axes. Before each new choice exclude the union of their inadmissible sets. By [excluded](#20_rectangles/5_corrections::lem::excluded) the mass is at most a constant times

$$
  (1+W')^2\left(\frac{R\log R+N W'}{\lambda}+X^{-90}\right)=o(1),
$$

since $W_+=o(\log f)$, $\lambda=f/K^{10}$ and $W'=O(\sqrt K)$. For each axis and letter apply [exact_word](#20_rectangles/5_corrections::lem::exact_word) with the inverse of its image at every selected point. Multiply $s$ by that correction. The resulting permutation agrees on $O$ and fixes all selected points. Here $\log(2+N)=O(K)$, so $1+qJ_0=R^{O(1)}$. The excluded sets were chosen before the letters and suffice for all of them. $\blacksquare$
