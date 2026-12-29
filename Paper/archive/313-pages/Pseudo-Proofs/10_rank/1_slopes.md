---
namespace: 10_rank/1_slopes
imports: []
---

# Slopes of random subspaces

All vector spaces in this module are finite dimensional over an arbitrary field. All random subspaces have finite support. We need estimates that are uniform over the entire subspace lattice, including when the field is infinite.

---

<a id="10_rank/1_slopes::def::distance"></a>`def::distance`

**Definition (Distance between subspaces).**
For $A,B\le V$ put

$$
 \delta(A,B)=\dim A+\dim B-2\dim(A\cap B).
$$

This equals the dimension of the image of $A$ modulo $B$ plus the dimension of the image of $B$ modulo $A$.

---

<a id="10_rank/1_slopes::lem::distance_rules"></a>`lem::distance_rules` << [def::distance](#10_rank/1_slopes::def::distance)

**Lemma (Subspace distance rules).**
The distance $\delta$ is a metric, preserved by invertible linear maps and by passage to annihilators. For subspaces $A,B,A',B'$ of one space,

$$
 \delta(A+B,A'+B')\le \delta(A,A')+\delta(B,B').
$$

For a test subspace $E$ the difference $\dim(E\cap A)-\dim(E\cap B)$ is at most $\dim A-\dim(A\cap B)$.

**Proof.**
The last assertion follows by mapping $E\cap A$ into $A/(A\cap B)$. The triangle inequality follows from

$$
 \dim(A\cap C)\ge\dim(A\cap B\cap C)
       \ge\dim(A\cap B)+\dim(B\cap C)-\dim B.
$$

The other metric axioms follow from the dimension formula. The formula also gives the annihilator identity since $A^\circ\cap B^\circ=(A+B)^\circ$. For sums, the image of $A+B$ modulo $A'+B'$ has dimension at most the sum of the dimensions of $A$ modulo $A'$ and $B$ modulo $B'$. Add the inequality with primes interchanged. $\blacksquare$

---

<a id="10_rank/1_slopes::def::slopes"></a>`def::slopes`

**Definition (Slope flag).**
Write $n=\dim V$. Form a function on subspaces by choosing finitely many subspaces $C_i\le V$ with real weights $c_i\ge0$ and putting

$$
 f(E)=\sum_i c_i\dim(E\cap C_i).
$$

For a random subspace $C$ the weights will usually be its probabilities, so that $f(E)=\mathbb E\dim(E\cap C)$. We also use sums with all weights one.

Starting with $V_0=0$, choose a strict extension $V_j$ of $V_{j-1}$ maximizing

$$
 \frac{f(V_j)-f(V_{j-1})}{\dim V_j-\dim V_{j-1}}.
$$

Among maximizers take one of largest dimension. Such a choice exists because the dimension and each intersection dimension take only finitely many values. Stop upon reaching $V$. Refine the resulting chain to a complete flag $\mathcal F=(F_i)_{0\le i\le n}$, with $\dim F_i=i$. Give every step between $V_{j-1}$ and $V_j$ the weight equal to the displayed maximum. Write $\lambda_i$ for these weights, called slopes.

For any complete flag $\mathcal A=(A_i)$ with nonincreasing nonnegative weights $u_i$, put

$$
 J_{\mathcal A}(E)=\{i:\dim(E\cap A_i)>\dim(E\cap A_{i-1})\},
 \qquad
 \mathcal A[t]=A_{\#\{i:u_i\ge t\}}.
$$

We call $\mathcal A[t]$ the threshold space at $t$.

---

<a id="10_rank/1_slopes::lem::slope_bound"></a>`lem::slope_bound` << [def::slopes](#10_rank/1_slopes::def::slopes)

**Lemma (Intersection bound and quotient bound).**
The slopes are nonincreasing and belong to $[0,\sum_i c_i]$. For every $E\le V$,

$$
 f(E)\le\sum_{i\in J_{\mathcal F}(E)}\lambda_i
                \le\sum_{i=1}^{\dim E}\lambda_i .
$$

Both inequalities are equalities at each endpoint $V_j$. In particular $\sum_i\lambda_i=f(V)$. For $t>0$, put $W=\mathcal F[t]$ and let $P_W$ be the quotient map onto $V/W$. Then

$$
 \dim W\le f(V)/t,\qquad
 \sum_i c_i\dim(D\cap P_W C_i)\le t\dim D
                       \quad(D\le V/W).
$$

**Proof.**
An extension by one dimension raises each intersection dimension by zero or one. Consecutive maximizing slopes strictly decrease before refinement. Otherwise the union of two consecutive intervals gives either a larger slope or a maximizer of larger dimension at the first choice.

The function $f$ is supermodular, meaning that

$$
 f(A)+f(B)\le f(A+B)+f(A\cap B).
$$

Indeed $(A\cap C_i)+(B\cap C_i)$ is contained in $(A+B)\cap C_i$, with the two summands intersecting in $(A\cap B)\cap C_i$. Apply this inequality to $E\cap V_j$ and $V_{j-1}$. For the slope $\lambda$ on this interval one gets

$$
 \begin{aligned}
 f(E\cap V_j)-f(E\cap V_{j-1})
 &\le f((E\cap V_j)+V_{j-1})-f(V_{j-1})\\
 &\le \lambda\big(\dim(E\cap V_j)-\dim(E\cap V_{j-1})\big).
 \end{aligned}
$$

The second inequality also holds when the dimension difference vanishes. Summing yields the first bound, and $|J_{\mathcal F}(E)|=\dim E$ gives the second. At each endpoint both sides sum the increments defining the slopes.

The threshold space $W$ is an endpoint, giving the dimension bound. Write $D=E/W$ with $E\ge W$. Then $D\cap P_W C_i=P_W(E\cap C_i)$. The sum in the quotient is $f(E)-f(W)$. The slope bound for $E$ includes the full contribution from $W$, with all remaining slopes at most $t$. This proves the assertion. $\blacksquare$

---

<a id="10_rank/1_slopes::def::energy"></a>`def::energy` << [def::slopes](#10_rank/1_slopes::def::slopes)

**Definition (Flag energy and test value).**
For $f(E)=\mathbb E\dim(E\cap C)$ define the energy and the value of a test flag $\mathcal A$ with weights $u_i\in[0,1]$ by

$$
 I(f)=\sum_i\lambda_i^2,\qquad
 T(f,\mathcal A)=2\int_0^1 f(\mathcal A[t])\,dt-\sum_i u_i^2.
$$

Thresholds make the integrand a step function. For several random subspaces on possibly different spaces, we add their energies and test values.

---

<a id="10_rank/1_slopes::lem::energy_gap"></a>`lem::energy_gap` << [def::distance](#10_rank/1_slopes::def::distance), [def::slopes](#10_rank/1_slopes::def::slopes), [def::energy](#10_rank/1_slopes::def::energy)

**Lemma (Energy gap at a threshold).**
For the slope flag $\mathcal F$ of $f$,

$$
                    I(f)=T(f,\mathcal F)=\max_{\mathcal A}T(f,\mathcal A).
$$

For $\omega>0$ let $b_{\mathcal F}(t,\omega)$ count the slopes of $\mathcal F$ in $[t-\omega,t+\omega]$, with multiplicity. For any test flag and $0<t<1$,

$$
 \delta(\mathcal F[t],\mathcal A[t])
 \le b_{\mathcal F}(t,\omega)
              +\frac{I(f)-T(f,\mathcal A)}{\omega^2}.
$$

In particular, over any nonempty compact family of probability distributions on a fixed finite label set, the sum of the energies of finitely many random subspaces assigned to each label attains its minimum.

**Proof.**
The equality at $\mathcal F$ follows by integrating the endpoint equalities in [slope_bound](#10_rank/1_slopes::lem::slope_bound).

Choose a basis adapted to both flags. To see its existence, in $F_i\cap A_j$ choose a complement of

$$
              (F_{i-1}\cap A_j)+(F_i\cap A_{j-1}).
$$

Take bases of all these complements. Induction on $i+j$ shows that the vectors with indices at most $i,j$ span $F_i\cap A_j$. Their number is its dimension, since the dimensions of the complements are the mixed differences of $\dim(F_i\cap A_j)$ and telescope in both indices.

Use the basis vectors as indices. Let $v_a,u'_a$ be their weights in the two flags, in this common indexing. By [slope_bound](#10_rank/1_slopes::lem::slope_bound),

$$
 f(\mathcal A[t])\le\sum_{a:u'_a\ge t}v_a,\qquad
 I(f)-T(f,\mathcal A)\ge\sum_a(v_a-u'_a)^2 .
$$

The second formula follows by integrating the first and completing the square. Each index belonging to exactly one of the two threshold spaces either lies in the indicated band for $v_a$ or contributes at least $\omega^2$ to the square sum. This gives the distance bound and also shows that the energy is independent of the maximizing choices. As a maximum of continuous affine test values in the label probabilities, the sum of energies is lower semicontinuous and attains a minimum on a compact family. $\blacksquare$

---

<a id="10_rank/1_slopes::lem::transport"></a>`lem::transport` << [def::distance](#10_rank/1_slopes::def::distance), [def::slopes](#10_rank/1_slopes::def::slopes), [def::energy](#10_rank/1_slopes::def::energy)

**Lemma (Transport of a threshold).**
Let $C_i$ and $C'_i$ be two finite lists of random subspaces of corresponding spaces $V_i$. Write $f_i,f_i'$ for their expected intersection functions. For $g_i\in\operatorname{GL}(V_i)$ let $\widetilde f_i$ be the function for $g_i C_i$. Suppose

$$
 \sum_i I((f_i+f_i')/2)\ge\sum_i I(f_i)-d,\qquad
 \sum_i\sup_{E\le V_i}|f_i'(E)-\widetilde f_i(E)|\le e .
$$

For the slope flags $\mathcal F_i$ of $f_i$, every $0<t<1$ and every $\omega>0$,

$$
 \sum_i\delta(\mathcal F_i[t],g_i\mathcal F_i[t])
          \le 2\sum_i b_{\mathcal F_i}(t,\omega)
                                  +\frac{2d+2e}{\omega^2}.
$$

**Proof.**
Use as test flags $\mathcal A_i$ the maximizing flags of the mixed laws assigning equal probabilities to the two original laws. Replacing $f_i'$ by $\widetilde f_i$ in their joint test value on the mixture changes that value by at most $e$. Each transformed law has slope flag $g_i\mathcal F_i$, with the same weights as $\mathcal F_i$. Hence

$$
 \begin{aligned}
 &\sum_i\big(I(f_i)-T(f_i,\mathcal A_i)
            +I(\widetilde f_i)-T(\widetilde f_i,\mathcal A_i)\big)\\
 &\qquad=2\sum_i\big(I(f_i)-T((f_i+\widetilde f_i)/2,\mathcal A_i)\big)
       \le 2d+2e .
 \end{aligned}
$$

Apply [energy_gap](#10_rank/1_slopes::lem::energy_gap) to each of the two flags compared with $\mathcal A_i$, and then apply the triangle inequality in [distance_rules](#10_rank/1_slopes::lem::distance_rules). $\blacksquare$

---

<a id="10_rank/1_slopes::lem::uniform_intersections"></a>`lem::uniform_intersections`

**Lemma (Simultaneous empirical intersection bounds).**
Let $C_1,\ldots,C_l$ be independent random subspaces of $V$ with $l\ge1$. Suppose for each $i$ that

$$
 \mathbb E\dim C_i\le P,\qquad
 \mathbb E\dim(E\cap C_i)\le\tfrac18\dim E\quad(E\le V).
$$

For any real $s>0$, the probability that some $E\le V$ has $\dim E\ge s$ and

$$
              \sum_{i=1}^l\dim(E\cap C_i)\ge\tfrac14 l\dim E
$$

is at most $64(P/s)\exp(-l/25)$.

**Proof.**

1. **Adding one sample.**
   Put $f_j(E)=\sum_{i=1}^j\dim(E\cap C_i)$. After revealing the first $j$ samples, form its slope flag $\mathcal F$<sup>[slopes](#10_rank/1_slopes::def::slopes)</sup> with weights $\lambda_a$. Write $b_a$ for the indicator that $a\in J_{\mathcal F}(C_{j+1})$. For every $E$,

   $$
     f_{j+1}(E)\le\sum_{a\in J_{\mathcal F}(E)}(\lambda_a+b_a).
   $$

   Indeed a jump of $E\cap C_{j+1}$ in a complete flag requires a jump of both spaces there. Now use [slope_bound](#10_rank/1_slopes::lem::slope_bound) for $f_j$. In decreasing order the partial sums of the numbers $\lambda_a+b_a$ dominate those of the new slopes. This holds at every new flag endpoint by the displayed inequality and endpoint equality for $f_{j+1}$. Between endpoints it follows by concavity of the sorted partial sums and linearity of the new slope polygon. The total sums are equal to $f_{j+1}(V)$.

2. **An exponential sum with zero initial value.**
   Denote the slopes of $f_j$ by $\lambda_a^{(j)}$. Define

   $$
          \Psi_j=\sum_a(2^{\lambda_a^{(j)}}-1).
   $$

   For a decreasing nonnegative list $(x_a)$ the sum $\sum_a(x_a-t)_+$ is the maximum over prefix lengths $b$ of $\sum_{a\le b}x_a-bt$, including the empty prefix. Integrating the resulting comparison of positive parts against $(\log 2)^2 2^t$ for $t\ge0$ compares the exponential sums, since

   $$
      2^x-1=x\log2+\int_0^\infty(x-t)_+(\log2)^2 2^t\,dt.
   $$

   Thus conditionally on the first $j$ samples,

   $$
      \Psi_{j+1}\le\Psi_j+\sum_a b_a(2^{\lambda_a}-1)+\dim C_{j+1}.
   $$

   The conditional expectation of $\sum_{a\le b} b_a$ is at most $b/8$ by independence and the intersection hypothesis at the $b$-dimensional flag space. Summation by parts with the decreasing nonnegative weights $2^{\lambda_a}-1$ gives

   $$
    \mathbb E\Psi_{j+1}\le(9/8)\mathbb E\Psi_j+P,\qquad
    \mathbb E\Psi_l\le8P\big((9/8)^l-1\big)
   $$

   since $\Psi_0=0$.

3. **The probability bound.**
   If a space $E$ witnesses the event in the statement, [slope_bound](#10_rank/1_slopes::lem::slope_bound) shows that the first $\dim E$ slopes have average at least $l/4$. Convexity gives $\Psi_l\ge s(2^{l/4}-1)$. The bound follows from Markov's inequality since $8/(1-2^{-1/4})<64$ and $\log 2/4-\log(9/8)>1/25$. This estimate uses the expected dimension $P$ in the numerator and holds even for $s<1$. $\blacksquare$
