---
namespace: 20_rectangles/3_potential
imports:
  - ../1_foundations/1_notation.md
  - 1_spectral.md
  - 2_stability.md
---

# An entropy functional on rectangles

A rectangle consists of several independently restricted copies of a table. We use two spaces for its products. The full matrix space allows arbitrary changes of basis for measurements. The diagonal space gives a smaller spectral range. All vector norms on these spaces are Hilbert–Schmidt norms<sup>[norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)</sup>.

---

<a id="20_rectangles/3_potential::as::matrix_data"></a>`as::matrix_data` << [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [20_rectangles/2_stability::def::stable](2_stability.md#20_rectangles/2_stability::def::stable)

**Assumption (Product matrices).**
Let $X$ tend to infinity and fix $0<t\le10^{-6}$. Take $K=\log X$, $W_+=K^{1/2-496.5t}$ and $q=\lceil\exp(10W_+)\rceil$. The table $B$ has $b=h(B)=\log|B|$, and the dimension $d$ and parameter $f$ satisfy

$$
  1\le d\le X^3,\quad W_+=o(\log f),\quad \log f=O(K),\quad
  \log^+(d/f)=o(W_+),\qquad f/K^3\ll b\ll f ,
$$

where $\log^+ u=\max(0,\log u)$. Fix diagonal unitaries $\Delta(x)$ for $x\in B$ in one orthonormal basis, and unitaries $U(\mathbf x)$ for $\mathbf x=(x_1,\ldots,x_q)\in B^q$ satisfying

$$
      \left\|U(\mathbf x)-\prod_{i=1}^q \Delta(x_i)\right\|\le2qX^{-340}.
$$

In the group application $U(\mathbf x)$ models the ordered product of the letters.

---

<a id="20_rectangles/3_potential::def::rectangle"></a>`def::rectangle` << [as::matrix_data](#20_rectangles/3_potential::as::matrix_data), [20_rectangles/1_spectral::def::truncation](1_spectral.md#20_rectangles/1_spectral::def::truncation), [20_rectangles/1_spectral::def::information](1_spectral.md#20_rectangles/1_spectral::def::information)

**Definition (Rectangle and potential).**
A rectangle $\mathbf V=(V_1,\ldots,V_q)$ has nonempty $V_i\subseteq B$. Containment means coordinatewise containment. For independent random variables $X_i$ supported in $V_i$ write $\mathbf X=(X_i)_i$ and define unit vectors and associated states by

$$
 \begin{aligned}
 v_i&=d^{-1/2}\Delta(X_i),\qquad
 v=d^{-1/2}\prod_i\Delta(X_i),\qquad
 v^\circ=d^{-1/2}U(\mathbf X),\\
 \rho&=\mathbb E vv^*,\qquad \rho^\circ=\mathbb E v^\circ(v^\circ)^* .
 \end{aligned}
$$

The outer products act on the diagonal space of dimension $d$ for $\rho$ and on the full space of dimension $d^2$ for $\rho^\circ$. Throughout all restrictions fix

$$
 \begin{aligned}
 L&=f e^{-200W_+},\qquad A=f e^{-20W_+},\qquad
 \lambda=f/K^{10},\qquad \theta=1/L,\qquad a=\min(\theta/4,1/d),\\
 \Lambda_{\rm m}&=\frac{b}{W_+K^{20t}},\qquad
 \xi_{\rm m}=\frac{b}{W_+K^{50t}}.
 \end{aligned}
$$

Use the interval $[a,\theta]$ for $\Phi$ and define

$$
 \mathcal F(\mathbf V)=\max_{\mathbf X}
 \left(\frac1q\sum_i\mathsf H(X_i)-2\lambda S(\rho^\circ)
          -\Lambda_{\rm m}\Phi(\rho)
          +\frac A q\sum_i(\|\mathbb E v_i\|_2^2-1)\right).
$$

The maximum is over independent laws, allowing zero probabilities. We call any maximizing product law an optimal law. For a group table also put $D(\mathbf V)=\bigcup_i V_i^{-1}V_i$. Each difference uses a single coordinate.

---

<a id="20_rectangles/3_potential::lem::range"></a>`lem::range` << [def::rectangle](#20_rectangles/3_potential::def::rectangle)

**Lemma (Size of the potential).**
The maximum exists, and $\mathcal F$ is increasing under containment. With $\overline h=q^{-1}\sum_i\log|V_i|$,

$$
    0\le\overline h-\mathcal F(\mathbf V)
        \le4\lambda\log d+\Lambda_{\rm m}\log(\theta/a)+A=o(b).
$$

In particular the full rectangle has value at least $(1-o(1))b$. A rectangle with positive value has a nonsingleton coordinate.

**Proof.**
Existence follows by continuity on the product of finite probability simplices. Containment enlarges the set of admissible laws. Every term besides the first is nonpositive by [truncation](1_spectral.md#20_rectangles/1_spectral::lem::truncation) and the unit norms. Uniform independent laws, the same spectral bound and $S(\rho^\circ)\le2\log d$ give the other inequality. Here $\lambda\log d=O(f/K^9)=o(b)$, $A=o(b)$ and

$$
     \log(\theta/a)=\log\max(4,d/L)\le\log4+200W_++\log^+(d/f)=O(W_+).
$$

Multiplication by $\Lambda_{\rm m}$ gives $O(b K^{-20t})=o(b)$. $\blacksquare$

---

<a id="20_rectangles/3_potential::def::labels"></a>`def::labels` << [def::rectangle](#20_rectangles/3_potential::def::rectangle)

**Definition (Coordinate labels).**
Fix one optimal law on $\mathbf V$. A choice of labels $Z_i=Z_i(X_i)$ gives $\mathbf Z=(Z_i)_i$ and cost $c(\mathbf Z)=q^{-1}\sum_i\mathsf H(Z_i)$. For $\Pr(\mathbf Z=z)>0$, write $\mathbf V_z$ for the rectangle obtained by taking the full fibers of these labels, and $\rho_z,\rho_z^\circ$ for the two states of the conditional law. Write

$$
 \chi=S(\rho^\circ)-\mathbb E_z S(\rho_z^\circ),\quad
 \chi_*=\Phi(\rho)-\mathbb E_z\Phi(\rho_z),\quad
 B_i=\mathbb E\|\mathbb E(v_i\mid Z_i)-\mathbb E v_i\|_2^2 .
$$

---

<a id="20_rectangles/3_potential::lem::partition"></a>`lem::partition` << [def::labels](#20_rectangles/3_potential::def::labels)

**Lemma (Conditional potential).**
All three types of quantities $\chi,\chi_*,B_i$ are nonnegative, and

$$
 \mathcal F(\mathbf V)\ge\max_{z:\Pr(\mathbf Z=z)>0}\mathcal F(\mathbf V_z)
 \ge\mathcal F(\mathbf V)-c(\mathbf Z)+
       2\lambda\chi+\Lambda_{\rm m}\chi_*+\frac A q\sum_i B_i .
$$

For the outcome $D$ of any fixed projective measurement on $v^\circ$ we have $2\lambda\mathsf I(\mathbf Z;D)\le c(\mathbf Z)$.

**Proof.**
Conditioning on the coordinate labels preserves independence. Evaluate the objective on these conditional laws and take the weighted average. As the labels are deterministic functions, the entropy chain rule gives the loss $c(\mathbf Z)$. The change of each mean square is $B_i$ by orthogonal projection onto functions of $Z_i$. The changes of the spectral terms are the displayed differences since conditional states average to the original states. Bound the average from above by the largest conditional maximum and use [range](#20_rectangles/3_potential::lem::range). Nonnegativity and the measurement bound follow from [measurement](1_spectral.md#20_rectangles/1_spectral::lem::measurement) and [truncation](1_spectral.md#20_rectangles/1_spectral::lem::truncation). $\blacksquare$

---

<a id="20_rectangles/3_potential::lem::trace_distance"></a>`lem::trace_distance` << [def::labels](#20_rectangles/3_potential::def::labels)

**Lemma (Conditional states on the diagonal space).**
For the same optimal law and every choice of labels,

$$
     \mathbb E_z\|\rho_z-\rho\|_1^2
        \le 432\, c(\mathbf Z)/\Lambda_{\rm m}+256e\, qL/A .
$$

**Proof.**

1. **One coordinate.** Use [partition](#20_rectangles/3_potential::lem::partition) with a binary label in coordinate $i$ and constant labels elsewhere. For a unit vector $u$ let the event be $\operatorname{Re}\langle u,v_i-\mathbb E v_i\rangle\ge s$, where $s>0$. If it has probability $p>0$, its conditional mean gives $B_i\ge p s^2$. Consequently

   $$
           A p s^2\le h_2(p)\le p\log(e/p).
   $$

   Thus $p\le e\exp(-A s^2)$. Apply this to the positive and negative real and imaginary parts. Integration of $2s e\exp(-A s^2)$ over $s>0$ for each tail gives $\mathbb E|\langle u,v_i-\mathbb E v_i\rangle|^2\le 4e/A$.

2. **Products.** For $Y=\langle u,v\rangle$ on the product probability space,

   $$
       \operatorname{Var}Y\le\sum_i \mathbb E\operatorname{Var}(Y\mid (X_j)_{j\ne i})
           \le 4e q/A .
   $$

   For the first inequality decompose each coordinate space of square integrable functions orthogonally into constants and functions of mean zero. Each tensor component with at least one mean zero factor is counted once on the left and with multiplicity equal to the number of such factors in the sum. The second inequality holds because upon fixing the other coordinates, $v$ is a unitary image of $v_i$.

3. **High eigenvalues.** Put $P=\mathbf1_{(\theta/2,\infty)}(\rho)$ and $m=P\mathbb E v$. The rank is at most $2L$ by the trace bound. Summing the variance estimate on an orthonormal basis of its image gives $\mathbb E\|Pv-m\|_2^2\le8e qL/A$. The rank one comparison in [measurement](1_spectral.md#20_rectangles/1_spectral::lem::measurement) and conditional Jensen give

   $$
     \begin{aligned}
      \mathbb E_z\|P\rho_zP-mm^*\|_1^2&\le4\mathbb E\|Pv-m\|_2^2,\\
      \mathbb E_z\|P(\rho_z-\rho)P\|_1^2&\le16\mathbb E\|Pv-m\|_2^2
                                                  \le128e qL/A.
     \end{aligned}
   $$

   For the second bound use the same comparison with $\rho$ and the squared triangle inequality.

4. **Remaining entries.** The space has dimension $d\le1/a$. Apply [truncation](1_spectral.md#20_rectangles/1_spectral::lem::truncation) with $A$ there equal to $\rho_z$ and $B$ there equal to $\rho$. The expected square trace norm outside $P(\rho_z-\rho)P$ is at most $216\chi_*\le216c(\mathbf Z)/\Lambda_{\rm m}$ by [partition](#20_rectangles/3_potential::lem::partition). Adding the two contributions with the squared triangle inequality proves the assertion. $\blacksquare$
