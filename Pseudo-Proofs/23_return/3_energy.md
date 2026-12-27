---
namespace: 23_return/3_energy
imports:
  - ../22_caps/20_phases.md
  - ../22_caps/7_activity.md
  - 2_blocks.md
---

# Information from left multiplication

Use the joint data and displacement scales<sup>[output](../22_caps/20_phases.md#22_caps/20_phases::def::output), [return_scales](2_blocks.md#23_return/2_blocks::def::return_scales)</sup>. We use the Hilbert–Schmidt norm and real inner product on the matrix space and write $\|\cdot\|$ for the operator norm. For a finite random variable $X_1$ write $\mathsf H(X_1)$ for Shannon entropy with natural logarithms.

---

<a id="23_return/3_energy::lem::center"></a>`lem::center`

**Lemma (A distribution on a separated family).**
Suppose a finite family of vectors $W_x$ in a real Hilbert space, indexed by $\mathcal X$, satisfies

$$
    |\mathcal X|\ge e^b,\qquad
    \|W_x-w\|_2\le5r,\qquad
    \|W_x-W_y\|_2\ge r/2\quad(x\ne y),
$$

where $r>0$ and $b\to\infty$. There is a probability $\mu$ on $\mathcal X$ such that with $u=\mathbb E_\mu W_x$ and $\lambda=100r^2/b$ we have

$$
   \mathbb E_\mu\|W_x-u\|_2^2\ge r^2/10,\qquad
   \mathbb E_\mu\exp\langle W_x-u,Z\rangle\le \exp(\lambda\|Z\|_2^2/4)
$$

for every $Z$.

**Proof.**
For the uniform probability $\nu$ maximize $\mathbb E_\nu\exp(-\|W_x-u\|_2^2/\lambda)$ over $u$. The maximum exists in the finite dimensional span of the vectors, since orthogonal projection can only increase the objective and the objective tends to zero at infinity there.

Reweight $\nu$ by these exponential factors and normalize to obtain $\mu$. Differentiation gives $u=\mathbb E_\mu W_x$, and comparison with $u+\lambda Z/2$ gives the asserted exponential bound by expanding squares.

At $w$ the objective is at least $e^{-b/4}$. Hence each atom of $\mu$ has mass at most $e^{-3b/4}$. The variance is half the expected squared distance between two independent samples and so is at least $r^2(1-e^{-3b/4})/8$. $\blacksquare$

---

<a id="23_return/3_energy::lem::separation"></a>`lem::separation` << [23_return/2_blocks::def::return_scales](2_blocks.md#23_return/2_blocks::def::return_scales), [22_caps/20_phases::def::output](../22_caps/20_phases.md#22_caps/20_phases::def::output)

**Lemma (Exclusion of a separated family).**
Let $\mathfrak A\le T$ contain $\mathcal D$ and let $h(\mathfrak A\cap V_L)\le F_*$. Suppose $b\ge f/K^c$ for some fixed $c>0$ and $F_*=o(b\log N_{\rm av})$. For $s_c/100\le r\le10v s_c$, there is no set $\mathcal X\subseteq \mathfrak A\cap V_{vR_{\rm ret}}$ satisfying

$$
   h(\mathcal X)\ge2b,\qquad r_J(x)\le4r,\qquad
                 \|(\pi(x)-\pi(y))J\|_2\ge r\quad(x\ne y).
$$

**Proof.**

Assume such a set exists. Starting with $G_0=1$, form random variables $G_n$ for $0\le n\le N_{\rm av}$ in $\mathfrak A$ with

$$
     D_J(G_n)\le40n r^2,\qquad
       \|w_n-\mathcal P_J(w_n)\|_2=o(s_c),\qquad
                       w_n=\mathbb E\pi(G_n)J.
$$

One step will left multiply by a member of $\mathcal X$, then by the inverse of an independent member, then conjugate by a product as in [averaging](2_blocks.md#23_return/2_blocks::lem::averaging). All these operations preserve membership in $\mathfrak A$ by [activity](../22_caps/7_activity.md#22_caps/7_activity::def::activity) and [output](../22_caps/20_phases.md#22_caps/20_phases::def::output).

Each step increases the radius by at most $2vR_{\rm ret}+2L_z r_*$. Thus all products lie in $V_L$ by [scales](2_blocks.md#23_return/2_blocks::lem::scales). The error in the second inequality will be uniform from a fresh application of [averaging](2_blocks.md#23_return/2_blocks::lem::averaging) at each step.

1. **Controlling the exceptional blocks.** At step $n<N_{\rm av}$ put $G=G_n$, $w=w_n$ and $\bar w=\mathcal P_J(w)$. Both matrices are contractions in operator norm. By orthogonal projection and Jensen,

   $$
                     \|\bar w-J\|_2^2\le\|w-J\|_2^2\le40n r^2 .
   $$

   Write $J'$ for the sum of the blocks $C\le J$ with $\|C(w-I)C\|>1/4$. There are at most $640n r^2$ such blocks, each of rank at most $R_b$.

   Use [scales](2_blocks.md#23_return/2_blocks::lem::scales) with exponent $3$ in the rank bound to take $\mathcal X'\subseteq\mathcal X$ of log size at least $b$ and diameter at most $r/10$ on $J'$. This choice depends only on the distribution of $G$. On the other blocks of $J$ the least singular value of $\bar w$ is at least $3/4$.

   Thus $W_x=\pi(x)w$ for $x\in\mathcal X'$ satisfies the hypotheses of [center](#23_return/3_energy::lem::center). Indeed for the estimate from $w$ replace $w$ by $\bar w$ at cost $o(r)$ and use $J\bar w=\bar w$.

   For separation, on $J-J'$ the original difference has norm at least $9r/10$, which after right multiplication by the corresponding part of $\bar w$ gives at least $27r/40$. Returning to $w$ costs $o(r)$.

2. **Information gain.** Take independent variables $X_1,X_2$ with the probability in [center](#23_return/3_energy::lem::center), also independent of $G$. Put $Y=X_1G$ and $Z(Y)=\pi(Y)J-J$. The conditional mean of $Z(Y)$ given $X_1$ is $W_{X_1}-J$ up to Hilbert–Schmidt error at most $P^{-C}\sqrt d$ by model multiplication. Hence

   $$
    \begin{aligned}
     \mathbb E\langle W_{X_1}-u,Z(Y)\rangle
       &=\mathbb E\|W_{X_1}-u\|_2^2+O(P^{-C}d)\ge r^2/11,\\
     \mathbb E\|Z(Y)\|_2^2&\le200(n+1)r^2 .
    \end{aligned}
   $$

   For the latter estimate use $r_J(X_1G)\le r_J(G)+4r+P^{-C}\sqrt d$ by inserting $\pi(X_1)J$. Both error bounds follow from [scales](2_blocks.md#23_return/2_blocks::lem::scales).

   For each value $y$ the relative entropy of the conditional law of $X_1$ given $Y=y$ with respect to $\mu$ is at least

   $$
           a\,\mathbb E\big[\langle W_{X_1}-u,Z(y)\rangle\mid Y=y\big]
                         -a^2\lambda\|Z(y)\|_2^2/4
   $$

   for any $a>0$. This follows by comparing instead to $\mu$ tilted by $\exp(a\langle W_x-u,Z(y)\rangle)$, using nonnegativity of relative entropy by Jensen and the exponential bound in [center](#23_return/3_energy::lem::center). The average of the original relative entropies is $\mathsf H(Y)-\mathsf H(Y\mid X_1)$ by expanding the logarithms. Given $X_1$ the product is a translate of $G$. With $a=1/(2000(n+1)\lambda)$ we obtain

   $$
                     \mathsf H(Y)-\mathsf H(G)\gg b/(n+1).
   $$

3. **Energy after the inverse multiplication.** Put $G'=X_2^{-1}Y$, $T_0=\mathbb E\pi(X_1)$ and $C_0=I-T_0^*T_0$. Conditional on $X_2$, the distribution of $G'$ is a translate of the law of $Y$, so $\mathsf H(G')\ge\mathsf H(Y)$ by concavity. By independence $\mathbb E\pi(G')J$ differs from $T_0^*T_0 w$ in operator norm by at most $2P^{-C}$. Since $D_J(G)=2\operatorname{tr}J-2\operatorname{Re}\operatorname{tr}w$,

   $$
           D_J(G')-D_J(G)=2\operatorname{Re}\operatorname{tr}(C_0 w)+O(P^{-C}d).
   $$

   The inequalities $0\le C_0\le I$ give

   $$
    \|JC_0\|_2^2\le\operatorname{tr}(J C_0 J)
        =\mathbb E\|(\pi(X_1)-T_0)J\|_2^2
        \le\mathbb E r_J(X_1)^2\le16r^2 .
   $$

   Consequently $|\operatorname{tr}(C_0(w-\bar w))|\le4r\|w-\bar w\|_2=o(r^2)$, using $(w-\bar w)J=w-\bar w$. The real trace of $C_0\bar w$ is at most $\operatorname{tr}(J C_0 J)$ because $\bar w=J\bar w J$ is a contraction. Thus $D_J(G')-D_J(G)\le32r^2+o(r^2)$.

   Conjugate $G'$ independently as in [averaging](2_blocks.md#23_return/2_blocks::lem::averaging) to obtain $G_{n+1}$. The energy hypothesis there holds with exponent $3$, since $r\le10v s_c$ and $n<N_{\rm av}$. Conditioning on the conjugator proves $\mathsf H(G_{n+1})\ge\mathsf H(G')$, and both inductive estimates hold. Summing the gains gives $F_*\ge\mathsf H(G_{N_{\rm av}})\gg b\log N_{\rm av}$, a contradiction. $\blacksquare$
