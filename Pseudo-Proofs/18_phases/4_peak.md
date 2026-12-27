---
namespace: 18_phases/4_peak
imports:
  - 1_data.md
  - 3_characters.md
  - ../17_shifts/2_fourier.md
  - ../17_shifts/3_frequencies.md
  - ../17_shifts/4_cyclotomic.md
---

# The maximal joint character on one axis

The short kernel carries the error in passing from rational identities back to the finite abelian module. An additional difference kills that error after multiplication by the integer obtained from the support bound.

---

<a id="18_phases/4_peak::def::axis_shifts"></a>`def::axis_shifts` << [18_phases/3_characters::def::axis_module](3_characters.md#18_phases/3_characters::def::axis_module)

**Definition (Shifts for one axis).**
For the module $M$ and the seed set $\mathcal X$ of one axis, use [shift_space](../17_shifts/2_fourier.md#17_shifts/2_fourier::lem::shift_space) with $\mathcal P=\Psi$, $\sigma=\rho=X^{-8}$ and $N=\lfloor X^{20}\rfloor$. Write $r,L,V,v_x,T_a$ for the resulting quantities, so $L=\lfloor N/X^3\rfloor$. The representation of the free group factors through its abelianization $\mathcal A$. Indeed each commutator of letters has length at most four and acts trivially on $M$, so its matrix is the identity. Use $P(T)$ for the evaluation of $P\in\mathbb Z[\mathcal A]$ and use the largest of the minimal word lengths of its monomials as support length.

For each $\psi\in\Psi$, let $\lambda_\psi^0$ denote the linear functional on rows defined by the coordinate $(1,\psi)$. It is distinct in meaning from the characters $\lambda_y$ on $M$. Set $D=\lceil R^4\rceil$.

---

<a id="18_phases/4_peak::lem::axis_frequencies"></a>`lem::axis_frequencies` << [def::axis_shifts](#18_phases/4_peak::def::axis_shifts), [18_phases/3_characters::def::axis_module](3_characters.md#18_phases/3_characters::def::axis_module)

**Lemma (Bounded frequencies and the short kernel).**
For every $P\in\mathbb Z[\mathcal A]$ of support length at most $2L$, and $|a|,|z|\le r+L$,

$$
              \psi(xaPz)\equiv
                    \lambda_\psi^0(v_xT_aP(T)T_z)\pmod 1
                   \qquad (x\in\mathcal X,\ \psi\in\Psi).
$$

In particular $P(T)=0$ implies $MP\subseteq U$. For $|b|\le X^5$ the matrix $T_b$ has at most $D$ eigenvalues, all roots of unity of order at most $2D^2$, and Jordan sizes at most $D$.

**Proof.**

1. **Congruence.**
   Lift each monomial to a shortest free word and use [shift_space](../17_shifts/2_fourier.md#17_shifts/2_fourier::lem::shift_space). If $P(T)=0$, the same lemma gives $\psi(yP)=0$ for all $y\in M$ and all $\psi\in\Psi$. The operators commute, so $\psi((yP)a)=\psi((ya)P)=0$ also for arbitrary translates, giving $MP\subseteq U$.

2. **A true annihilator.**
   Choose $f$ of degree less than $D$ by [short_relation](../17_shifts/3_frequencies.md#17_shifts/3_frequencies::lem::short_relation). Every cycle of $b$ in the permutation action has length at most $R$, so $f(b)$ vanishes on the permutation module of functions on $\Omega$. Thus the prescribed phase sum for $x f(b)$ is zero at each point. This sum uses at most $D$ signed terms with shifts of length at most $D X^5< N$. By [phase_sum](3_characters.md#18_phases/3_characters::lem::phase_sum), $x f(b)=0$. Since the action is abelian and translates generate, $M f(b)=0$.

   For $|a|,|z|\le r$ the congruence makes each $\lambda_\psi^0(v_xT_a f(T_b)T_z)$ an integer. By the real coordinate identity in [shift_space](../17_shifts/2_fourier.md#17_shifts/2_fourier::lem::shift_space) its absolute value is at most $D\rho<1$. Separation by the short columns and spanning by the short rows give $f(T_b)=0$. Powers up to $\lfloor X^6\rfloor$ of $T_b$ have word length at most $X^{11}<L$. Thus the common basis estimate in that lemma and [finite_frequencies](../17_shifts/3_frequencies.md#17_shifts/3_frequencies::lem::finite_frequencies) give the required bounds since $D=X^{o(1)}$. $\blacksquare$

---

<a id="18_phases/4_peak::def::height"></a>`def::height` << [def::axis_shifts](#18_phases/4_peak::def::axis_shifts)

**Definition (Joint height).**
If $V=0$ take $h=0$. Otherwise use the simultaneous generalized eigenspaces on the complexification of $V$. For each character $\chi$ let $n_\chi$ be its order and $h_\chi$ the least positive number of factors for which every product of that many unipotent logarithms on this space vanishes. Put

$$
                            h=\max_\chi n_\chi h_\chi .
$$

By [joint_witness](../17_shifts/3_frequencies.md#17_shifts/3_frequencies::lem::joint_witness) and [axis_frequencies](#18_phases/4_peak::lem::axis_frequencies) one has $n_\chi\le2D^2$, $h_\chi\le D$.

---

<a id="18_phases/4_peak::lem::maximal_character"></a>`lem::maximal_character` << [def::height](#18_phases/4_peak::def::height), [18_phases/3_characters::def::axis_module](3_characters.md#18_phases/3_characters::def::axis_module), [18_phases/1_data::as::phase_data](1_data.md#18_phases/1_data::as::phase_data)

**Lemma (The maximal frequency is trivial).**
If $V\ne0$, every character attaining $h$ is trivial. In particular $h\le D$ and each nontrivial character satisfies $h_\chi<h/2$.

**Proof.**

1. **Isolating a maximal order.**
   Suppose a maximizing character $\chi$ has order $n>1$ and put $k=h_\chi$. Use [joint_witness](../17_shifts/3_frequencies.md#17_shifts/3_frequencies::lem::joint_witness) and [joint_projection](../17_shifts/4_cyclotomic.md#17_shifts/4_cyclotomic::lem::joint_projection) to choose $b$ of length at most $D^{10}$ and an integral polynomial $p$ of degree at most $10D^6$. Write $P_*=p(b)$. Then $V_*=V P_*(T)$ after complexification is a sum of simultaneous eigenlines with character orders $n$, including $\chi$.

   For $|a|\le r+L/2$, $|z|\le r$, consider

   $$
                 \lambda_\psi^0(v_x T_a T_b^i T_z),
                         \qquad 0\le i\le X^6.
   $$

   The absolute values are at most $\rho$, since $|a b^i|\le r+L$ and this is a real lifted entry at column $(z,\psi)$. Apply [peak_estimate](../17_shifts/4_cyclotomic.md#17_shifts/4_cyclotomic::lem::peak_estimate) with $k$ in place of the block size to obtain

   $$
              |\lambda_\psi^0(v_xT_aP_*(T)T_z)|
                      \le D^{34}\rho=X^{-8+o(1)} .
   $$

2. **Retaining a prime order direction.**
   Choose a prime $q\mid n$, put $j=n/q$ and $\xi=\chi^j$. The abelian image on $V_*$ has exponent dividing $n$ and order at most $n^{2X}$, by simultaneous diagonalization. It is generated by the images of at most $\lceil 2X\log_2 n\rceil$ letters. Thus each element has a representative of length at most $X^3$ by reducing powers modulo $n$.

   In this image choose $l=\lceil\log_q(4X)\rceil$ independent uniform elements of $\ker\xi$, with representative words $g_i$ of those lengths. For any character $\varphi$ on a joint eigenline with $\varphi^j$ nontrivial on this kernel, the probability of $\varphi^j(g_i)=1$ for every $i$ is $q^{-l}$. There are at most $2X$ eigenlines in an eigenbasis, so fix a choice avoiding all these events. Choose a letter $s$ with $\xi(s)\ne1$, and set

   $$
         P_1=P_*\left(\prod_{i=1}^l\sum_{a=0}^{q-1}g_i^{ja}\right)
                      (s^j-1),\qquad
         P_2=P_1(s^j-1).
   $$

   The character $\chi$ survives in the row image of $P_2(T)$, so $P_2(T)\ne0$. Every character $\varphi$ surviving in the image of $P_1(T)$ has $\varphi^j$ equal to a nontrivial power of $\xi$. Indeed the sums remove the characters nontrivial after raising to $j$ on $\ker\xi$, and the last factor removes the trivial power.

   The factors after $P_*$ have support length at most $X^4$ and coefficient one-norm at most $4q^l\le16qX$. Commuting the additional monomials to the left of $P_*$ and using step 1 gives

   $$
                |\lambda_\psi^0(v_xT_aP_2(T)T_z)|
                         \le X^{-7+o(1)}\qquad (|a|,|z|\le r).
   $$

3. **Differences fixing a point.**
   Outside sets $O$ of mass at most $\kappa R^{-5}/100$, each $y\in O$ admits an $a_y\in\mathcal A$ with

   $$
                  a_y y=y,\qquad \xi(a_y)\ne1,\qquad |a_y|\le qR.
   $$

   Indeed if $\xi$ is trivial on the stabilizer of some $y\in O$ then it factors through the permutation image $A_O$ of the axis. No two sets where this happens can have jointly surjective projection, since the character is nontrivial. Fixing one such set if any exist bounds their mass by the pair hypothesis. At every other point a suitable element exists and we can take a shortest path in the joint action on the point orbit and the $q$ character values, which has at most $qR$ states.

   Put $Z_y=\sum_{a=0}^{q-1}a_y^{ja}$. Then $P_1(T)Z_y(T)=0$ by the description of its surviving characters. The support lengths of $P_1 Z_y$ and $P_2 Z_y$ are below $2L$. By [axis_frequencies](#18_phases/4_peak::lem::axis_frequencies) and part 3 of [axis_kernel](3_characters.md#18_phases/3_characters::lem::axis_kernel),

   $$
                 M P_1 Z_y\subset U,\qquad
                 e M P_2 Z_y=0 ,
   $$

   where $e$ is the integer killing differences on $U$. The second identity uses the second factor $s^j-1$.

4. **Contradicting detection.**
   For $x\in\mathcal X$ take $w=q e xP_2$. The congruence and step 2 give $\|\psi(w)\|_{\mathbb T}\le X^{-7+o(1)}$ for all $\psi\in\Psi$, since $qe=X^{o(1)}$. At any point admitting $a_y$ we have

   $$
        \lambda_y(w)=e\sum_{a=0}^{q-1}
                        \lambda_y\big(xP_2(1-a_y^{ja})\big).
   $$

   In each summand the character $z\mapsto\lambda_y(z(1-a_y^{ja}))$ belongs to $\Psi$ by part 2 of [axis_kernel](3_characters.md#18_phases/3_characters::lem::axis_kernel), since $|a_y^{ja}|<N$ and the word fixes $y$. Thus the distance of $\lambda_y(w)$ to zero is at most $X^{-7+o(1)}$ as well. Since only mass at most $\kappa R^{-5}/100$ was excluded, part 1 of that lemma implies $w=0$.

   This holds for all seeds and the action is abelian, so $q e M P_2=0$. For $|a|,|z|\le r$, the quantities $qe\lambda_\psi^0(v_xT_a P_2(T)T_z)$ are integers by [axis_frequencies](#18_phases/4_peak::lem::axis_frequencies) and have absolute value less than one by step 2. Thus $P_2(T)=0$ by spanning and separation, contradicting step 2. This rules out every nontrivial maximizer. $\blacksquare$
