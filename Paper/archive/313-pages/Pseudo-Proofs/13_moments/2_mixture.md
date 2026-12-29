---
namespace: 13_moments/2_mixture
imports:
  - 1_tests.md
  - ../5_caps/1_moments.md
---

# Reducing the coefficients while keeping the state density bounded

We start at the normalized identity. Whenever conjugating the current state fails to reduce the retained coefficients sufficiently, we mix in a residual component first. Its cost in density is proportional to the current maximum coefficient, so the costs are summable.

---

<a id="13_moments/2_mixture::def::averages"></a>`def::averages` << [13_moments/1_tests::as::screen](1_tests.md#13_moments/1_tests::as::screen), [13_moments/1_tests::def::retained](1_tests.md#13_moments/1_tests::def::retained)

**Definition (Admissible averages).**
A subset $E\subseteq C_3$ is admissible if $|E|\ge e^{h-j}/2$. Put

$$
           M_E=|E|^{-1}\sum_{y\in E}\pi(y),\qquad B_E=M_E^*M_E.
$$

Each $B_E$ is a positive contraction. For a unit matrix vector $v$ let $\mathsf T(v)$ be the horizontal concatenation of $\pi(g)v/\sqrt{|D|}$ over $g\in D$. The associated state is the average of unitary conjugates of $vv^*$, so $\beta(\mathsf T(v))\le\beta(v)$.

Fix $0<c<1$ and put $\delta=c^2/10^8$ and $\theta=\delta/100$. Fix $0<\zeta<\theta$ with $3\zeta<c_\theta$ in [two_moments](../5_caps/1_moments.md#5_caps/1_moments::lem::two_moments), and put $\eta=\zeta/4$.

---

<a id="13_moments/2_mixture::lem::cap"></a>`lem::cap` << [def::averages](#13_moments/2_mixture::def::averages), [13_moments/1_tests::as::screen](1_tests.md#13_moments/1_tests::as::screen), [13_moments/1_tests::def::retained](1_tests.md#13_moments/1_tests::def::retained)

**Lemma (An average for one vector).**
Suppose $e^{-2W}\le t\le1$ and $v$ is a unit matrix vector with bounded $\beta(v)$. If $t(v)\le 10t/c$ and $t(\mathsf T(v))\ge(1-\eta)t$, some admissible $E$ satisfies

$$
                     \|M_E v\|_2^2\ge(1-2\theta)t .
$$

**Proof.**
Choose a fixed integer $J$ with $(1-\zeta)^{-J}>100/c$. Expanding a coefficient realizing $t(\mathsf T(v))$ gives some $x\in\mathcal X$ with

$$
 \left|\mathbb E_{g\in D} F_v(g^{-1}xg)\right|
     \ge (1-\eta)t-2\sqrt{\beta(v)}\epsilon\ge(1-\zeta/3)t.
$$

Indeed $g,x,xg,g^{-1}xg$ belong to $C_4$ and the product error is applied to $v$. Since coefficients have modulus at most one, a fraction at least $\zeta t/6\ge e^{-4W}$ of the $g$ have $|F_v(g^{-1}xg)|\ge(1-\zeta/2)t$. By [test_probabilities](1_tests.md#13_moments/1_tests::lem::test_probabilities) and one more multiplication with error $o(t)$, on some translate $Ak\subseteq C_3$, independent uniform samples $Y,Y'$ give

$$
 Z=|\langle\pi(Y)v,\pi(Y')v\rangle|,\qquad
             \Pr\{Z\ge (1-2\zeta/3)t\}\ge e^{-o(j)} .
$$

Let $m_0=2\lfloor j/2^{J+1}\rfloor$. Then $m_0$ is of order $j$ and $2^J m_0\le j$. Take $u=\max\{t(v),e^{-3W}\}$, so $u\le1$ and $u\le10t/c$. The probability bound and [translated](1_tests.md#13_moments/1_tests::lem::translated) with identity translation give

$$
   (1-\zeta)t\le\|Z\|_{L^{m_0}}\le\|Z\|_{L^{2^Jm_0}}\le (1+o(1))10t/c.
$$

Hence at some $m=2^i m_0$, $0\le i<J$, we have $\|Z\|_{L^m}\ge(1-\zeta)s$ with $s=\|Z\|_{L^{2m}}$.

Multiply each sampled vector by an independent uniform complex phase and take the underlying real vectors. The $2m$-norm of their real inner product is at most $s$. Its $m$-th moment is $2^{-m}\binom{m}{m/2}\mathbb E Z^m$, by integrating a power of a cosine. The binomial factor is at least $1/(m+1)$, so its $m$-norm is at least $(1-2\zeta)s$.

By [two_moments](../5_caps/1_moments.md#5_caps/1_moments::lem::two_moments) some real unit direction has squared projection greater than $(1-\theta)s$ with probability greater than $e^{-m}$. Fix a phase by averaging and keep the more frequent sign of the projection. The resulting subset has at least $e^{h-m}/2$ elements. Its average has squared norm at least $(1-\theta)s\ge(1-2\theta)t$. $\blacksquare$

---

<a id="13_moments/2_mixture::lem::agreement"></a>`lem::agreement` << [def::averages](#13_moments/2_mixture::def::averages), [13_moments/1_tests::as::screen](1_tests.md#13_moments/1_tests::as::screen), [13_moments/1_tests::def::retained](1_tests.md#13_moments/1_tests::def::retained)

**Lemma (Agreement at near equality).**
Let $\gamma$ be a unit matrix vector with bounded $\beta(\gamma)$ and $t=t(\gamma)\ge e^{-2W}$. For admissible $E,F$ put $q_E=\|M_E\gamma\|_2^2$ and similarly for $F$. Uniformly for $k\in V_2$,

$$
            \|M_E\pi(k)\gamma\|_2^2\le (1+o(1))t.
$$

If $2\theta\le\lambda<1$ and $q_E,q_F\ge (1-\lambda)t$, then

$$
 \|(B_E-B_F)\gamma\|_2^2+
   (q_E-\|B_E\gamma\|_2^2)+(q_F-\|B_F\gamma\|_2^2)
       \le14\lambda t .
$$

**Proof.**
The first estimate is [translated](1_tests.md#13_moments/1_tests::lem::translated), since $2e^{-h+j}\le e^{-7h/8}$. For the second let $U,Y_1,Y_2$ be independent uniform samples on $A,E,F$ respectively. Observe $L_i=Y_i U^{-1}$ for $i=1,2$. The expected maximum conditional mass of $U$ is at most

$$
       \frac{|C_4|^2}{|A||E||F|}\le 4e^{-h+2j+o(h)}\le e^{-3h/4}.
$$

Indeed fixing $U$ and the two observations fixes the $Y_i$. By [posterior](1_tests.md#13_moments/1_tests::lem::posterior) the conditional mean $\xi_0=\mathbb E(\pi(U)\gamma\mid L_1,L_2)$ satisfies $\mathbb E\|\xi_0\|_2^2\le(1+o(1))t$, by taking the inner product of two conditionally independent samples.

Write $E_1=E$, $E_2=F$ and $W_i=\pi(L_i)^*M_{E_i}\gamma$. These vectors are functions of the observations and are independent given $U$. Since $L_i^{-1}=UY_i^{-1}$, replacing $\pi(L_i)^*$ by $\pi(U)\pi(Y_i)^*$ on $M_{E_i}\gamma$ costs at most $\sqrt{\beta(\gamma)}\epsilon$ by [retained](1_tests.md#13_moments/1_tests::def::retained). Thus

$$
 \begin{aligned}
   \mathbb E\|W_i\|_2^2&=q_{E_i},\\
   \mathbb E(W_i\mid U)&=\pi(U)B_{E_i}\gamma+O(\epsilon),\\
   \mathbb E\langle\xi_0,W_i\rangle
       &=\mathbb E\langle\pi(U)\gamma,W_i\rangle=q_{E_i}+O(\epsilon).
 \end{aligned}
$$

The vector error is in Hilbert–Schmidt norm. Consequently $\mathbb E\|W_i-\xi_0\|_2^2\le3\lambda t$ and $\mathbb E\|W_1-W_2\|_2^2\le12\lambda t$. Expand the latter squared distance using conditional independence. It equals $q_E+q_F-2\operatorname{Re}\langle B_E\gamma,B_F\gamma\rangle+O(\epsilon)$. Completing the square and using $\epsilon=o(\lambda t)$ proves the assertion. Each term on the left is nonnegative by positivity and contractivity. $\blacksquare$

---

<a id="13_moments/2_mixture::lem::mixture"></a>`lem::mixture` << [def::averages](#13_moments/2_mixture::def::averages), [13_moments/1_tests::as::screen](1_tests.md#13_moments/1_tests::as::screen), [13_moments/1_tests::def::retained](1_tests.md#13_moments/1_tests::def::retained)

**Lemma (Descent with bounded density).**
For fixed $0<\alpha<1$, if $t(\gamma_0)\le1-\alpha$ for some unit matrix vector with $\beta(\gamma_0)=1$, then for sufficiently large parameters there is a unit matrix vector $\gamma_*$ with

$$
         t(\gamma_*)<e^{-2W},\qquad \beta(\gamma_*)=O_\alpha(1).
$$

**Proof.**
Take $c=\alpha^2/4$ in [averages](#13_moments/2_mixture::def::averages) and set $B_*=\exp(3\delta/(c\eta))$. All asymptotic estimates in this proof are taken uniformly up to density $B_*/c$. Consider a current vector $\gamma$ with $\beta(\gamma)\le B_*$ and $e^{-2W}\le t=t(\gamma)\le1-\alpha$.

If $t(\mathsf T(\gamma))<(1-\eta)t$, take $\gamma'=\mathsf T(\gamma)$. Otherwise choose $E$ by [cap](#13_moments/2_mixture::lem::cap) for $\gamma$ and write $B=B_E$. By [agreement](#13_moments/2_mixture::lem::agreement) at $k=1$ we have $q_E\le(1+o(1))t$. Hence

$$
  b=\|(I-B)\gamma\|_2^2
        \ge (1-q_E)^2\ge c,\qquad
               \xi=(I-B)\gamma/\sqrt b .
$$

For every admissible $F$ we have $\|M_F\xi\|_2^2\le2(q_F+\|B\gamma\|_2^2)/b\le 10t/c$. If $q_F\ge(1-\lambda)t$ for $2\theta\le\lambda<1$, write $I-B=(I-B_F)+(B_F-B)$. Use $B_F(I-B_F)^2\preceq B_F-B_F^2$ and [agreement](#13_moments/2_mixture::lem::agreement) to obtain

$$
 \|M_F\xi\|_2^2\le
   \frac2b\big(q_F-\|B_F\gamma\|_2^2+\|(B_F-B)\gamma\|_2^2\big)
                \le 28\lambda t/c .
$$

Also $t(\xi)\le10t/c$. Indeed for $x\in\mathcal X$, the cross term $|\langle B\gamma,\pi(x)\gamma\rangle|$ is at most $\sqrt{q_E}\|M_E\pi(x)\gamma\|_2\le(1+o(1))t$ by [agreement](#13_moments/2_mixture::lem::agreement). The other cross term uses $x^{-1}\in V_2$. The term with $B\gamma$ on both sides is bounded by $q_E$. Expand $F_\xi(x)$ and divide by $b$.

Concatenate $\sqrt{1-\delta}\,\gamma$ and $\sqrt\delta\,\xi$ horizontally into a unit vector $y$. Then $t(y)\le10t/c$. Since $0\preceq B\preceq I$, we have $\beta(\xi)\le\beta(\gamma)/b$, hence $\beta(y)\le B_*/c$. If $t(\mathsf T(y))\ge(1-\eta)t$, by [cap](#13_moments/2_mixture::lem::cap) some admissible $F$ gives

$$
       (1-\delta)q_F+\delta\|M_F\xi\|_2^2\ge(1-2\theta)t .
$$

The crude bound gives $q_F\ge(1-\lambda)t$ with $\lambda=20\delta/c$. Since $2\theta\le\lambda<1$, the sharper bound gives $\|M_F\xi\|_2^2<t/10$. Together with $q_F\le(1+o(1))t$ this contradicts the display, as $2\theta=\delta/50$.

Thus in this case take $\gamma'=\mathsf T(y)$. We have $1-b\le2q_E\le3t$, so both choices give

$$
 \begin{aligned}
   t(\gamma')&<(1-\eta)t,\\
   \beta(\gamma')&\le(1+3\delta t/c)\beta(\gamma).
 \end{aligned}
$$

Indeed in the second case the density ratio is at most $1-\delta+\delta/b$. Starting with $\gamma_0$, the sum of the values of $t$ before all steps of any finite prefix is at most $1/\eta$. The product bound on the densities therefore gives at most $B_*$ after each step. This proves inductively that every required step is available. Within $O_\alpha(W)$ steps the geometric decrease gives the assertion. Each step uses the same domain of group elements. $\blacksquare$
