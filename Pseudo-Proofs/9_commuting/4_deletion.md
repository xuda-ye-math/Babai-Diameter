---
namespace: 9_commuting/4_deletion
imports:
  - 2_stability.md
  - 3_information.md
---

# Deleting columns at one common threshold

Assume the local data<sup>[window](2_stability.md#9_commuting/2_stability::as::window)</sup> and use the short ball parameters<sup>[scales](2_stability.md#9_commuting/2_stability::def::scales)</sup>. Fix any orthonormal basis. Write $P_I$ for projection onto the coordinates in $I$ and set

$$
                      r_J(x)=\|(\pi(x)-I_d)P_J\|_2 .
$$

The subscript $d$ distinguishes the identity from an index set. Unitarity and preservation of inverses give $r_J(x^{-1})=r_J(x)$.

---

<a id="9_commuting/4_deletion::lem::path"></a>`lem::path` << [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales), [3_information::def::columns](3_information.md#9_commuting/3_information::def::columns)

**Lemma (A decreasing sequence of column sets).**
Let $U$ be uniform in $V_1$. Use as signals the real and imaginary parts of the columns of $\pi(U)$, with indices in an arbitrary set $\mathcal I$. There are sets

$$
      I_0=\mathcal I\supsetneq I_1\supsetneq\cdots\supsetneq I_\ell,
        \qquad \ell=O_C(k^{0.315}),\qquad |I_\ell|\le\eta d,
$$

and one threshold

$$
           \sqrt d\exp(-k^{0.327})\le s\le\sqrt d\exp(-k^{0.318}).
$$

Put $J_i=I_{i+1}$ if $i<\ell$ and $J_\ell=I_\ell$. For every $0\le i\le\ell$, with $R=k^4$,

$$
     \mathcal F\left(I_i,\frac{s}{20\sqrt m}\right)
      -\mathcal F\left(J_i,\frac{20R s}{\sqrt m}\right)\le m/10.
$$

**Proof.**

1. **Possible thresholds.** The information<sup>[columns](3_information.md#9_commuting/3_information::def::columns)</sup> is at most $\mathsf H(U)=H(1)\le Cf$. Put

   $$
   N=\lceil k^{0.318}\rceil,\quad
   s_a=\sqrt d\exp(-k^{0.318}-20a\log k),\quad
   \lambda_a^-=\frac{s_a}{20\sqrt m},\quad
   \lambda_a^+=\frac{20R s_a}{\sqrt m}\qquad(1\le a\le N).
   $$

   These thresholds are all in the required range because $k^{0.318}\log k=o(k^{0.327})$. Their noise intervals are disjoint since $s_{a+1}/s_a=k^{-20}$ and $\lambda_a^+/\lambda_a^-=400k^4$. At any fixed set the sum of the differences $\Delta_a$ for these intervals is therefore at most $Cf$ by monotonicity.

2. **Simultaneous control at the larger noise levels.** Set

   $$
      p=\frac{m}{10^4\max(1,C)f},\qquad
      n=\left\lceil1+\frac{2k^{0.105}}{p}\right\rceil .
   $$

   Run $n$ steps, keeping $I_i$ unchanged once $|I_i|\le\eta d$. Otherwise use the decomposition in [weights](3_information.md#9_commuting/3_information::lem::weights) for each $\mathcal F(I_i,\lambda_a^+)$. Protect every coordinate of weight greater than $m/k^8$ for at least one of them. At most $NCf k^8/m=k^{O(1)}$ coordinates are protected. Remove every other index independently with probability $p$.

   For any one system of weights, given the history, the sum of removed weights bounds the information lost from above. It has expectation at most $pCf\le m/10^4$ and variance at most $(m/k^8)pCf\le m^2/k^8$. By Chebyshev's inequality and a union bound over $nN=O_C(k^2)$ choices, with probability $1-o(1)$ each such loss is at most $m/20$.

   Also $\eta d$ exceeds every fixed power of $k$. At every step before stopping, at least three quarters of the indices are eligible for removal. The number removed has conditional expectation at least $3p|I_i|/4$ and variance at most $p|I_i|$. A second application of Chebyshev's inequality and a union bound give at least $p|I_i|/2$ removals at every such step with probability $1-o(1)$. This ensures termination by step $n$, since $(1-p/2)^n\le\eta$.

3. **A single interval for the entire path.** Use the original process, without conditioning on the success events. Split the steps into $O_C(k^{0.105})$ intervals of at most $\lfloor 1/p\rfloor$ steps. Call $a$ bad if $\Delta_a(I_i)>m/20$ at any time. By [survival](3_information.md#9_commuting/3_information::lem::survival), summing over $a$ on each interval and using the bound $Cf$ at its end, the expected number of bad indices is

   $$
              O_C(k^{0.105} f/m)=O_C(k^{0.315})=o(N).
   $$

   With positive probability both success events hold and some $a$ is good. Fix such a path and take $s=s_a$. Remove the constant tail after its first set. Each desired difference is the sum of $\Delta_a(I_i)\le m/20$ and a deletion loss at most $m/20$, which is zero in the last comparison. $\blacksquare$

---

<a id="9_commuting/4_deletion::def::threshold_sets"></a>`def::threshold_sets` << [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Definition (Short elements with small displacement).**
For a basis, sets and threshold as in [path](#9_commuting/4_deletion::lem::path) write

$$
 F_i=\{x\in V_2:r_{I_i}(x)\le s\},\qquad K_i=\langle F_i\rangle .
$$

The $F_i$ are symmetric, contain the identity and increase with $i$. The threshold $s$ itself is constant along the sequence.

---

<a id="9_commuting/4_deletion::lem::overlap"></a>`lem::overlap` << [def::threshold_sets](#9_commuting/4_deletion::def::threshold_sets), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Lemma (A pair with a short quotient).**
For $0\le i\le\ell$ suppose $\mathcal L\subseteq V_v$ satisfies

$$
                r_{J_i}(x)\le k^4s\quad(x\in\mathcal L),
                   \qquad |\mathcal L|\ge\lceil e^m\rceil .
$$

Some distinct $x,y\in\mathcal L$ have $xy^{-1}\in F_i$. Some possibly different pair has $x^{-1}y\in F_i$. Thus a set satisfying the displacement condition occupies at most $e^m$ left cosets and at most $e^m$ right cosets of $K_i$.

**Proof.**
Suppose the first claim fails. Retain $\lceil e^m\rceil$ elements and take $x$ uniform on them, independent of $U$ uniform in $V_1$. Reveal $Y=Ux$. Its conditional law given $x$ is uniform on a translate of $V_1$, so

$$
      \mathsf I(x;Y)=\mathsf H(Y)-H(1)\le H(2v)-H(1)=o(m).
$$

Given $Y$, the variables $x$ and $U$ determine each other. Two distinct candidates $x,x'$ give $U^{-1}U'=x(x')^{-1}\in V_2\setminus F_i$. Their signals on $I_i$ therefore have Euclidean distance at least $s-D^{-100}\sqrt d$ by local multiplication. This distance is $(1-o(1))s$. Use the coupled observations<sup>[columns](3_information.md#9_commuting/3_information::def::columns)</sup> with

$$
              \lambda^-=\frac{s}{20\sqrt m},
                  \qquad \lambda^+=\frac{20k^4s}{\sqrt m}.
$$

By [Gaussian](3_information.md#9_commuting/3_information::lem::Gaussian), the nearest mean estimate given $Y,O_{I_i}^-$ has error at most $\lceil e^m\rceil e^{-40m}$. Apply the entropy bound in [calculus](3_information.md#9_commuting/3_information::lem::calculus) to $x$ on its alphabet of size $\lceil e^m\rceil$, with $Y,O_{I_i}^-$ as observations. It gives $\mathsf H(x\mid Y,O_{I_i}^-)=o(m)$. Given $Y$ the bijection between $x$ and $U$ preserves both conditional entropies. Since $\mathsf H(U\mid Y)=\mathsf H(x\mid Y)\ge m-o(m)$, we obtain

$$
                      \mathsf I(U;O_{I_i}^-\mid Y)\ge m-o(m).
$$

On $J_i$ use the corresponding columns of $\pi(Y)$ as reference. Their distance from those of $\pi(U)$ is at most $k^4s+D^{-100}\sqrt d\le2k^4s$, because $\pi(Y)$ approximates $\pi(U)\pi(x)$. The other estimate of [Gaussian](3_information.md#9_commuting/3_information::lem::Gaussian) gives

$$
             \mathsf I(U;O_{J_i}^+\mid Y)
                    \le (2k^4s)^2/(2(\lambda^+)^2)=m/200 .
$$

The difference exceeds $m/10$, contradicting [weights](3_information.md#9_commuting/3_information::lem::weights) and [path](#9_commuting/4_deletion::lem::path). Apply the first assertion to $\mathcal L^{-1}$ to obtain the second. Taking one representative per occupied coset gives the last assertion. $\blacksquare$
