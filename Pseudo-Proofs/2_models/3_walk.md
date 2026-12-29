---
namespace: 2_models/3_walk
imports:
  - 1_window.md
  - 2_selection.md
---

# A symmetric walk with controlled drift and tails

The two inputs of a commutator have correlated conjugators. We use their two marginal laws, together with the distributions of positions along the paths to them, to build a symmetric step law. A single choice of center controls all subsequent walk lengths.

---

<a id="2_models/3_walk::def::paths"></a>`def::paths` << [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric), [2_models/2_selection::def::parameters](2_selection.md#2_models/2_selection::def::parameters), [2_models/2_selection::def::entry](2_selection.md#2_models/2_selection::def::entry), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth)

**Definition (Reweighted paths).**
At a stage with the entry estimates and no drop, fix a successful choice by [selection](2_selection.md#2_models/2_selection::lem::selection), a minimizer $z'$ for $G'$, and laws $\rho_\pm$ as in [uniform_laws](2_selection.md#2_models/2_selection::lem::uniform_laws). Set $x=x_{i-1}$ and $\tau_\pm=\nu_n*\rho_\pm$. Let $\mathcal L$ denote the list of two laws $\tau_+$ and $\tau_+*\delta_{h_{i-1}}$, counting both even if equal.

For each $\tau$ in this list define a path measure $\mathbb P_\tau$ as follows. Start with the geometric walk for $\nu=\nu_{2n}$, with length $J$ and independent letters $s_j$ of law $\sigma$, and use left increments

$$
                 g_0=1,\qquad g_{j+1}=s_{j+1}g_j .
$$

The original path law $\mathbb P_{\rm old}$ has endpoint law $\nu$, since reversing a fixed number of independent letters preserves their joint distribution. Multiply each path probability by $\tau(g_J)/\nu(g_J)$ to obtain a probability measure with endpoint law $\tau$. Define

$$
   \omega_\tau=\frac1{nX^{705}}\mathbb E_\tau\sum_{j=0}^J\delta_{g_j}
             +\left(1-\frac{\mathbb E_\tau(J+1)}{nX^{705}}\right)\nu .
$$

Expectations of path variables with subscript $\tau$ are taken under $\mathbb P_\tau$.

---

<a id="2_models/3_walk::lem::occupation"></a>`lem::occupation` << [def::paths](#2_models/3_walk::def::paths), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric), [2_models/2_selection::def::parameters](2_selection.md#2_models/2_selection::def::parameters)

**Lemma (Occupation and entropy bounds).**
For either $\tau\in\mathcal L$ the path density is at most $2e^{b+X^2}$, and

$$
 D_{\rm KL}(\mathbb P_\tau\Vert\mathbb P_{\rm old})\le b+2X^2,\qquad
 \mathbb E_\tau(J+1)\le nX^{705}.
$$

The measure $\omega_\tau$ is a probability bounded by $5e^{b+X^2}\nu$. For probability laws $p,q$, the relative entropy $D_{\rm KL}(p\Vert q)$ is $\sum p\log(p/q)$ on the support of $p$, interpreted as $+\infty$ if $q$ vanishes there.

**Proof.**
By [walk_bounds](2_selection.md#2_models/2_selection::lem::walk_bounds), $\tau_\pm\le2 e^b\nu$ and right translation by $h_{i-1}$ costs at most $e^{X^2}$. This proves the density and entropy estimates. For $m=\lceil nX^{702}\rceil$ and $b\le X^{700}$,

$$
 \begin{aligned}
   \mathbb P_\tau(J\ge j)&\le\min\{1,2e^{b+X^2}(1-1/(2n))^j\},\\
   \mathbb E_\tau(J+1)&=\sum_{j\ge0}\mathbb P_\tau(J\ge j)
           \le m+4ne^{b+X^2-m/(2n)}\le nX^{705}.
 \end{aligned}
$$

In particular $\mathbb P_\tau(J>nX^{705})\le e^{-X^{704}}$.

Under the original measure, the expected occupation measure is

$$
      \sum_{j\ge0}(1-1/(2n))^j\sigma^{*j}=2n\nu .
$$

The mean bound makes the remaining coefficient of $\nu$ in $\omega_\tau$ nonnegative. Its definition gives total mass one, and the density bound gives

$$
       \omega_\tau\le (4X^{-705}e^{b+X^2}+1)\nu\le 5e^{b+X^2}\nu.
$$

$\blacksquare$

---

<a id="2_models/3_walk::def::step_law"></a>`def::step_law` << [def::paths](#2_models/3_walk::def::paths), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric), [2_models/2_selection::def::parameters](2_selection.md#2_models/2_selection::def::parameters), [2_models/1_window::as::failure](1_window.md#2_models/1_window::as::failure), [2_models/1_window::def::alphabet](1_window.md#2_models/1_window::def::alphabet)

**Definition (Symmetric step law).**
For a law $\rho$ write $L_j(\rho)$ for the law of $x_j^g$ or its inverse, chosen with equal probability after sampling $g\sim\rho$. Put

$$
 \begin{aligned}
 \alpha&=Q^{-1/20},\qquad Z=1+\lambda+4\alpha,\\
 Z\mu&=L_i(\tau_+)+\lambda L_{i-1}(\tau_-)
      +\alpha\sum_{\tau\in\mathcal L}
          \big(L_{i-1}(\tau)+L_{i-1}(\nu_n*\omega_\tau)\big),\\
 A(z)&=\mathbb E_{y\sim\mu}\|\beta_z(y)\|^2 .
 \end{aligned}
$$

Call the first term of $Z\mu$ the principal term. Contributions to expectations include each term's coefficient divided by $Z$.

---

<a id="2_models/3_walk::lem::domination"></a>`lem::domination` << [def::step_law](#2_models/3_walk::def::step_law), [def::paths](#2_models/3_walk::def::paths), [2_models/2_selection::def::energies](2_selection.md#2_models/2_selection::def::energies), [2_models/2_selection::def::parameters](2_selection.md#2_models/2_selection::def::parameters), [2_models/2_selection::def::geometric](2_selection.md#2_models/2_selection::def::geometric)

**Lemma (Conjugation and density).**
Each law of a conjugating parameter in $\mu$ is bounded by $10e^{b+X^2}\nu$ and hence belongs to $\mathcal P_{b'}$. For $1<a<n$, independent $d\sim\nu_a$ and $y\sim\mu$ satisfy

$$
              \operatorname{Law}(dyd^{-1})\le(1-a/n)^{-1}\mu .
$$

**Proof.**
By [occupation](#2_models/3_walk::lem::occupation) the two endpoint laws and $\tau_-$ have densities at most $2e^{b+X^2}$ relative to $\nu$. For the remaining laws use [walk_bounds](2_selection.md#2_models/2_selection::lem::walk_bounds) to get

$$
    \nu_n*\omega_\tau\le5e^{b+X^2}\nu_n*\nu\le10e^{b+X^2}\nu.
$$

These bounds are at most $e^{b'}\nu$ as measures since $b'-b=X^3$. Each parameter law has the form $\nu_n*\rho$ for a probability $\rho$, including the right translate $\tau_+*\delta_{h_{i-1}}$. Conjugating by $d$ inserts an extra left factor $\nu_a$, which is absorbed using $\nu_a*\nu_n\le(1-a/n)^{-1}\nu_n$ from [walk_bounds](2_selection.md#2_models/2_selection::lem::walk_bounds). Inversion commutes with conjugation. $\blacksquare$

---

<a id="2_models/3_walk::lem::translated_minimum"></a>`lem::translated_minimum` << [def::step_law](#2_models/3_walk::def::step_law), [2_models/2_selection::def::parameters](2_selection.md#2_models/2_selection::def::parameters), [2_models/2_selection::def::energies](2_selection.md#2_models/2_selection::def::energies), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window), [def::paths](#2_models/3_walk::def::paths), [2_models/2_selection::def::entry](2_selection.md#2_models/2_selection::def::entry)

**Lemma (Nearly constant minimum over radii).**
Put $c_0=c-\delta/2$. Then

$$
   (1-o(1))G\le Z\min_{\|z\|\le c_0}A(z)
                   \le ZA(z')\le(1+o(1))G.
$$

**Proof.**
We have $\|z'\|\le c-\delta<c_0$. At $z'$ the first two terms together contribute at most $G'$ to $ZA(z')$ by [domination](#2_models/3_walk::lem::domination). Each remaining term contributes at most $\alpha A_{i-1}(b',z')\le\alpha G'/\lambda$. Since $\alpha/\lambda\le Q^{-0.04}$, the [parameters](2_selection.md#2_models/2_selection::def::parameters) of a successful selection yield

$$
          ZA(z')\le(1+4\alpha/\lambda)G'\le(1+o(1))G .
$$

For the lower bound keep only the first two terms. Use the same $d\sim\nu_n$ for their left convolution. Conditional on $d$, orthogonality and invariance under inversion give, for $j=i,i-1$,

$$
       \|\beta_z((x_j^{dg})^{\pm1})\|
             =\|(U_{x_j^g}-I)U_d^*(v+z)\|.
$$

We can therefore test both $\rho_+,\rho_-$ at the same $U_d^*(v+z)$. By [mean_square](2_selection.md#2_models/2_selection::lem::mean_square) and the [entry](2_selection.md#2_models/2_selection::def::entry) estimates,

$$
   \mathbb E_d\|\beta(d)\|^2\le n\mathcal E(v)\le X^{-500}=o(\delta^2).
$$

So except with probability $o(1)$,

$$
      \|U_d^*(v+z)-v\|\le\|z\|+\|\beta(d)\|\le c_0+\delta/2=c.
$$

Thus [uniform_laws](2_selection.md#2_models/2_selection::lem::uniform_laws) gives the bound $G$ conditionally on each such $d$. The excluded paths have probability $o(1)$, and all energies are nonnegative. $\blacksquare$

---

<a id="2_models/3_walk::def::center"></a>`def::center` << [def::step_law](#2_models/3_walk::def::step_law), [2_models/2_selection::def::parameters](2_selection.md#2_models/2_selection::def::parameters), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window)

**Definition (Choice of center).**
Let $z$ minimize $A$ on $\|z\|\le c_0$, with $c_0=c-\delta/2$. Write

$$
  w=v+z,\qquad b_y=(U_y-I)w,\qquad
  F=A(z),\qquad B=\mathbb E_\mu(U_y-I)^*(U_y-I).
$$

---

<a id="2_models/3_walk::lem::drift"></a>`lem::drift` << [def::center](#2_models/3_walk::def::center), [def::step_law](#2_models/3_walk::def::step_law), [2_models/2_selection::def::parameters](2_selection.md#2_models/2_selection::def::parameters), [2_models/1_window::as::window](1_window.md#2_models/1_window::as::window), [def::paths](#2_models/3_walk::def::paths)

**Lemma (Drift and change of center).**
There is a number $t\ge0$ satisfying

$$
 \begin{gathered}
      Bw=-tz,\qquad t\le X^{206}F,\qquad G/3\le F\le2G,\\
      \|\mathbb E_\mu b_y\|\le Q^{-700}\sqrt F,\qquad
      \mathbb E_\mu\|(U_y-I)(z'-z)\|^2=o(F).
 \end{gathered}
$$

**Proof.**
The comparison of $F$ and $G$ follows from [translated_minimum](#2_models/3_walk::lem::translated_minimum) and $1\le Z\le2+o(1)$. Since $A(z)=\langle v+z,B(v+z)\rangle$, the gradient at $z$ is $2Bw$. At an interior minimum $Bw=0$. At a boundary minimum the gradient vanishes on every tangent vector to the sphere, and its inner product with the inward direction $-z$ is nonnegative. Thus $Bw=-tz$ with $t\ge0$, taking $t=0$ in the interior. Expanding the quadratic gives

$$
 o(F)=A(z')-A(z)=2t\langle z,z-z'\rangle+
                  \mathbb E_\mu\|(U_y-I)(z'-z)\|^2.
$$

If $t>0$, then $\|z\|=c_0$ and $\|z'\|\le c_0-\delta/2$, so the first term is at least $tc_0\delta$. This proves both the bound on $t$ and the mean square comparison since $c_0\ge X^{-100}$ and $\delta=X^{-106}$. By symmetry $B=2(I-\mathbb E_\mu U_y)$, whence $\mathbb E_\mu b_y=tz/2$. By [range](2_selection.md#2_models/2_selection::lem::range),

$$
 \frac{\|\mathbb E_\mu b_y\|}{\sqrt F}
   \ll X^{106}\sqrt F
   \ll X^{106}Q^{-1550}\le Q^{-700}.
$$

$\blacksquare$

---

<a id="2_models/3_walk::lem::tails"></a>`lem::tails` << [def::step_law](#2_models/3_walk::def::step_law), [def::center](#2_models/3_walk::def::center), [2_models/2_selection::def::parameters](2_selection.md#2_models/2_selection::def::parameters), [2_models/1_window::def::depth](1_window.md#2_models/1_window::def::depth)

**Lemma (Principal energy and the exceptional steps).**
The terms other than the principal term contribute $o(F)$ to the energy. In addition,

$$
             \mathbb E_\mu\|b_y\|^2\mathbf1_{\{\|b_y\|>10\sqrt F\}}
                           =o(F).
$$

Under the principal term any events of probability $o(1)$ contribute $o(F)$ to its energy.

**Proof.**
At $z'$ the secondary terms together contribute at most

$$
              Z^{-1}\big(o(G')+4\alpha G'/\lambda\big)=o(F)
$$

by the bounds on [parameters](2_selection.md#2_models/2_selection::def::parameters) for a successful choice and [domination](#2_models/3_walk::lem::domination). Changing the center costs $o(F)$ in mean square by [drift](#2_models/3_walk::lem::drift). The triangle inequality in $L^2$ proves the first assertion.

Let $\mathcal B=\{g:\|\beta_{z'}(x_i^g)\|^2>2G'\}$. Since $\tau_+\le2 e^b\nu$ by [walk_bounds](2_selection.md#2_models/2_selection::lem::walk_bounds), a probability $\tau_+(\mathcal B)\ge2e^{b-b'}$ would place the conditional law in $\mathcal P_{b'}$. This would contradict $A_i(b',z')\le G'$. Hence the exception has probability at most $2e^{-X^3}$, and its energy is at most $32e^{-X^3}=o(F)$. Indeed $\log(1/F)\le3X+\log3$ by [range](2_selection.md#2_models/2_selection::lem::range) and [drift](#2_models/3_walk::lem::drift), while $\|v+z'\|\le2$.

The principal displacement at $z'$ outside this exception is at most $\sqrt{2G'}\le3\sqrt F$, also for the inverse. Its energy on any event of vanishing probability is $o(F)$. The same holds at $z$ by the mean square comparison in [drift](#2_models/3_walk::lem::drift), since the principal coefficient $1/Z$ stays bounded below.

A displacement larger than $10\sqrt F$ at $z$ outside the exception requires a change larger than $7\sqrt F$, an event of probability $o(1)$ by Markov's inequality. Adding the secondary energy gives the claimed tail bound. $\blacksquare$
