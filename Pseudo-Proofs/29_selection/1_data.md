---
namespace: 29_selection/1_data
imports:
  - ../1_foundations/1_notation.md
  - ../7_local/2_trace.md
  - ../8_soluble/1_extraction.md
---

# Selection in a local unitary model

We choose a commuting set from a soluble sample. Its differences must admit tests by centralizers and have small displacement on a prescribed kind of spectral subspace. The spectral subspace and the commuting set are chosen together. The argument uses a bound on the volume of balls even when the logarithm of the order of the ambient group is larger than the parameter controlling the model.

---

<a id="29_selection/1_data::def::selection_data"></a>`def::selection_data` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Definition (Data for selection).**
Write $h(A)=\log|A|$ for a nonempty finite set and $\partial A=A^{-1}A$ for a group subset. We use $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$. Fix $0<\gamma\le1/10$, $C_*\ge1$ and $C_J>0$. Set

$$
       \kappa=\sqrt\gamma/100,\qquad
       \xi=\kappa/100,\qquad j_*=\lceil16/\xi^2\rceil,\qquad
       \beta_j=20^{j_*-j}\quad(0\le j\le j_*).
$$

Take an integer $P\to\infty$, $k=\log P$ and a fixed $D\ge3000\beta_0$. Use positive parameters $W,f,J,\Lambda,\rho,E,R_*$ with

$$
 \begin{gathered}
      1\le J\le k^{C_J},\qquad
      \log k=o(W),\qquad W=o(\log f),\qquad f\to\infty,\\
      JW=o(\log\Lambda),\qquad \log\Lambda=o(\log\rho),
      \qquad\log\rho=o(E),\qquad
      E=o(\log R_*),\qquad \log R_*=o(k)
 \end{gathered}
$$

and $\Lambda,\rho,R_*>1$.

Let $(V_s)$ be increasing balls in a finite group $T$. We assume

$$
                  h(V_{P^D})\le P,\qquad
                  h(V_{R_*})\le C_* f .
$$

On $V_{P^D}$ let $\pi$ be a local unitary model on $\mathcal H=\mathbb C^d$ of error at most $P^{-D}$ and trace gap $\gamma$, with $d\le P^3$ and $\log(2+d/f)=o(W)$.

Let $1\in Y_{\rm in}=Y_{\rm in}^{-1}\subseteq V_1$ generate a soluble group and put $b=h(Y_{\rm in})\ge f/J$. Require either $\log |T|\le P$ or $\operatorname{dl}\langle Y_{\rm in}\rangle=o(k)$. All constants implicit in estimates may depend on fixed parameters, with additional fixed parameters indicated where introduced.

---

<a id="29_selection/1_data::def::selected"></a>`def::selected` << [def::selection_data](#29_selection/1_data::def::selection_data), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Selected data).**
Use the data for selection. Write $\mathcal R(U)=U\otimes\overline U$ for a unitary $U$, acting on $\mathcal H\otimes\overline{\mathcal H}$. The second space is the conjugate Hilbert space. Write $[M,N]_{\rm add}=MN-NM$. Define partial traces by the identity

$$
        \operatorname{tr}(B\operatorname{Tr}_2 A)
               =\operatorname{tr}((B\otimes I)A)
                      \quad(B\in\operatorname{End}(\mathcal H))
$$

and its counterpart with the factors exchanged. They preserve positivity and trace by testing against rank one projections and the identity.

The spectral data consist of an orthogonal projection $R$ on this tensor product with both partial traces at most $3\Lambda^2 I$, and the following operators, for a choice of $\sigma\in[1/\Lambda,2/\Lambda]$,

$$
 \begin{aligned}
       Q&=\operatorname{Tr}_2 R,\qquad
       E_{\rm hi}=\mathbf 1_{[\sigma,\infty)}(Q),\qquad F=I-E_{\rm hi},\\
       \mathcal C(U)&=\|[R,\mathcal R(U)]_{\rm add}\|_2
                       +\|[E_{\rm hi},U]_{\rm add}\|_2 .
 \end{aligned}
$$

For every nonempty $A\subseteq V_\rho$ there must be $A'\subseteq A$ such that

$$
        h(A')\ge h(A)-h_*,\qquad
        \mathcal C(\pi(u))\le e^{-E/100}\sqrt d
                                     \quad(u\in\partial A').
$$

Here $h_*=o(f/k^C)$ for every fixed $C>0$, uniformly in the set $A$. The same spectral data must work for all $A$.

In addition we require a level $a\gg b/W$, a nonempty commuting set $B$, a symmetric set $\mathcal D$ containing $1$, and a family $\mathscr Y$ of one or two nonempty sets, all consisting of $Y_{\rm in}$-words of length at most $\exp(O(W))$. They must satisfy

$$
 \begin{gathered}
    h(B)\ge a,\qquad [B,\mathcal D]=1,\qquad
    \partial B\subseteq\langle\mathcal D\rangle,\qquad
       \partial U\subseteq\mathcal D\quad(U\in\mathscr Y),\\
    \mathcal C(\pi(u))\le e^{-E/100}\sqrt d
                        \quad(u\in B\cup\partial B\cup\mathcal D),\\
    \|(\pi(p)-I)F\|_2\le\kappa\sqrt d\qquad(p\in\partial B).
 \end{gathered}
$$

The $\pi(b')$ for $b'\in B$ must admit diagonal unitary approximations in a common orthonormal basis to operator error at most $P^{-30}$. Finally, for every $p\in\partial B$ and $z\in V_\rho$ with $[z,p]\ne1$ there must be $U\in\mathscr Y$ satisfying

$$
                |U\cap w C_T(z)|<e^{-a}|U|\qquad(w\in T).
$$

---

<a id="29_selection/1_data::lem::prepare"></a>`lem::prepare` << [def::selection_data](#29_selection/1_data::def::selection_data)

**Lemma (Initial reductions).**
We have $W=o(k)$, $f/J\le b\le C_*f$, and for any fixed $r,c>0$,

$$
       k^r d e^{-cW}=o(b),\qquad
       k^r e^{cW}=o(b),\qquad e^{cW}=P^{o(1)} .
$$

There is a symmetric set $Y\subseteq Y_{\rm in}^2$ containing $1$, with $h(Y)\ge(1-o(1))b$ and $\operatorname{dl}\langle Y\rangle=o(k)$.

**Proof.**
The bounds follow from $\log k+\log(2+d/f)=o(W)$, $W=o(\log f)$, the bound on $J$ and $W\le JW=o(k)$. We can take $Y=Y_{\rm in}$ if its group already satisfies the length bound. Under the other allowed condition $\log|T|\le P$, apply [derived_sample](../8_soluble/1_extraction.md#8_soluble/1_extraction::lem::derived_sample) with ambient parameter $P$, size parameter $k$ and base radius one. Its domain and error follow from $D\ge1000$, and $b\ge k^5$ for large $k$. The dimension is at most $P^3=e^{3k}$, and

$$
           \log\big(k^4(2+d/b)\big)
                   \le 4\log k+\log J+\log(2+d/f)=o(W).
$$

The lemma gives the required set of differences with relative loss $O(k^{-2})$ in log size. $\blacksquare$
