---
namespace: 30_exclusion/1_data
imports:
  - ../14_extremum/1_dimension.md
  - ../1_foundations/1_notation.md
  - ../29_selection/10_selection.md
  - ../29_selection/1_data.md
  - ../6_diameter/1_record.md
  - ../7_local/2_trace.md
---

# Local volume and the choice of scales

We work in a nonabelian simple group with balls induced from a larger group. A bound on one ball controls a test for normal generation, even when the order of the simple group is outside the range of the model parameter. Write $h(S)=\log|S|$ and $\partial S=S^{-1}S$ for a nonempty finite group subset. We use $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$.

---

<a id="30_exclusion/1_data::as::environment"></a>`as::environment` << [6_diameter/1_record::as::alternating](../6_diameter/1_record.md#6_diameter/1_record::as::alternating), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap), [29_selection/1_data::def::selection_data](../29_selection/1_data.md#29_selection/1_data::def::selection_data)

**Assumption (A model on the simple group).**
Assume the alternating group bound. Fix $0<t\le10^{-6}$, $0<\gamma\le1/10$, a constant $C_0\ge10^4$ as in [polynomial_sections](../14_extremum/1_dimension.md#14_extremum/1_dimension::lem::polynomial_sections), and an integer

$$
       D\ge\max(3000\beta_0,5C_0+2000),
       \qquad \beta_0=20^{\lceil 16/\xi^2\rceil},\qquad
       \xi=\sqrt\gamma/10000 .
$$

Take integers $P\to\infty$ and put $k=\log P$. Let $L_{\rm ext}$ be finite with increasing balls $(W_r)$, symmetric generating set $1\in\Omega\subseteq W_1$ and a nonabelian simple normal subgroup $T$. Put $C_r=W_r\cap T$. On $C_{P^{D+2}}$ require

$$
            h(C_{P^{D+2}})\le P
$$

and a local unitary model $\pi$ of dimension $d\le P^3$, error at most $P^{-D}$ and trace gap $\gamma$. Constants in the estimates may depend on the fixed parameters.

---

<a id="30_exclusion/1_data::as::window"></a>`as::window` << [as::environment](#30_exclusion/1_data::as::environment)

**Assumption (Volume and a soluble sample).**
Use the preceding environment. Fix real exponents $A,u,v$ with

$$
    0<A\le .7,\qquad A+44t\le u,\qquad
          \max(A+51t,u+2t)\le v<1.
$$

Choose parameters $f>1$, $W>0$ and $J\ge1$ satisfying

$$
 \log f\gg k^{A+80t},\qquad
 \log k+\log(2+d/f)=o(W),\qquad
 JW\le k^{A+7t},\qquad
 h(C_{\lfloor\exp(k^v)\rfloor})\le3f .
$$

Let $Y_{\rm in}$ be symmetric, contain the identity and generate a soluble group. Require

$$
         Y_{\rm in}\subseteq C_{\lfloor\exp(k^u)\rfloor},
         \qquad h(Y_{\rm in})\ge f/J,
$$

and either $\log|T|\le P$ or $\operatorname{dl}\langle Y_{\rm in}\rangle=o(k)$.

---

<a id="30_exclusion/1_data::def::scales"></a>`def::scales` << [as::window](#30_exclusion/1_data::as::window), [29_selection/1_data::def::selection_data](../29_selection/1_data.md#29_selection/1_data::def::selection_data), [29_selection/1_data::def::selected](../29_selection/1_data.md#29_selection/1_data::def::selected)

**Definition (Parameters and selected data).**
Under the window assumptions put $b=h(Y_{\rm in})$ and

$$
 \begin{aligned}
  \log\Lambda &= k^{A+10t}, &
  \log\rho &= k^{A+12t}, &
  E &= k^{A+47t}, &
  \log R_* &= k^{A+49t},\\
  v_0 &=\lceil k^{120}\rceil, &
  R_b&=\lceil e^{4W}\rceil, &
  m&= f/k^{A+16t}, &
  \ell &=\lceil\exp(k^{A+14t})\rceil,\\
  N&=\lceil\exp(k^{A+20t})\rceil, &
  L_1&=\lceil\exp(k^{A+24t})\rceil, &
  \theta&=L_1^{-4}, &
  s&=\sqrt d\exp(-k^{A+25t}),\\
  \zeta&=\exp(-k^{A+32t}), &
  \tau&=\exp(-k^{A+38t}), &
  \varepsilon&=\exp(-k^{A+43t}), &
  \beta&=3\Lambda^2 .
 \end{aligned}
$$

Call a choice of $a_0\ge1$ and selected data<sup>[selected](../29_selection/1_data.md#29_selection/1_data::def::selected)</sup> admissible if the selection parameters are those just given with $C_*=3$, $C_J=1$, the balls are

$$
          V_r=C_{a_0r},\qquad \mathcal V_r=W_{a_0r}
$$

in $T$ and $L_{\rm ext}$ respectively, and

$$
 \begin{gathered}
  a_0\le P,\qquad h(V_{2v_0})-h(V_1)=o(m),\qquad h(V_{R_*})\le3f,\\
  B\cup\mathcal D\cup\bigcup_{U\in\mathscr Y}U\subseteq V_{1/100}.
 \end{gathered}
$$

Selection uses the balls in $T$. We retain the notation of [selected](../29_selection/1_data.md#29_selection/1_data::def::selected), including the level $a$, projection $R$ on $\mathcal H\otimes\overline{\mathcal H}$, spectral projection $E_{\rm hi}$ and $\mathcal C$. We may use $\varepsilon$ as an upper bound for $e^{-E/100}$.

---

<a id="30_exclusion/1_data::lem::choose"></a>`lem::choose` << [def::scales](#30_exclusion/1_data::def::scales), [as::window](#30_exclusion/1_data::as::window)

**Lemma (Selection on an interval of small relative growth).**
There is an admissible choice.

**Proof.**
Consider $n=\lceil k^{A+28t}\rceil$ consecutive intervals of ratio $2v_0$ starting at $\exp(k^{u+t})$. For each left endpoint $r$,

$$
   \log(rR_*^2)
       \le k^{u+t}+O(k^{A+28t}\log k)+2k^{A+49t}=o(k^v) .
$$

Choose the endpoint $a_0$ at which $h(C_{2v_0r})-h(C_r)$ is least. The total increment is at most $3f$, so the minimum is at most $3f/n=o(m)$. We have $a_0\le P$ and the required volume bound through $R_*$. Also $V_{P^D}\subseteq C_{P^{D+2}}$.

The hypotheses of [selection_data](../29_selection/1_data.md#29_selection/1_data::def::selection_data) hold. Indeed $J\le k$, $\log k=o(W)$, $W=o(\log f)$, and

$$
     JW=o(\log\Lambda),\qquad
     \log\Lambda=o(\log\rho),\qquad
     \log\rho=o(E),\qquad E=o(\log R_*),\qquad\log R_*=o(k).
$$

Also $Y_{\rm in}\subseteq V_1$. Use [selection](../29_selection/10_selection.md#29_selection/10_selection::thm::selection) to obtain the selected data. Words on $Y_{\rm in}$ of length $\exp(O(W))$ are in $V_{1/100}$ since $k^u+O(W)=o(\log a_0)$. This gives every required condition. $\blacksquare$

---

<a id="30_exclusion/1_data::lem::sizes"></a>`lem::sizes` << [def::scales](#30_exclusion/1_data::def::scales)

**Lemma (Size comparisons).**
For any admissible choice,

$$
 \begin{gathered}
      a\gg f/(JW),\qquad m=o(a),\qquad
      \log m\gg k^{A+80t},\qquad \log d\gg k^{A+80t},\\
      k^8+(d/R_b) k^2+\log(R_b!)=o(m),\qquad
      2\sqrt{R_b}=o(s),\qquad
      f/\log L_1=o(m),\qquad
      m\log N/(f\log k)\longrightarrow\infty .
 \end{gathered}
$$

**Proof.**
The first bound follows from $a\gg b/W$. The next two follow by the hypotheses on $JW$ and $\log f$. For the dimension, any two different $x,y\in B$ satisfy

$$
   \|\pi(x)-\pi(y)\|
      \ge\|\pi(x^{-1}y)-I\|-P^{-D}
      \ge\sqrt{2\gamma}-P^{-D}
$$

by the trace gap. Approximate these matrices by the common diagonal unitaries to error $P^{-30}$. Partition the unit circle into a fixed number depending on $\gamma$ of arcs of diameter less than $\sqrt{2\gamma}/2$. The arcs at all coordinates together determine the label, so $d\gg_\gamma h(B)\ge a$. Taking logs proves the dimension estimate.

Since $\log(2+d/f)+\log k=o(W)$, we have $d/R_b=o(f/k^C)$ for each fixed $C$. The factorial bound follows from $\log(R_b!)\le R_b\log R_b$ and $W=o(\log m)$. We have $W+\log(\sqrt d/s)=o(\log d)$, giving the comparison with $s$. The last two assertions follow by substitution of the exponents $A+16t$, $A+24t$ and $A+20t$. $\blacksquare$
