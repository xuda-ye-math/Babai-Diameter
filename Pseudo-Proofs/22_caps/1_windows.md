---
namespace: 22_caps/1_windows
imports:
  - ../1_foundations/1_notation.md
  - ../7_local/2_trace.md
---

# Two volume bounds on the same system of balls

We use natural logarithms. For a nonempty finite set $A$ write $h(A)=\log|A|$ and $\partial A=A^{-1}A$. Conjugates are $x^g=gxg^{-1}$ and commutators are $[x,y]=xyx^{-1}y^{-1}$. Powers of symmetric sets containing the identity include shorter words.

---

<a id="22_caps/1_windows::def::detection_data"></a>`def::detection_data` << [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Definition (Detection data).**
Consider a sequence with integer $X\to\infty$, $K=\log X$, an integer $P\le X$, and fixed numbers $0<t\le10^{-6}$ and $0<\gamma\le1/10$. Use the parameters

$$
 \begin{gathered}
  \delta=\tfrac12-500t,\qquad W_+=K^{\delta+3.5t},\qquad
  K^{1/4}\le W\le W_+,\qquad D=K^t,\qquad E=WD,\\
  K^{.75+400t}<k,\qquad k=o(\log P),\qquad
  \log f=(1+o(1))k,\qquad
  \mathcal H=W^2D,\qquad
  \mathcal H K^{500t}=o(\min(k,\log P)).
 \end{gathered}
$$

Let $T$ be nonabelian finite simple with $\log|T|\le X$, equipped with increasing balls $V'_a$. A symmetric set $\Omega\subseteq\operatorname{Aut}(T)$ containing $1$ generates a group containing $\operatorname{Inn}(T)$. For a fixed $c_0$ assume

$$
        \omega(V'_a)\subseteq V'_{a+c_0}
        \qquad(\omega\in\Omega,\ a\ge1).
$$

There are integers $b_0\ge1$ and $Q$ with

$$
     b_0\exp(K^{.5+180t})\le Q\le\exp(K^{.5+230t}),
                 \qquad h(V'_Q)\le3f .
$$

For each fixed $c\ge1$ put

$$
 B_c(j)=\left\lceil\exp\!\left(c\big(K^{.5+310t}
       +W_+ K^{800t}(1+\log K)^c\log(2j)\big)\right)\right\rceil .
$$

Suppose $h(V'_{B_c(j)})\ll_c f\sqrt{2j}$ uniformly for integers $1\le j\le\exp(cW_+)$. The implicit constant may also depend on the fixed parameters.

For a sufficiently large fixed constant $C$ take a symmetric set $J_{\rm loc}\subseteq T$ containing $V'_Q$ with

$$
             h(J_{\rm loc}^{\lceil P^C\rceil})\le P.
$$

Use two local unitary models of real trace gap $\gamma$. The short model $\pi$ on $J_{\rm loc}^{\lceil P^C\rceil}$ has dimension $d$ and error at most $P^{-C}$. The long model $\pi_+$ on $V'_{X^C}$ has dimension $d_+$ and error at most $X^{-1000}$. Assume

$$
  \log(2+d/f)=o(WK^{-.2t}),\qquad
  \log(2+d_+/f)\le K^{\delta+2.1t}.
$$

The constant $C$ can be chosen after the fixed parameters and independently of $X$. All estimates using a sufficiently large model domain are for every such fixed $C$ above a fixed threshold.

---

<a id="22_caps/1_windows::def::small_images"></a>`def::small_images` << [def::detection_data](#22_caps/1_windows::def::detection_data)

**Definition (Small images on a common centralizer).**
For a subgroup $H$ write $q_H:H\to H/\operatorname{Rad}H$ for the quotient by its largest soluble normal subgroup. The small image condition is that whenever $1\in Y=Y^{-1}\subseteq V'_Q$ and some $1\ne y\in V'_Q$ centralizes $Y$, then

$$
            h(q_{\langle Y\rangle}(Y))\le \xi,
                  \qquad \xi=\frac{f}{4k^2}.
$$

---

<a id="22_caps/1_windows::def::cap"></a>`def::cap` << [def::detection_data](#22_caps/1_windows::def::detection_data)

**Definition (Volume cap).**
For $1\le b\le Q$ put

$$
 \mathcal A(b)=\max_U h(U\cap V'_b),
$$

where $U$ varies over all soluble subgroups of $T$ and all $C_T(y)$ with $1\ne y\in V'_b$.

---

<a id="22_caps/1_windows::def::windows"></a>`def::windows` << [def::detection_data](#22_caps/1_windows::def::detection_data)

**Definition (Nested windows).**
Use the following radii and parameters,

$$
 \begin{gathered}
   R_l=\lceil\exp(K^{.5+150t})\rceil,\qquad
   R_s=\lceil\exp(WK^{20t})\rceil,\qquad
   r_*=\lceil\exp(WK^{4t})\rceil,\qquad
   v=\lceil\exp(K^{.03t})\rceil,\\
   L=\lceil\exp(EK^{100t})\rceil,\qquad
   \mathcal L_c=E K^{100t(c-1)}\quad(1<c<2),\qquad
   W_g=WK^{-.20t},\qquad \eta=D^{-1}K^{-.10t}.
 \end{gathered}
$$

Nested windows consist of an integer $r_0\ge1$ with $r_0R_l\le Q$, balls $V_a=V'_{r_0a}$, a cap $\Gamma$, an integer $R_0$, and a symmetric set $Y_{\rm in}\subset V_1$ containing $1$. They satisfy

$$
 \begin{gathered}
      fK^{.7t}/(3W)\le\Gamma\le3f,\qquad
      m_0=f/(EK^{5t}),\qquad m_1=\Gamma/(4EK^{5t}),\\
      r_*\le R_0\le\exp(WK^{11t}),\qquad
      h(V_{2vR_0})-h(V_{R_0})\le m_0 K^{-t},\\
      \langle Y_{\rm in}\rangle\text{ soluble},\qquad
             h(Y_{\rm in})\ge(1-o(\eta))\Gamma.
 \end{gathered}
$$

For every soluble subgroup $U\le T$ and every group $U=C_T(y)$ with $1\ne y\in V_{R_l}$ we require

$$
                      h(U\cap V_{R_s})\le\Gamma,\qquad
                      h(U\cap V_{R_l})\le2\Gamma.
$$

In particular the elements whose centralizers are tested may come from the larger ball even in the first bound.

---

<a id="22_caps/1_windows::lem::choose"></a>`lem::choose` << [def::detection_data](#22_caps/1_windows::def::detection_data), [def::cap](#22_caps/1_windows::def::cap), [def::small_images](#22_caps/1_windows::def::small_images), [def::windows](#22_caps/1_windows::def::windows)

**Lemma (Choosing both bounds and a flat interval).**
Suppose the detection data satisfy the small image condition and $\mathcal A(b_0)\ge fK^{.7t}/(3W)$. Then nested windows exist.

**Proof.**
Starting at $b_0$, take $\lceil K^{10t}\rceil$ adjacent intervals of ratio $4R_l^2$. The logarithm of the total ratio is $O(K^{.5+160t})$, so all endpoints are at most $Q$. Since $\mathcal A$ is nondecreasing and at most $3f$, the increase of $\log\mathcal A$ is $O(\log K)$. On some interval $[b_*,R]$ we have $\mathcal A(R)\le 2\mathcal A(b_*)$.

Keep the elements defining the centralizers fixed at the larger radius. More precisely, put

$$
  \mathcal B(a)=\max_U h(U\cap V'_a)
$$

over the soluble subgroups and $U=C_T(y)$ with $1\ne y\in V'_R$. For $b_*\le a\le R$ we have $\mathcal A(b_*)\le\mathcal B(a)\le2\mathcal A(b_*)$. Take $\lceil DK^{10t}\rceil$ adjacent intervals of ratio $2R_s$ starting at $b_*$. The last endpoint is at most $b_*R_l$ since

$$
                 EK^{30t}=o(\log R_l).
$$

In each interval $[b_1,2b_1R_s]$ take $\lceil WK^{10t}\rceil$ adjacent intervals of ratio $2v$ starting at $2b_1r_*$. They end by $2b_1\exp(WK^{11t})$, since the logarithm relative to $2b_1$ is at most $WK^{4t}+O(WK^{10.03t})$.

The number of intervals of ratio $2R_s$ on which $\log\mathcal B$ increases by more than $D^{-1}K^{-5t}$ is $O(DK^{5t})$. The number of inner intervals on which $h(V'_\cdot)$ increases by more than $m_0K^{-t}$ is at most $3fK^t/m_0=3EK^{6t}$. The inner intervals in all the good outer intervals number at least a constant times $EK^{20t}$. Thus both requirements hold together at some $b_1$ and some inner interval. Put

$$
        r_0=2b_1,\qquad \Gamma=\mathcal B(r_0 R_s).
$$

Divide the left endpoint of that inner interval by $r_0$ to obtain $R_0$. We have $r_0 R_l\le R$ and $\mathcal B(r_0R_l)\le2\Gamma$. This proves the required estimates for the balls.

Take a maximizing $U$ at $b_1$ and put $Y=U\cap V'_{b_1}$. Then $h(Y)\ge e^{-D^{-1}K^{-5t}}\Gamma$. If $U$ is soluble use $Y$ as the input. Otherwise $Y$ is centralized by the defining $y\in V'_R$.

By the small image condition some fiber $Y'$ on $Y$ of $q_{\langle Y\rangle}$ has $h(Y')\ge h(Y)-\xi$. The set $\partial Y'$ belongs to $V_1$, has size at least $|Y'|$ and generates a soluble group. Finally

$$
   \frac{\xi}{\eta\Gamma}
       \le \frac{3WD K^{-.6t}}{4k^2}=o(1),\qquad
               D^{-1}K^{-5t}=o(\eta).
$$

Thus we may take $Y_{\rm in}=\partial Y'$ in this case. $\blacksquare$

---

<a id="22_caps/1_windows::lem::comparisons"></a>`lem::comparisons` << [def::detection_data](#22_caps/1_windows::def::detection_data), [def::windows](#22_caps/1_windows::def::windows)

**Lemma (Scale comparisons).**
For nested windows we may use $d\ge f$, $|\log(d/f)|=o(W_g)$ and $d=P^{o(1)}$. We have

$$
 \begin{gathered}
     \log d\sim\log f\sim\log\Gamma\sim k,\qquad
     \Gamma/E\gg f/K,\qquad
     W_g\Gamma/E=o(\eta\Gamma),\\
     \log K=o(W_g),\qquad
     \mathcal L_c=o(\mathcal H),\qquad
     W=o(\mathcal L_c),\qquad
     L^{10}<R_l .
 \end{gathered}
$$

Here $1<c<2$ is fixed. For fixed $1<c<c'<2$ the ratio $\mathcal L_c/\mathcal L_{c'}$ is a negative power of $K$. For all fixed positive $a,b$,

$$
     e^{a\mathcal H}=P^{o(1)},\qquad
       d e^{-bW_g}=o(f/K^a),\qquad e^{aW}=o(f/K^b).
$$

**Proof.**
When $d<f$ use $\lceil f/d\rceil$ copies in direct sum, preserving the model bounds with new dimension at most $2f$. The assumptions give $W_g=o(k)$ and $k=o(\log P)$. The upper bound on $W$ gives $\mathcal H\le K^{1-992t}$, and

$$
           \Gamma/E\ge f K^{.7t}/(3\mathcal H),\qquad
           W_g/(E\eta)=K^{-.1t}.
$$

The assertions about $\mathcal L_c$ and $L$ follow from $\mathcal L_c/\mathcal H\le K^{100t}/W$ and $E\le K^{.5-495.5t}$. The exponential comparisons follow on taking logarithms. $\blacksquare$
