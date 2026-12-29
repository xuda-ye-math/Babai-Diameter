---
namespace: 28_start/1_data
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../6_diameter/1_record.md
  - ../6_diameter/2_socle.md
  - ../7_local/2_trace.md
  - ../7_local/4_balls.md
  - ../25_comparison/4_restriction.md
---

# Polynomial growth at the first scale

We prove that a fixed power of $X$ suffices either to cover a nonabelian simple group of log order at most $X$ or to reach a prescribed log volume. The argument uses the action on every large factor. It applies before selecting factors by relative dimension.

---

<a id="28_start/1_data::def::setup"></a>`def::setup` << [1_foundations/1_notation::def::scale](../1_foundations/1_notation.md#1_foundations/1_notation::def::scale), [6_diameter/1_record::def::large](../6_diameter/1_record.md#6_diameter/1_record::def::large)

**Definition (Scales for the first growth bound).**
Here $X$ is any large integer, $K=\log X$ and $e(c)=\lceil\exp(K^c)\rceil$. Powers of generating sets at real radii use integer parts. We put $x^g=gxg^{-1}$, $x^E=\{x^g:g\in E\}$ and $[x,y]=xyx^{-1}y^{-1}$. Choose the natural dimension cutoff in the definition of large above the bounded projective degrees of exceptional groups of Lie type<sup>[Wilson](../references.md#references::ref::Wilson)</sup> and all low dimensional exceptions in the classical estimates.

Use $C_{\rm soc}$ from [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small). Fix the integers

$$
 \begin{gathered}
 m_*=10^{12},\qquad c_2=4m_*+C_{\rm soc}+10,\qquad
 a_X=c_2+1000+3001\cdot1000+10,\\
 C_0>100(a_X+C_{\rm soc}+10^4),\qquad
 Q=X^{C_0},\qquad A_*=100C_0+10^4 .
 \end{gathered}
$$

Take $B_*$ from [large_window](../7_local/4_balls.md#7_local/4_balls::lem::large_window) for error $X^{-1000}$ and fix an integer $C>A_*+B_*+10$. The following constants and lengths are local to this proof.

$$
 \begin{gathered}
 a=4C_{\rm soc}+2000,\qquad b=a+10m_*(a+1),\qquad
 c=\max\{1000,\lceil1000(a+1)/9\rceil\},\qquad
 C_R=b+3001c+11,\\
 U=e(.474),\qquad M=e(.53),\qquad M_0=e(.473),\qquad
 \nu_B=\lceil K^2\rceil .
 \end{gathered}
$$

In particular $M^{C_R}=X^{o(1)}$. The exponent $a_X$ is an absolute constant.

---

<a id="28_start/1_data::as::failure"></a>`as::failure` << [def::setup](#28_start/1_data::def::setup), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Assumption (Failure at one polynomial radius).**
Along a sequence $X\to\infty$ let $G$ be nonabelian finite simple with $h(G)\le X$ and let $1\in S=S^{-1}$ generate $G$. Suppose

$$
        \Delta(G,S)>X^C,\qquad \log h(S^{X^C})<K^{.525}.
$$

---

<a id="28_start/1_data::lem::parent"></a>`lem::parent` << [as::failure](#28_start/1_data::as::failure), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Model in the original word metric).**
The group $G$ is large. On $S^{X^{A_*}}$ there is a local unitary model of dimension $d_+\le X^3$ and error at most $X^{-1000}$ such that $\log(2d_+)=O(K^{.525})$. Its absolute trace gap is at least $\gamma=10^{-36}/4$, and its distance from every unit scalar is at least $5\cdot10^{-5}$ at nonidentity elements.

**Proof.**
Small factors have diameter at most $X^{C_{\rm soc}/100}$ by [small](../6_diameter/1_record.md#6_diameter/1_record::lem::small). For the remaining classical group, [comparison](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::comparison) gives $D_0(S)\ge\Delta(G,S)/(200X)>X^{A_*+B_*}$. Use [large_window](../7_local/4_balls.md#7_local/4_balls::lem::large_window) with $R=X^{A_*}$ and $A_t=S^{\lfloor t\rfloor}$. Each word has displacement at most its length by [word_data](../7_local/4_balls.md#7_local/4_balls::def::word_data). Its dimension bound is $O(1+h(S^{X^C})/K)$. This gives all the assertions. $\blacksquare$

---

<a id="28_start/1_data::def::action"></a>`def::action` << [as::failure](#28_start/1_data::as::failure), [25_comparison/4_restriction::def::parts](../25_comparison/4_restriction.md#25_comparison/4_restriction::def::parts), [6_diameter/2_socle::def::socle](../6_diameter/2_socle.md#6_diameter/2_socle::def::socle), [6_diameter/2_socle::def::coordinates](../6_diameter/2_socle.md#6_diameter/2_socle::def::coordinates)

**Definition (Action on all large factors).**
For $H\le G$ use the radical quotient $q_H:H\to H/\operatorname{Rad}H$ and its socle $A_H$. In [parts](../25_comparison/4_restriction.md#25_comparison/4_restriction::def::parts) take dimension threshold one, so $A^+(H)$ is the product of all large socle factors. Write $\alpha_H=\alpha_H^+$ for the conjugation action on it, including permutations, and $P^+(H)$ for the stable derived group of $q_H^{-1}(A^+(H))$.

Call $1\in Y=Y^{-1}$ auxiliary if it generates $H$ and lies in $S^{X^{120}}$. Use its conditional inner generating sets $S_i$ at $Q$. Choose the set $\mathcal C$ lifting socle generators by [base](../6_diameter/2_socle.md#6_diameter/2_socle::lem::base) already at the scale $X^{C_{\rm soc}}$, so it lies in $Y^{X^{C_{\rm soc}/10}}$ and also works at $Q$.

---

<a id="28_start/1_data::def::trial"></a>`def::trial` << [def::action](#28_start/1_data::def::action), [def::setup](#28_start/1_data::def::setup)

**Definition (Growth tests and transfers).**
A current pair consists of $H\le G$ and an auxiliary generating set $Y\subseteq S^{X^2}$ with nontrivial image under $\alpha_H$. Write

$$
   \alpha=\alpha_H,\qquad \Sigma=\alpha(Y),\qquad f=h(\Sigma)>0 .
$$

The pair passes if

$$
       h(\Sigma^U)\le2f,\qquad
       h(\Sigma^{M^{C_R}})\le f\exp(K^{.085}).
$$

A transfer consists of another generating set $Y'$ and a witness $x$ such that

$$
 \begin{gathered}
  1\in Y'=(Y')^{-1}\subseteq Y^{e(.24)},\qquad
  H'=\langle Y'\rangle\le H,\qquad f'=h(\alpha_{H'}Y')\ge f/K^3,\\
  x\in Y^{Q^{1/4}},\qquad \alpha(x)\ne1,\qquad
  [\alpha(x),\alpha(H')]=1 .
 \end{gathered}
$$

Only the length of the new generators enters the next step. We use the witness in a chain in the original group.
