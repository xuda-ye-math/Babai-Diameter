---
namespace: 10_scales/2_mother
imports:
  - ../1_foundations/1_notation.md
  - ../1_foundations/2_displacement.md
  - ../1_foundations/3_classical.md
  - ../2_models/1_window.md
  - ../2_models/7_compression.md
  - ../6_local/1_averages.md
  - ../6_local/2_trace.md
  - 1_parameters.md
---

# A single model for the original group

We use a large domain in the original word metric. Its size as a set may be enormous. Only its logarithmic size enters the dimension estimate.

---

<a id="10_scales/2_mother::def::mother"></a>`def::mother` << [10_scales/1_parameters::as::scales](1_parameters.md#10_scales/1_parameters::as::scales), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [1_foundations/2_displacement::def::regular](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::regular), [1_foundations/2_displacement::def::displacement](../1_foundations/2_displacement.md#1_foundations/2_displacement::def::displacement), [6_local/2_trace::def::trace_gap](../6_local/2_trace.md#6_local/2_trace::def::trace_gap)

**Definition (Original model and cutoff).**
For fixed integers $a,b\ge1$ the data consist of a local unitary model $\pi_*$ of dimension $d_*$ on $B_{P^a}$ and a nonnegative vector $v_*\in\ell^2(G)$, with

$$
\begin{gathered}
 W^{10}\le d_*\le Y^2,\qquad
 \text{error}\le P^{-b},\qquad
 d_*^{-1}|\operatorname{tr}\pi_*(g)|\le1-\gamma_*
 \quad(1\ne g\in B_{P^a}),\qquad
 \gamma_*=10^{-36}/4,\\
 \operatorname{supp}v_*\subset B_{P^5},\qquad
 \|v_*\|\ge P^3,\qquad
 \max_{s\in S}\|(U_s-I)v_*\|\le1.
\end{gathered}
$$

The actions on the two spaces have different roles. Translations on $\ell^2(G)$ are exact on the entire group. The local model controls the number of distinguishable choices made inside its domain.

---

<a id="10_scales/2_mother::prop::prepayment"></a>`prop::prepayment` << [def::mother](#10_scales/2_mother::def::mother), [10_scales/1_parameters::as::scales](1_parameters.md#10_scales/1_parameters::as::scales)

**Proposition (Simultaneous choice of domain and accuracy).**
Under the sequence assumption, for every fixed $a,b$ these data exist at all sufficiently large indices. A single choice works for any prescribed finite list of fixed lower bounds on the two exponents.

**Proof.**
Set $s=P^a$, $k=10^{12}$, and $Z=P^e$ for a fixed positive integer $e$ with $1000e>b+1$. Take $T=sZ^{10k}$ and $q=Z^{1000}$. We have

$$
 S^{Tq^{3000}}\ne G,\qquad h(S^{Tq^{3000}})\le X\le Z
$$

by [slack](1_parameters.md#10_scales/1_parameters::lem::slack), since the radius is a fixed power of $P$. Any nonidentity element normally generates $G$, which has trivial center. Thus [window](../2_models/1_window.md#2_models/1_window::as::window) holds with alphabet $S^T$, local parameter $Z$ and amplification exponent $1000$. Apply [local_model](../2_models/7_compression.md#2_models/7_compression::thm::local_model). On $S^T$ we get separation from every unit scalar by $5\cdot10^{-5}$ at every nonidentity element, error at most $q^{-9}$ and dimension

$$
 d\le100001+2\cdot10^5 Y/\log q\le Z^3.
$$

Use the balls $V_t=S^t$ at local scale $Z$ in [averaging](../6_local/1_averages.md#6_local/1_averages::as::averaging), with input radius $T$ and output radius $s$. The error is at most $Z^{-1000}$. For the [tests](../6_local/2_trace.md#6_local/2_trace::as::tests), the conjugator given by [simultaneous](../1_foundations/3_classical.md#1_foundations/3_classical::lem::simultaneous) hits at least $k/3$ indices and has length at most $n^{4k}\le Z^{4k}$. Thus [trace_gap](../6_local/2_trace.md#6_local/2_trace::thm::trace_gap) gives the required absolute gap, error at most $10Z^{-1000}\le P^{-b}$ and dimension at most $3d$. Repeat the model in direct sum until the dimension first reaches $W^{10}$. This preserves the gap and error. The dimension is at most $W^{10}+3d\le Y^2$ for large indices, independently of the chosen exponents.

For the vector apply [cutoff](../1_foundations/2_displacement.md#1_foundations/2_displacement::lem::cutoff) with $L=Y$ and block size $4P^3$. The logarithmic size condition follows from $X<Y\log2$. The required strict diameter inequality follows from [slack](1_parameters.md#10_scales/1_parameters::lem::slack) since $8YP^3<P^5$ eventually. Take the nonnegative vector before centering. It has norm at least $2P^3$ and the required support and displacement bounds. For a finite list take the maximum of each exponent before making these choices. $\blacksquare$
