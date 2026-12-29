---
namespace: 28_start/6_models
imports:
  - 1_data.md
  - 3_orbit.md
  - 4_kernel.md
  - 5_trace.md
  - ../1_foundations/1_notation.md
  - ../1_foundations/3_classical.md
  - ../2_models/7_compression.md
  - ../7_local/2_trace.md
---

# Three models for the same orbit

The longest model shortens conjugators. A model at the intermediate radius supplies the trace gap for the moment test, while a smaller dimension bound is available when the log volume is low.

---

<a id="28_start/6_models::def::ranges"></a>`def::ranges` << [28_start/4_kernel::as::stuck](4_kernel.md#28_start/4_kernel::as::stuck), [28_start/1_data::def::setup](1_data.md#28_start/1_data::def::setup), [28_start/3_orbit::def::orbit](3_orbit.md#28_start/3_orbit::def::orbit)

**Definition (Two volume ranges).**
Use a passing pair without a transfer, with orbit group $L$ and word balls $V_s$. Call the range $\log f\le K^{.472}$ low and its complement high. In both ranges

$$
      f\to\infty,\qquad \log f\le K^{.525},
      \qquad h(V_1)\ge(1-o(1))f .
$$

Indeed, use [orbit](3_orbit.md#28_start/3_orbit::lem::orbit), [kernel](4_kernel.md#28_start/4_kernel::lem::kernel) and $Y\subseteq S^{X^2}$ in [failure](1_data.md#28_start/1_data::as::failure).

---

<a id="28_start/6_models::lem::models"></a>`lem::models` << [def::ranges](#28_start/6_models::def::ranges), [1_foundations/1_notation::def::model](../1_foundations/1_notation.md#1_foundations/1_notation::def::model), [7_local/2_trace::def::trace_gap](../7_local/2_trace.md#7_local/2_trace::def::trace_gap)

**Lemma (Orbit models).**
The following local unitary models have operator distance at least $5\cdot10^{-5}$ from each unit scalar at all nonidentity elements of their domains.

1. On $V_{X^{c_2+1000}}$ there is a model of error at most $X^{-1000}$ with $\log(2d_X)=O(K^{.525})$.
2. On $V_{M^a}$ there is a model $\pi_M$ of error at most $M^{-a}$, with absolute trace gap $10^{-36}/4$ and dimension satisfying
   $$
          \log(2+d_M/f)=O(K^{.085}),\qquad
          \log(2d_M)=O(K^{.525}).
   $$
   In the low range we have $\log(2d_M)=O(K^{.472})$.
3. In the low range, on $V_{M_0^{405}}$ there is a model of error at most $M_0^{-1000}$ with $d_0\ll1+f/K^{.473}$.

**Proof.**
For scale $P$, alphabet $J=V_{P^j}$ and integer $c'\ge1000$, write

$$
       H_P=h(V_{P^{j+3000c'}}).
$$

Every test radius $P^{j+3000c'}$ below is at most $X^{a_X}$. By [orbit](3_orbit.md#28_start/3_orbit::lem::orbit) the corresponding ball does not contain $D$, and every nontrivial normal subgroup of $L$ contains $D$ and has trivial centralizer. The alphabet generates $L$. Thus whenever $H_P\le P$, [local_model](../2_models/7_compression.md#2_models/7_compression::thm::local_model) gives the required scalar separation on $J$, error at most $P^{-9c'}$ and dimension $O(1+H_P/\log P)$.

1. **Long radius.** Take $P=X$, $j=c_2+1000$ and $c'=1000$. The volume comparison of [orbit](3_orbit.md#28_start/3_orbit::lem::orbit) and $\nu_B X^{a_X}X^2<X^C$ give

   $$
          H_X\le h(\Sigma^{\nu_B X^{a_X}})\le h(S^{X^C})
                    <\exp(K^{.525})=X^{o(1)}.
   $$

   This proves the first assertion.

2. **Intermediate radius.** Put $P=M$, $j=b$, $c'=c$ from [setup](1_data.md#28_start/1_data::def::setup). With $N=M^{a+1}$ and $s=M^a$ we have $R'=sN^{10m_*}=M^b$. Since $\nu_B<M$, the second growth test gives

   $$
           H_M\le h(\Sigma^{M^{C_R}})\le f\exp(K^{.085})=M^{o(1)}.
   $$

   This provides a model on $V_{R'}$ of error at most $N^{-1000}$ and dimension satisfying the stated bounds, even after a factor of three.

   To obtain the trace gap, consider nonidentity $x_1,\ldots,x_{m_*},z\in V_{R'}$. The image $\theta(\mathcal C)$ generates $D$, with $\Omega$-length at most $X^{C_{\rm soc}/10}$ by the rewriting in [orbit](3_orbit.md#28_start/3_orbit::lem::orbit). For $x\in V_{R'}$ and $u\in\theta(\mathcal C)^{m_*}$ take the corresponding lifts to $B$. Their commutator has radical image in the socle and $Y$-length at most

   $$
            2\nu_B R'+2m_*X^{C_{\rm soc}/10}<Q^{.21}.
   $$

   A nonidentity $[x,u]$ therefore has nontrivial $i$-coordinate, since the orbit belongs to $C_1$ and [slow](3_orbit.md#28_start/3_orbit::lem::slow) applies. The dimension of $T_i$ is at most $X$ by [support](../1_foundations/3_classical.md#1_foundations/3_classical::def::support). By [common](5_trace.md#28_start/5_trace::lem::common) a single conjugator of $\Omega$-length at most $X^{c_2}$ gives $[x_j,z^g]\ne1$ on at least $m_*/24$ indices.

   Apply [shorten](5_trace.md#28_start/5_trace::lem::shorten) to this successful list in the long model. Its domain contains $V_{20(R'+X^{c_2})}$ and $X^{-2000}d_X^{3m_*+1}=o(1)$. The length reduces to

   $$
                O(d_X^{3m_*+1})=M^{o(1)}\le N
   $$

   since $.525<.53$. The list lengths range over a fixed finite set. The ball $V_s$ generates the nontrivial group $L$, $h(V_{R'})\le H_M\le N$ and the dimension on $V_{R'}$ is at most $N^3$. Thus [trace_gap](../7_local/2_trace.md#7_local/2_trace::thm::trace_gap) gives the asserted model with error at most $10N^{-1000}\le M^{-a}$.

3. **Short radius.** In the low range take $P=M_0$, $j=405$ and $c'=1000$. Since $\nu_B M_0^{405+3000\cdot1000}<U$, the first growth test gives $H_{M_0}\le2f=M_0^{o(1)}$. Apply the initial observation with $\log M_0\ge K^{.473}$. $\blacksquare$

---

<a id="28_start/6_models::lem::volume"></a>`lem::volume` << [def::ranges](#28_start/6_models::def::ranges), [28_start/1_data::def::setup](1_data.md#28_start/1_data::def::setup)

**Lemma (Volumes after rescaling).**
For any $1\le s\le e(.46)$ we have

$$
 \begin{aligned}
     h(V_{s e(.47)})&\le2f,&
     h(V_{s M^{500}})&\le M,\\
     h(V_{s M_0^{300}})&\le M_0 &&\text{in the low range}.
 \end{aligned}
$$

**Proof.**
By [orbit](3_orbit.md#28_start/3_orbit::lem::orbit) the corresponding radii in $\Sigma$ are at most $\nu_B$ times these lengths. We have

$$
          \nu_B e(.46)\max\{e(.47),M_0^{300}\}<U,\qquad
          \nu_B e(.46) M^{500}<M^{C_R}.
$$

Use the first growth test with $2f=M_0^{o(1)}$ in the low range. For the intermediate scale use the second test and $f\exp(K^{.085})=M^{o(1)}$ in both ranges. $\blacksquare$
