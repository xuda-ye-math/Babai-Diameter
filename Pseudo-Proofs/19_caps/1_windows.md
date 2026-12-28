---
namespace: 19_caps/1_windows
imports:
  - ../1_foundations/1_notation.md
---

# Short models and a commuting test set

Throughout, $h(A)=\log|A|$ for a nonempty finite set, $\partial A=A^{-1}A$, $x^g=gxg^{-1}$ and $[x,y]=xyx^{-1}y^{-1}$. The additive matrix commutator is $[U,V]_{\rm add}=UV-VU$.

---

<a id="19_caps/1_windows::def::windows"></a>`def::windows`

**Definition (Word lengths and error scales).**
For $K\to\infty$ put $e(c)=\lceil\exp(K^c)\rceil$. Take

$$
 \begin{gathered}
 W=K^{.111},\qquad \mathcal L_j=K^{.461+.003(j-1)}\quad(1\le j\le2),\qquad
 \mathcal H=K^{.466},\quad Z_*=K^{.468},\quad\varepsilon=e^{-100Z_*},\\
 r_*=e(.39),\qquad L=e(.464),\qquad
 \rho=\lceil e^{\mathcal L_{1.7}}\rceil,\qquad
 N=\lceil e^{\mathcal L_{1.75}}\rceil,\qquad
 \Lambda=e^{\mathcal L_{1.5}},\\
 p=\lceil\mathcal H/W\rceil=\lceil K^{.355}\rceil,\qquad
 n=\lceil K^{.35}\rceil.
 \end{gathered}
$$

Here $p$ is a trace power and $n$ counts positions in a word.

---

<a id="19_caps/1_windows::def::detection_data"></a>`def::detection_data` << [def::windows](#19_caps/1_windows::def::windows), [1_foundations/1_notation::def::balls](../1_foundations/1_notation.md#1_foundations/1_notation::def::balls), [1_foundations/1_notation::def::norms](../1_foundations/1_notation.md#1_foundations/1_notation::def::norms)

**Definition (Short model).**
Take increasing balls $V_r$ in a finite group $T$, a real number $f$ and a dimension $d$ with

$$
        K^{.471}\le\log f\le K,\qquad
        f\le d\le e^{2K},\qquad \log(d/f)=o(W),\qquad h(V_{4L})\le3f .
$$

On $V_{4L}$ use unitaries $\pi(x)$ preserving identity and inverses exactly. For $x,y,xy$ in this domain and every nonidentity $z$ in the domain assume

$$
       \|\pi(x)\pi(y)-\pi(xy)\|_2\le\varepsilon\sqrt d,\qquad
       \operatorname{Re}\operatorname{tr}\pi(z)\le(1-\gamma)d
$$

for a fixed $0<\gamma\le1/10$. Here $\|\cdot\|_2$ is the unnormalized Hilbert–Schmidt norm. The operator norm will be denoted by $\|\cdot\|$. Write $h_*$ for nonnegative bounds that are $o(f/K^c)$ for every fixed $c>0$. Such bounds may increase by fixed factors, sums or polynomial factors in $K$.

---

<a id="19_caps/1_windows::lem::comparisons"></a>`lem::comparisons` << [def::detection_data](#19_caps/1_windows::def::detection_data)

**Lemma (Scale comparisons).**
For fixed $1\le j<j'\le2$ and fixed $A,B>0$,

$$
 \begin{gathered}
 \log d\sim\log f,\qquad
 \log K=o(W),\qquad W=o(\mathcal L_j),\qquad
 \mathcal L_j=o(\mathcal L_{j'}),\qquad
 \mathcal L_2=o(\mathcal H),\qquad \mathcal H=o(Z_*),\qquad
 Z_*=o(\log f),\\
      d e^{-BW}=o(f/K^A),\qquad e^{A\mathcal H}=o(f/K^B),\qquad
      \varepsilon e^{A\mathcal H}=o(e^{-99Z_*}),\qquad
      r_* e^{AW} N=o(L).
 \end{gathered}
$$

**Proof.**
The powers of $K$ in the first line are strictly ordered. Substitute $\log d=\log f+o(W)$ and compare logarithms for the last line. $\blacksquare$

---

<a id="19_caps/1_windows::def::activity"></a>`def::activity` << [def::detection_data](#19_caps/1_windows::def::detection_data)

**Definition (Centralizer activity).**
In the short model fix a pairwise commuting $B^+$ and put

$$
        b=h(B^+)\ge f/(2K^{.344}),\qquad a=f/K^{.459},\qquad
        \mathcal D^+=\{1\}\cup B^+\cup(B^+)^{-1}\cup\partial B^+
                        \subseteq V_{r_*}.
$$

All $\pi(u)$ for $u\in\mathcal D^+$ are diagonal in a single basis. Require that for $z\in V_{e(.47)}$,

$$
 [z,\partial B^+]\ne1\quad\Longrightarrow\quad
               |B^+\cap w C_T(z)|<e^{-a}|B^+|\qquad(w\in T).
$$

Thus the test for every difference comes from the same set. We have $nb/f\ge K^{.006}/2$.

---

<a id="19_caps/1_windows::lem::inherit"></a>`lem::inherit` << [def::activity](#19_caps/1_windows::def::activity)

**Lemma (Restriction of the test).**
If $U$ is a left translate of a nonempty subset of $B^+$ of log size at least $b-h_*$ and $p_0\in\partial B^+$, then for $z\in V_{e(.47)}$ with $[z,p_0]\ne1$,

$$
               |U\cap w C_T(z)|<e^{-a+h_*}|U|\qquad(w\in T).
$$

**Proof.**
Left translation permutes the left cosets of $C_T(z)$, and the restriction loses at most a factor $e^{h_*}$ in size. $\blacksquare$
