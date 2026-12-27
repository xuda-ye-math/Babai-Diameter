---
namespace: 15_descent/4_tests
imports:
  - ../8_soluble/3_commuting.md
  - ../9_commuting/1_diagonal.md
  - ../13_moments/1_tests.md
  - ../13_moments/3_detection.md
  - ../14_extremum/3_models.md
  - ../14_extremum/4_records.md
  - 1_data.md
  - 3_balls.md
---

# A large centralizer outside a prescribed exceptional set

We test differences in $\mathcal V_z$<sup>[range](1_data.md#15_descent/1_data::def::range)</sup>. At small initial volume, [batch_bounds](3_balls.md#15_descent/3_balls::lem::batch_bounds) already handles all soluble cosets. At large initial volume, failure to find a centralizer at the first threshold yields a stronger soluble estimate on a shorter ball.

---

<a id="15_descent/4_tests::def::tests"></a>`def::tests` << [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range), [14_extremum/4_records::def::action](../14_extremum/4_records.md#14_extremum/4_records::def::action), [15_descent/3_balls::def::batch](3_balls.md#15_descent/3_balls::def::batch)

**Definition (A test interval).**
Use a current pair satisfying the volume requirements. In the smaller range work inside a batch. Assume

$$
                   \log|\Sigma^{\lfloor\exp(k^{.40})\rfloor}|\le2f .
$$

Choose positive integers $t,u,v$ with

$$
 \begin{gathered}
 u=t\lceil k^{20}\rceil,\qquad
 v=t\lceil\exp(k^{.03})\rceil\le\exp(k^{.04}),\\
 f_*=\log|\mathcal V_t|\ge (1-o(1)) f,\qquad
                     \log|\mathcal V_v|=(1+o(1))f_* .
 \end{gathered}
$$

These exist by taking consecutive powers of $\lceil\exp(k^{.03})\rceil$. The initial log size is at least $f-o(f)$ by [errors](1_data.md#15_descent/1_data::lem::errors), the last one is at most $2f$, and there are $\gg k^{.01}$ intervals. Take one with minimum ratio of log sizes.

---

<a id="15_descent/4_tests::lem::coordinate"></a>`lem::coordinate` << [def::tests](#15_descent/4_tests::def::tests), [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range), [14_extremum/3_models::def::scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales)

**Lemma (A model for the retained tests).**
Let $\mathcal N=\mathcal N^{-1}\subseteq\mathcal V_v$ contain $1$ with $\log|\mathcal N|\le f/k^5$. Suppose every $z\in\mathcal V_v\setminus\mathcal N$ satisfies

$$
             \log|C_\Lambda(z)\cap\mathcal V_v|\le f_* k^{-.035}.
$$

There is one coordinate $i$ of $\Lambda$ and a separated model $\Pi_i$ on an inner word ball of $T_i$ such that $\Pi=\Pi_i\circ\operatorname{pr}_i$ is a local model on $\mathcal V_v$ and

$$
 \begin{gathered}
    \ker\operatorname{pr}_i\cap\mathcal V_{v/2}\subseteq\mathcal N,\qquad
      |\operatorname{tr}\Pi(z)|\le (1-\gamma)d
            \quad(z\in\mathcal V_{v/2}\setminus\mathcal N),\\
                 d\to\infty,\qquad \log(2d)=O(k\log k).
 \end{gathered}
$$

For $k>\lambda^{110}$ we may take the ball $B_{i,X^{405}}$ with $d\le h\exp(k^{.012})$.

**Proof.**
Apply [projection](../13_moments/3_detection.md#13_moments/3_detection::lem::projection) with $s=v/2$. In the larger range the projection is to a slow factor. By [slow](../14_extremum/4_records.md#14_extremum/4_records::lem::slow) its image of $\mathcal V_v$ lies in $B_{i,2v}$. Take the model from [models](../14_extremum/3_models.md#14_extremum/3_models::lem::models). In the smaller range the projection of $\mathcal V_v=C_{2v}$ lies in $I_i$ since $2v\le L_0^3$. Take the separated model on its $X^{405}$-ball from [inner](3_balls.md#15_descent/3_balls::lem::inner). In both cases $\log(2d)=O(k+L_k)=O(k\log k)$, using $k>1.9\lambda$.

The selected coordinate has at least $\exp(3f_*/4)$ distinct values on $\mathcal V_t$. Their images in the unitary group are separated by at least $10^{-5}/2$ in operator norm, by applying the model to differences. Packing forces $d\to\infty$. The kernel containment gives the trace gap at the stated points. $\blacksquare$

---

<a id="15_descent/4_tests::lem::second_threshold"></a>`lem::second_threshold` << [def::tests](#15_descent/4_tests::def::tests), [15_descent/1_data::def::range](1_data.md#15_descent/1_data::def::range), [14_extremum/3_models::def::scales](../14_extremum/3_models.md#14_extremum/3_models::def::scales)

**Lemma (The shorter test).**
Under the hypotheses of [coordinate](#15_descent/4_tests::lem::coordinate) there is $z\in\mathcal V_u\setminus\mathcal N$ with

$$
                \log|C_\Lambda(z)\cap\mathcal V_u|> f_*/k^2 .
$$

If $k>\lambda^{110}$, every nonempty subset of $\mathcal V_{8u}$ generating a soluble group has log size less than $f/k^3$.

**Proof.**
Use $\Pi$ and $d$ of [coordinate](#15_descent/4_tests::lem::coordinate). First suppose the asserted centralizer does not exist. Apply [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection) to the balls $\mathcal V_{t y}$ indexed by $y$, taking $W=\log(2d)$. Use the exceptional set $\mathcal N$ intersected with the last ball. We have $tW^6\le u$ since $W=O(k\log k)$, and $u<v/2$. The log sizes are between $f_*$ and $(1+o(1))f_*$. The exceptions have log size at most $f_*/2$.

Indeed $f$ dominates every fixed power of $k$ in either range by [range](1_data.md#15_descent/1_data::def::range). Thus $W^2=o(f_*)$, and $f_*/k^2=o(f_*/W)$. Also $X^{-1000}\le e^{-100W}$ since $d\le X^3$. The kernel containment gives the required trace gap off the exceptions. This verifies [screen](../13_moments/1_tests.md#13_moments/1_tests::as::screen), contradicting part 2 of the detection theorem.

Now suppose $k>\lambda^{110}$. Take

$$
          W=k^{.033},\qquad P_0=\lceil\exp(k^{.02})\rceil,\qquad
          V_y=\mathcal V_{16uP_0 y}.
$$

We have $16uP_0 W^6\le v/2$. Take $\mathcal N\cap V_{W^6}$ as the exceptional set. The same volume and error checks apply with this $W$, using $f_* k^{-.035}=o(f_*/W)$ in the entire interval. Part 1 of [detection](../13_moments/3_detection.md#13_moments/3_detection::thm::detection) gives a state $\rho$ with

$$
       |\operatorname{tr}(\rho\Pi(z))|\le 2e^{-W}\le e^{-k^{.032}}
                      \quad(z\in\mathcal V_{32uP_0}\setminus\mathcal N).
$$

Suppose $\mathcal B\subseteq \mathcal V_{8u}$ generates a soluble group and $\log|\mathcal B|\ge f/k^3$. With $B'=\operatorname{pr}_i\mathcal B$, left translation puts each projection fiber into $\mathcal N$, since $16u\le v/2$. Therefore

$$
 b=\log|B'|\ge f/k^3-f/k^5\ge f/(2k^3),\qquad
               \log\big(k^4(2+d/b)\big)=O(k^{.013}).
$$

Here $d\le h\exp(k^{.012})$ and $f\ge h\exp(-k^{.0095})$. The letters $B'$ belong to $B_{i,16u}$. The separated model through $B_{i,X^{405}}$ covers the requisite radius $16u X^{400}$. Since $b\gg k^5$ and $d\le e^{2k}$, [commuting_sample](../8_soluble/3_commuting.md#8_soluble/3_commuting::thm::commuting_sample) gives a pairwise commuting set $A'$ in the words of length at most $P_0$ over $B'\cup (B')^{-1}\cup\{1\}$ with

$$
     \log|A'|\gg b/\log^2(2+d/b)\gg f/k^{3.026}.
$$

Lift one word per element of $A'$ to $\mathcal V_{8uP_0}$. Greedily keep a maximal subset of lifts for which $x^{-1}y\notin\mathcal N$ for distinct retained lifts $x,y$. A kept point $x$ can exclude only points of $x\mathcal N$, including itself. The retained projections therefore still have log size $\gg f/k^{3.026}$, since $\log|\mathcal N|\le f/k^5$. Their products and differences lie in the single-coordinate model domain. They commute there as group elements, regardless of commutation of their lifts.

Apply [gram](../9_commuting/1_diagonal.md#9_commuting/1_diagonal::cor::gram) with parameter $X$, model $\Pi_i$ and state $\rho$. Its coefficient hypothesis follows from the bound on the lifted differences, as $\Pi=\Pi_i\circ\operatorname{pr}_i$. This bounds the log size by

$$
        O\big((1+d\exp(-2k^{.032}))\log(2d)\big)=o(f/k^{3.026}),
$$

a contradiction. $\blacksquare$
