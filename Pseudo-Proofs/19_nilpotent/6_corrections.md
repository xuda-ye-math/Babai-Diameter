---
namespace: 19_nilpotent/6_corrections
imports:
  - ../1_foundations/1_notation.md
  - 1_filtrations.md
  - 4_trees.md
  - 5_words.md
---

# Correcting letters and counting many layers

A correction in a generating table can prescribe agreement on one small invariant set and fix a long list of other points. We apply these corrections inside one large subtree, leaving the remaining leaves unchanged. The number of attainable classes in a single layer then has a lower bound independent of the number of leaves.

---

<a id="19_nilpotent/6_corrections::def::correctable_tables"></a>`def::correctable_tables` << [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Definition (Simultaneous corrections).**
Let $G$ be a finite soluble permutation group on a finite nonempty set $\Omega$ with invariant probability $\mu$. Fix a partition into individually $G$-invariant nonempty sets $O$ of size at most $R$, where $R\ge2$ is an integer. We use $g|_O$ for restriction and $G_O$ for the image on $O$. Let $S=\bigcup_i D_i$ generate $G$, where each table $D_i$ is symmetric, contains $1$, and generates an abelian subgroup.

Take $0<\kappa<1$ and a positive integer $N_{\rm list}$. Call the tables correctable if the following holds with a uniform constant $C_0$. For each fixed $O$ there is a rule to form lists of at most $N_{\rm list}$ points, beginning with the empty list. At any earlier stage the rule may exclude a subset of mass at most $\kappa/4$, depending on $O$ and the list so far. Any point outside this subset can be appended.

For every list formed in this way, every table $D_i$ and every $s\in D_i$, there is a word in $D_i$ of length at most $R^{C_0}$ agreeing with $s$ as a permutation on the whole of $O$ and fixing all points of the list. The same list rule works for every letter of every table.

---

<a id="19_nilpotent/6_corrections::as::volume_bound"></a>`as::volume_bound` << [def::correctable_tables](#19_nilpotent/6_corrections::def::correctable_tables), [1_foundations/1_notation::def::diameter](../1_foundations/1_notation.md#1_foundations/1_notation::def::diameter)

**Assumption (Support and word volume).**
Use correctable tables, with fixed $\kappa,C_0$. For $X\to\infty$ put $K=\log X$ and $W'=\log R$. Let $t$ be fixed with $0<t\le10^{-6}$, and suppose

$$
 \log K=o(W'),\qquad (W')^2\log(2W')=o(K),\qquad
       f/K^{16}\longrightarrow\infty,\qquad
       N_{\rm list}=\left\lfloor f/K^{15}\right\rfloor.
$$

Every nonidentity $g$ of $S$-length at most $X^{3000}$ moves mass at least $\kappa$. This means $\mu\{y:gy\ne y\}\ge\kappa$. For each fixed $C>0$ and all integers $1\le s\le R$, assume

$$
 \begin{aligned}
 Q_C(s)&=\left\lfloor
          \exp\big(C(K^{.5+310t}+W'\log(2s))\big)\right\rfloor,\\
               \log |S^{Q_C(s)}|&\ll_C f(2s)^{1/2}.
 \end{aligned}
$$

The volume bound is uniform in $s$. The length $Q_C(s)$ is $X^{o(1)}$ uniformly, by the assumptions on $t,W'$.

---

<a id="19_nilpotent/6_corrections::as::cut_data"></a>`as::cut_data` << [def::correctable_tables](#19_nilpotent/6_corrections::def::correctable_tables), [as::volume_bound](#19_nilpotent/6_corrections::as::volume_bound), [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series), [19_nilpotent/4_trees::def::ordered_tree](4_trees.md#19_nilpotent/4_trees::def::ordered_tree), [19_nilpotent/4_trees::def::cut](4_trees.md#19_nilpotent/4_trees::def::cut), [19_nilpotent/5_words::def::assignments](5_words.md#19_nilpotent/5_words::def::assignments)

**Assumption (Groups and trees for counting layers).**
Use the preceding support and volume hypotheses. Take subgroups $F,B\le G$ with $B$ nilpotent and a homomorphism $\pi:F\to B$. Require the following.

- For $u\in F$, its image $\pi(u)$ fixes every point fixed by $u$. For each $O$, the restriction $\pi(u)|_O$ depends only on $u|_O$.
- Every nonidentity $\pi(u)$ with $|u|_S\le X$ moves mass at least $\kappa$.

Use either ordinary trees in $B$, with $H_i=\gamma_i(B)$, or relative trees for one $N\triangleleft B$, with $H_i=N_i$. Set $m=\max(2,\lfloor\log_2 R\rfloor)$. Fix an integer $16m<c\le R$ and suppose $H_{c+1}=1$.

For every integer

$$
                   c-\left\lfloor\frac{c}{8m}\right\rfloor\le r\le c
$$

suppose an ordered tree of weight $c$ with cut at weight $r$ is given. Each leaf has an initial $S$-word in $F$. Use its image by $\pi$ as the group input in $B$, respecting all shared positions. For a relative leaf the image is in $N_1$. The following conditions hold for a fixed $C_1\ge1$.

- Each initial leaf word has length at most $\exp(C_1(K^{.5+310t}+W'))$. Partition all letter occurrences in the ordinary leaves into classes. Each class has one marked letter $s$ in one chosen table. Its occurrences are $s^{\epsilon}$ with specified signs $\epsilon=\pm1$. Linked copies have the same class, with the order and signs reversed for an inverse word. In each class independently replace $s$ by any word in its table, using that word to the indicated sign at every occurrence. Every such substitution must keep each ordinary leaf in $F$.
- The recursive height is $\le C_1\log(2c)$ and every product step has $\prod_i(1+n_i)\le R^{C_1}$.
- The group tree value is nonidentity on some $O$. Either the exponent of $B$ is at most $R$, or there is a prime $p$ such that this restriction has order divisible by $p$ and every multiplicity in the construction is $<p$.

The set $O$ may depend on $r$. The normal subgroup $N$ and series $H_i$ are common to all cuts in the relative case. The letter substitutions can be chosen independently inside the cut and outside it.

---

<a id="19_nilpotent/6_corrections::lem::many_classes"></a>`lem::many_classes` << [def::correctable_tables](#19_nilpotent/6_corrections::def::correctable_tables), [as::volume_bound](#19_nilpotent/6_corrections::as::volume_bound), [as::cut_data](#19_nilpotent/6_corrections::as::cut_data), [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series), [19_nilpotent/4_trees::def::cut](4_trees.md#19_nilpotent/4_trees::def::cut), [19_nilpotent/5_words::def::assignments](5_words.md#19_nilpotent/5_words::def::assignments)

**Lemma (Many classes at one cut).**
For every indicated $r$ there is a set $\mathcal U_r\subseteq F$ such that

$$
 \pi(\mathcal U_r)\subseteq H_r,\qquad
   \log|\{\pi(u)H_{r+1}:u\in\mathcal U_r\}|
                           \ge\kappa N_{\rm list}/2.
$$

All its elements have $S$-length at most $Q_C(c)$ with a uniform fixed $C$.

**Proof.**

1. **Substituted words.** Use the implementing words $W,W_r$ from [short_representatives](5_words.md#19_nilpotent/5_words::prop::short_representatives). Evaluate them in $F$ by substituting the actual leaf words. Applying $\pi$ gives the evaluations in $B$ on which the proposition makes its assertions. The first hypothesis of that proposition, when needed, multiplies the original root by a power prime to $p$, so it preserves nonidentity on the indicated $O$. The exponent hypothesis allows the root scalar one.

   Allow all substitutions in ordinary leaves of the cut by words of length $\le R^{C_0}$ per letter in the prescribed table, agreeing with the original letter on $O$. Keep all other inputs fixed, including the relative leaf if present. Inverses and shared occurrences are treated consistently. The restrictions on $O$ of the actual leaf values do not change since each element preserves $O$. Thus their images also retain their restrictions on $O$.

   The lengths of the substituted words $W,W_r$ in $G$ are at most

   $$
        \exp\big(O_{C_1}(\log(2R)\log(2c))\big)
                R^{C_0}\exp(C_1(K^{.5+310t}+W'))\le Q_C(c)
   $$

   for a fixed $C$. In particular these are at most $X$ for large $X$. Take $\mathcal U_r$ to consist of the actual values of $W_r$ so obtained. Each recorded class $\pi(W_r)H_{r+1}$ determines the image $\pi(W)$ by the last assertion of [short_representatives](5_words.md#19_nilpotent/5_words::prop::short_representatives). This image is nonidentity on $O$, and hence moves mass at least $\kappa$ by the assumption on $\pi$.

2. **Corrections and records.** For every admissible list, choose one correction for each independent letter in the cut, using its marked table. Use that correction or its inverse at every linked occurrence. Thus all ordinary leaves in the cut fix every listed point simultaneously, including after applying $\pi$. The number of expanded leaves of the original bracket tree that may move any one listed point is at most $v=c-r+1$, allowing the relative leaf even when the cut is the whole tree. We have

   $$
                       2m v\le c/4+2m<c .
   $$

   The group $B$ preserves the sets of the partition. Apply [fixed_points](1_filtrations.md#19_nilpotent/1_filtrations::lem::fixed_points) on $B$ to the original bracket tree with the substituted inputs projected by $\pi$. The tree and every integer power of it fix the list. As $H_{c+1}=1$, this holds for $\pi(W)$, which is just such a power.

3. **Retaining classes.** Initially retain all recorded classes. After each step retain only those whose associated image $\pi(W)$ fixes every point so far. At least one class remains for every admissible list, by the simultaneous corrections just established. Each retained class moves mass at least $\kappa$ through its associated image.

   At a stage with fewer than $N_{\rm list}$ points, the subset excluded by the rule has mass at most $\kappa/4$. By averaging the number of moving images, counted with their classes, there is a permitted point moved for at least a proportion $\kappa/2$ of the retained classes. Append that point. After $N_{\rm list}$ steps the initial number of classes must have been at least $(1-\kappa/2)^{-N_{\rm list}}$. This proves the required bound. $\blacksquare$

---

<a id="19_nilpotent/6_corrections::prop::class_bound"></a>`prop::class_bound` << [def::correctable_tables](#19_nilpotent/6_corrections::def::correctable_tables), [as::volume_bound](#19_nilpotent/6_corrections::as::volume_bound), [as::cut_data](#19_nilpotent/6_corrections::as::cut_data), [19_nilpotent/1_filtrations::def::series](1_filtrations.md#19_nilpotent/1_filtrations::def::series)

**Proposition (A bound on the last weight).**
Under the assumptions on $F,B,\pi$ and all the cuts one has $c\ll K^{31}$.

**Proof.**
For each $r$ choose one representative in $\mathcal U_r$ for each class supplied by [many_classes](#19_nilpotent/6_corrections::lem::many_classes). Multiply one independently chosen representative for each $r$, in increasing order. The products are distinct even after projection by $\pi$. Indeed cancel the common prefix of two different choices. At the first differing $r$ their images modulo $H_{r+1}$ differ, and all later factors have images in $H_{r+1}$.

The products in $G$ have $S$-length at most $(1+c)Q_C(c)\le Q_{C'}(c)$ for a fixed $C'$, since $c\le R$. The volume hypothesis now gives

$$
         \frac{\kappa N_{\rm list}c}{16m}
             \le \log |S^{Q_{C'}(c)}|
             \ll f(2c)^{1/2}.
$$

For large $X$ one has $N_{\rm list}\ge f/(2K^{15})$. Dividing and squaring gives $c\ll m^2 K^{30}\ll K^{31}$, since $(W')^2=o(K)$. $\blacksquare$
