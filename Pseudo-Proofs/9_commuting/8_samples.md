---
namespace: 9_commuting/8_samples
imports:
  - 1_diagonal.md
  - 2_stability.md
  - 4_deletion.md
  - 5_decoding.md
  - 6_phases.md
  - 7_sparsity.md
---

# A stable sample and the last set of columns

Assume the local data<sup>[window](2_stability.md#9_commuting/2_stability::as::window)</sup> with the parameters in [scales](2_stability.md#9_commuting/2_stability::def::scales). All word radii in this module use the balls $V_t$ in $T$. The input coordinates below are fixed once. The output coordinates may then be chosen separately for each new commuting set.

---

<a id="9_commuting/8_samples::def::sample"></a>`def::sample` << [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [2_stability::def::stable](2_stability.md#9_commuting/2_stability::def::stable), [4_deletion::def::threshold_sets](4_deletion.md#9_commuting/4_deletion::def::threshold_sets)

**Definition (Input sample and columns).**
For $M\ge f/(2k^{0.07})$ write $b_0=M/k^{0.014}$. The data consist of a commuting set $B_*\subseteq V_1$ stable with loss $b_0/2$ and $\log|B_*|\ge(1-o(1))M$, an orthonormal input basis, an index set $\mathcal I$, and diagonal unitaries $D_x$ in this basis such that

$$
 \begin{aligned}
   \|\pi(x)-D_x\|_2&\le2\epsilon\sqrt d\qquad(x\in B_*),\\
   \|(\pi(a)-I_d)(I_d-P_{\mathcal I})\|_2
       &\le(2\kappa+o(1))\sqrt d\qquad(a\in\Omega=B_*^{-1}B_*).
 \end{aligned}
$$

Take a sequence $I_0=\mathcal I,\ldots,I_\ell$ with $J_i$, threshold $s$ and sets $F_i,K_i$ as in [path](4_deletion.md#9_commuting/4_deletion::lem::path) and [threshold_sets](4_deletion.md#9_commuting/4_deletion::def::threshold_sets). We also require the following for every nonempty commuting set $Y\subseteq V_{\rho/2}$. There is a subset $Y_*\subseteq Y$ of loss at most $\log 2+d\Lambda^{-8}$ and an output basis with diagonal unitaries $D'_y$ within $2\epsilon\sqrt d$ of $\pi(y)$ in Hilbert–Schmidt norm for $y\in Y_*$. For $y,z\in Y_*$ and $g\in V_\rho$, consider

$$
                         (D'_y-D'_z)\pi(g)P_{\mathcal I}
$$

in these input and output bases. Retaining at most $\exp(k^{0.1035})$ entries per column can give Hilbert–Schmidt error at most $\epsilon\sqrt d$.

---

<a id="9_commuting/8_samples::lem::selection"></a>`lem::selection` << [def::sample](#9_commuting/8_samples::def::sample), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales)

**Lemma (Choosing the sample).**
If $A_0\subseteq V_1$ is pairwise commuting with $M=\log|A_0|\ge f/(2k^{0.07})$, the input sample and columns exist with $B_*\subseteq A_0$.

**Proof.**
Use [restriction](2_stability.md#9_commuting/2_stability::lem::restriction) to get $B\subseteq A_0$ stable with loss $b_0$ and $\log|B|\ge(1-o(1))M$. We have $M\ge f/k^{0.1}$ for large $k$, and $b_0\ge f/(2k^{0.084})$. Choose the simultaneous approximation $D_x^0$ on $B$ by [simultaneous](1_diagonal.md#9_commuting/1_diagonal::lem::simultaneous). Apply [concentration](5_decoding.md#9_commuting/5_decoding::lem::concentration) to obtain the tensor average, its cuts and $B_1$ of loss at most $b_0/4$ from $B$.

On the family indexed by $B_1$ apply [pair_projection](6_phases.md#9_commuting/6_phases::lem::pair_projection) and [records](6_phases.md#9_commuting/6_phases::lem::records). Take their final subset for $B_*$ and their set $A$ for $\mathcal I$. The further loss is at most $\log 2+d\Lambda^{-8}=o(m)$ since $d\le f\exp(k^{0.013})$. It is less than $b_0/4$, so [stable](2_stability.md#9_commuting/2_stability::def::stable) gives the required stability. The resulting $D_x$ have the claimed error by adding the original operator error and the new Hilbert–Schmidt error.

For $x,y\in B_*$, on $I_d-E_0$ the difference $\pi(y)-\pi(x)$ has Hilbert–Schmidt norm at most $(2\kappa+o(1))\sqrt d$, since $I_d-E_0$ is within $\epsilon_3\sqrt d$ of $F$ and the original diagonal approximations satisfy the lower subspace diameter bound. On $E_0-P_{\mathcal I}$ the difference has norm $o(\sqrt d)$ by the phase records. Adding these bounds and multiplying on the left by $\pi(x)^*$ gives the displacement assertion for $a=x^{-1}y$, using one local multiplication. Now choose the sequence by [path](4_deletion.md#9_commuting/4_deletion::lem::path).

For any new $Y$ take its own simultaneous approximation in the original model. All its matrices are in the family of [moments](5_decoding.md#9_commuting/5_decoding::def::moments) since $Y\subseteq V_{\rho/2}$. Repeat the coordinate pair and record choices with the same tensor average and cuts. The size and approximation properties follow as above. Apply [two_bases](7_sparsity.md#9_commuting/7_sparsity::lem::two_bases) to obtain the assertion for every $g\in V_\rho$. The choices for the input have not changed. $\blacksquare$

---

<a id="9_commuting/8_samples::lem::initial"></a>`lem::initial` << [def::sample](#9_commuting/8_samples::def::sample), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [4_deletion::def::threshold_sets](4_deletion.md#9_commuting/4_deletion::def::threshold_sets)

**Lemma (The first centralizer).**
For these data $F_0$ centralizes $\Omega$.

**Proof.**
Take $a\in\Omega$ and $u\in F_0$. Write $P=P_{\mathcal I}$, $A=\pi(a)-I_d$ and $B=\pi(u)-I_d$. Both are normal, so $\|A(I_d-P)\|_2=\|(I_d-P)A\|_2$ and $\|BP\|_2=\|PB\|_2$. We obtain

$$
     \|A-PAP\|_2\le(4\kappa+o(1))\sqrt d,\qquad
     \|BP\|_2\le s .
$$

Since $\|A\|,\|B\|\le2$ this implies

$$
     \|AB-BA\|_2\le4s+(16\kappa+o(1))\sqrt d
                         < \sqrt{2\alpha d}/2 .
$$

The distance of $\pi([a,u])$ from the identity differs from this norm by at most $3D^{-100}\sqrt d$ by local multiplication. The trace gap forces $[a,u]=1$. $\blacksquare$

---

<a id="9_commuting/8_samples::lem::ordinary"></a>`lem::ordinary` << [def::sample](#9_commuting/8_samples::def::sample), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [4_deletion::def::threshold_sets](4_deletion.md#9_commuting/4_deletion::def::threshold_sets)

**Lemma (Diagonal evaluation during deletion).**
Fix $i<\ell$. For each letter $a\in\Omega$ choose $a=x^{-1}y$ with $x,y\in B_*$ and use $D_x^*D_y$ as its diagonal value. Give letters of $F_{i+1}$ the value $I_d$ and use adjoints for formal inverses. If a letter admits several roles, specify the role at each occurrence. For any word $W$ of length $l=O(k)$ in these letters let $D(W)$ be its formal diagonal product. Then

$$
           \|(\pi(W)-D(W))P_{J_i}\|_2\le l(s+7\epsilon\sqrt d).
$$

In particular, when $D(W)=I_d$, this word satisfies the displacement hypothesis of [overlap](4_deletion.md#9_commuting/4_deletion::lem::overlap).

**Proof.**
All letters lie in $V_2$ and all partial products lie in $V_v$ for large $k$. Each $\Omega$ letter costs at most $4\epsilon\sqrt d+D^{-100}\sqrt d$ in Hilbert–Schmidt norm, and each $F_{i+1}$ letter costs at most $s$ on $J_i=I_{i+1}$. Adjoint letters have the same bounds, by unitarity for the distance from the identity on selected columns.

Replace letters in the matrix product from right to left. Each replaced suffix preserves the indicated coordinates and is unitary there. The accumulated local multiplication error is at most $lD^{-100}\sqrt d$, proving the bound. Since $\epsilon\sqrt d=o(s)$ by [path](4_deletion.md#9_commuting/4_deletion::lem::path), the last assertion follows. $\blacksquare$

---

<a id="9_commuting/8_samples::lem::last_columns"></a>`lem::last_columns` << [def::sample](#9_commuting/8_samples::def::sample), [2_stability::as::window](2_stability.md#9_commuting/2_stability::as::window), [2_stability::def::scales](2_stability.md#9_commuting/2_stability::def::scales), [4_deletion::def::threshold_sets](4_deletion.md#9_commuting/4_deletion::def::threshold_sets)

**Lemma (A variable in the final columns).**
Let $Y\subseteq V_{v/20}$ be nonempty and commuting. Fix a word $W$ in one variable and constant letters in $T$, with at most four occurrences of the variable or its inverse in total. For $y\in Y$ write $W_y=W(y)$, using the same word and signs for all labels. Suppose that the sum of the ball radii used for all the letters is at most $v/4$. Then the following hold.

1. There is $Y''\subseteq Y$ of loss at most $2m$ such that $W_x^{-1}W_y\in K_\ell$ for all $x,y\in Y''$.
2. If there are at least $e^{2m}$ distinct values of $W_y$, some pair has $1\ne W_x^{-1}W_y\in F_\ell$.

**Proof.**
We first show that after a loss of $o(m)$, for all remaining pairs

$$
          \|(\pi(W_y)-\pi(W_z))P_{I_\ell}\|_2=o(s).
$$

Use the output choice for $Y$ from [sample](#9_commuting/8_samples::def::sample), at loss $\log 2+d\Lambda^{-8}=o(m)$, and fix a reference label $y_0$ in this choice. Replace the variable occurrences of $W_y$ by those of $W_{y_0}$ from left to right. At any one step the prefix $a$ is fixed and the suffix $g_y$ may depend on $y$. Group the fixed intervening strings into single letters. The difference of the two resulting model matrices on $I_\ell$ is, up to $O(\epsilon\sqrt d)$ in Hilbert–Schmidt norm,

$$
         \pi(a)\big((D'_y)^{\pm1}-(D'_{y_0})^{\pm1}\big)
                  \pi(g_y)P_{I_\ell} .
$$

Indeed the two products at this step have the same prefix and suffix, and the local multiplications cost $O(D^{-100}\sqrt d)$. The suffix is in $V_\rho$. The matrix after the fixed prefix can be approximated by retaining at most $\exp(k^{0.1035})$ entries per column by [sample](#9_commuting/8_samples::def::sample), since $I_\ell\subseteq\mathcal I$. For inverse letters the moduli of all entries are unchanged by conjugating the phase differences.

Record these positions and the real and imaginary parts of the retained entries, of modulus at most two, to accuracy $\epsilon$. For each step the logarithm of the number of possible records is at most

$$
   O\big(d\eta\exp(k^{0.1035})(\log(2d)+k^{0.335})\big)=o(m)
$$

by $|I_\ell|\le\eta d$ and $d/f\le\exp(k^{0.013})$. The additional rounding error is $O(\epsilon\sqrt{d\eta\exp(k^{0.1035})})$. Together with the original errors it is $o(s)$ by [path](4_deletion.md#9_commuting/4_deletion::lem::path). Take a largest class of the combined records. The fixed prefixes are unitary, so summing the at most four differences gives the claim on this class.

1. **Cosets.** Choose $z$ in the resulting class. The values $W_z^{-1}W_y$ lie in $V_v$ and have displacement $o(s)$ on $J_\ell=I_\ell$, by one more local multiplication. By [overlap](4_deletion.md#9_commuting/4_deletion::lem::overlap) they occupy at most $e^m$ left cosets of $K_\ell$. Take a most frequent one. The total loss is at most $m+o(m)\le2m$, and the reference cancels when taking quotients.
2. **A short nontrivial difference.** First retain just one label per distinct value, and apply the common record argument to that sample. At least $\exp(2m-o(m))$ distinct values remain. Normalize at $z$ as in the preceding step and use the $x^{-1}y$ conclusion of [overlap](4_deletion.md#9_commuting/4_deletion::lem::overlap). The resulting quotient is in $F_\ell$ and is nontrivial by distinctness. $\blacksquare$
