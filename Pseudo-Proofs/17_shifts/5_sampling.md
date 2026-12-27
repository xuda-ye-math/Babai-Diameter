---
namespace: 17_shifts/5_sampling
imports: []
---

# Simultaneous averages of a prime power group

A short list of group elements will reproduce the exact invariant projection on most of a weighted family of modules. The list may depend on the modules. Its size depends only on bounds for the exponent and derived length of the group and for the dimensions or orders of the modules.

---

<a id="17_shifts/5_sampling::def::averaged_module"></a>`def::averaged_module`

**Definition (Modules admitting division by a prime).**
For a finite $q$-group $U$, where $q$ is prime, we use right $U$-modules $B$ of two types. They are finite dimensional rational spaces, or finite abelian groups of order coprime to $q$. On the latter, division by a power of $q$ means the inverse of multiplication by that power. The normalized average of any subgroup $D\le U$,

$$
                   e_D=|D|^{-1}\sum_{g\in D}g ,
$$

is a projection onto $B^D$, the subgroup fixed by $D$. Indeed its values are fixed by every element of $D$ and it is the identity on $B^D$. Let the size parameter of $B$ be $\dim B$ for rational spaces and $\log |B|$ for finite abelian groups.

---

<a id="17_shifts/5_sampling::lem::average_step"></a>`lem::average_step` << [def::averaged_module](#17_shifts/5_sampling::def::averaged_module)

**Lemma (One abelian factor).**
Suppose $D$ is a finite $q$-group of exponent at most $\exp J$ with $J>0$, and that the action of $D$ on a module $B$ as above factors through its abelianization. Write $b$ for the size parameter. For $1\le i\le k=\lfloor J/\log q\rfloor$ choose independent uniform $g_i\in D$ and put

$$
      m_i=q^{\lfloor J/(i\log q)\rfloor},\qquad
      H_i=m_i^{-1}\sum_{j=0}^{m_i-1}g_i^j .
$$

Then $\prod_{i=1}^kH_i=e_D$ on $B$ except with probability at most $2b\exp(-J/2)$.

**Proof.**

1. **Detection over fields.**
   For a rational space extend scalars to $\mathbb C$. For a finite module take each primary component $B_p$ separately and extend scalars of $B_p/pB_p$ to an algebraic closure of $\mathbb F_p$. The resulting spaces have total dimension at most $2b$ because $p\ne q$ and each nontrivial cyclic factor contributes at least $\log 2$ to the size parameter. On each space the commuting operators decompose into simultaneous characters, as their orders are powers of $q$ and the corresponding root polynomials are separable.

   For a nontrivial character $\chi$ of order $a$, write $s=\lfloor J/\log a\rfloor$. Then $1\le s\le k$ and $a\mid m_i$ for $i\le s$, since $a$ is a power of $q$. The probability that all of these $g_i$ lie in the kernel is $a^{-s}\le\exp(-J/2)$.

   Outside the union of these failure events, every nontrivial character has some $g_i$ with $\chi(g_i)\ne1$ and $\chi(g_i)^{m_i}=1$. On that character $H_i$ vanishes. All $H_i$ preserve the invariant vectors. This proves the assertion for rational spaces and after reduction modulo each $p$ for a finite module.

2. **Lifting to the finite module.**
   Work on $B_p$ for a successful choice. Write $e_i$ for the full cyclic average over $\langle g_i^{m_i}\rangle$, and $f_i$ for the one over $\langle g_i\rangle$. Then $H_i e_i=f_i$, by averaging first over successive exponents and then over multiples of $m_i$. In detail the $m_i|\langle g_i^{m_i}\rangle|$ consecutive powers so obtained run through the cyclic group with equal multiplicities. The idempotents

   $$
                    P_i=1-e_i+f_i
   $$

   commute with each other and with all $H_j$, since the action is abelian, and $H_iP_i=H_i$. Each detected nontrivial character in the preceding step is killed by at least one $P_i$, because that $e_i$ is one there and $f_i$ is zero.

   Therefore $P=\prod_i P_i$ agrees with $e_D$ modulo $p$. It is idempotent and $Pe_D=e_DP=e_D$, so $P-e_D$ is an idempotent with image in $pB_p$. Its $j$th power has image in $p^jB_p$, hence it is zero. Thus $P=e_D$. Multiplying $\prod_i H_i$ by $P$ leaves it unchanged and gives $e_D$, as desired. $\blacksquare$

---

<a id="17_shifts/5_sampling::lem::simultaneous_average"></a>`lem::simultaneous_average` << [def::averaged_module](#17_shifts/5_sampling::def::averaged_module)

**Lemma (Exact averages on most modules).**
Fix $C\ge1$, $0<\epsilon<1$ and let $W\ge1$. Let $U$ be a finite $q$-group with exponent at most $\exp(CW)$ and derived length at most an integer $1\le d\le CW$. Let $(B_Q)$ be a finite family of the indicated modules with a probability on its indices and each size parameter at most $\exp(CW)$. There is a power $m$ of $q$ depending only on $q,W,C,d,\epsilon$, with

$$
                    \log m\ll_{C,\epsilon} dW\log(2W),
$$

and a list $u_1,\ldots,u_m\in U$ with repetitions allowed, such that on every $B_Q$ except for indices of total mass less than $\epsilon$,

$$
                        \sum_{i=1}^m u_i=m e_U .
$$

**Proof.**

1. **Sampling successive derived groups.**
   Use the subgroups $D=U^{(d-1)},\ldots,U^{(0)}$ in this order. For each, apply [average_step](#17_shifts/5_sampling::lem::average_step) with $J=C_1 W$ to the action of $D$ on $(B_Q)^{D'}$, since $D'$ acts trivially there. Its size parameter is at most that of $B_Q$. Make the same random choices for every $Q$ at each step. With $C_1$ sufficiently large in terms of $C,\epsilon$, the failure probability for a fixed $Q$ in any of the steps is bounded by $2d\exp(CW-J/2)<\epsilon$. Thus some choices work outside a set of mass less than $\epsilon$.

2. **The product of the averages.**
   At each successful step the previous normalized product has image in $(B_Q)^{D'}$ and is the average over $D'$, starting with the identity. Multiplying by the new product gives $e_{D'}e_D=e_D$. At the end expand the products in their given order. They are the normalized sum of a list of elements of $U$, with

   $$
             \log m=d\sum_{i\le J/\log q}\lfloor J/(i\log q)\rfloor\log q
                    \le dJ\sum_{i\le J/\log q}\frac1i
                    \ll_{C,\epsilon} dW\log(2W).
   $$

   The empty product gives a one-element list. $\blacksquare$
