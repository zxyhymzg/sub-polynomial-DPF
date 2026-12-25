# A three-way split that can be repeated

At a node of the [single tree](single-tree.md), the generator knows a
secret $u$ and the evaluator will later receive a public input $x$. The
generator must choose three new secrets **before** it knows $x$. The
same choice must work for every $x$.

All sums of bits below are XORs. For a vector $z$ and a set of positions
$A$, write $z^A=\prod_{i\in A}z_i$, with $z^\varnothing=1$. Put

$$
w_j=2^{j+1}-1,\qquad D_j=2^j,\qquad k_j=1+\binom{j}{2}.
$$

A level-$j$ function has the form

$$
G(x;u)=\sum_\kappa v_\kappa(x)
  \prod_{i=1}^{w_j}P_{\kappa,i,x}(u),
\qquad \deg_u P_{\kappa,i,x}\le 3.
$$

All descriptions are public. The weights $v_\kappa(x)$ are bits, or
vectors of $R$ bits when we need several outputs at once. We can pad a
short product with factors equal to one. For instance, the equality test
on bit strings is the single product $\prod_i (1+x_i+u_i)$.

**Three-way split lemma.** Given a scalar level-$j$ function with $j\ge2$,
there are three public scalar level-$(j-2)$ functions and a randomized
map $u\mapsto(u_1,u_2,u_3)$ such that

$$
G(x;u)=G_1(x;u_1)+G_2(x;u_2)+G_3(x;u_3)
$$

for every $x$ and every choice of random bits. For each fixed $i$, the
distribution of the **entire** string $u_i$ is identical for all $u$.
If $u$ has $b$ bits, each $u_i$ has at most $3(L'+VV')$ bits, with the
four dimensions defined below.

We first build the split using one polynomial identity. Sections 4 and 5
prove the identity and bound the work needed to expand it. The starting
point is [Ragavan, §9](https://hexagonmath.org/pdf/2612.01006v2#page=81).

## 1. A product of three bits

Take $z_i=P_{i,x}(u)$ and try to compute $z_1z_2z_3$. Define

$$
H_1(z,y)=z_1y_2y_3+z_2y_1y_3+z_3y_1y_2.
$$

Expanding $H_1(z,y+z)+H_1(z,y)$ gives two copies of each mixed term
such as $z_1z_2y_3$, and three copies of $z_1z_2z_3$. Only one copy of
the product survives. Thus any two vectors whose sum is $z$ let us
recover the product by adding the two values of $H_1$, provided that
the coefficients $z_i$ are available.

Two problems remain. First, $z$ depends on the future input $x$.
Second, each summand still uses a secret coefficient such as $z_1$.
We handle the first problem by sharing a list of monomials in $u$.
We handle the second by splitting twice and sharing the coefficients
separately.

## 2. Two queries chosen before evaluation

Write $\mathcal S_d(b)$ for the subsets of $[b]$ of size at most $d$,
and $\mu_d(u)=(u^S)_{S\in\mathcal S_d(b)}$. For example,

$$
\mu_2(u_1,u_2,u_3)=(1,u_1,u_2,u_3,u_1u_2,u_1u_3,u_2u_3).
$$

**Shift identity.** For $z$ of length $w_j$ there is a polynomial

$$
H_j(z,y)=\sum_{|A|\le j} z^A f_{j,A}(y),
\qquad
H_j(z,y+\mu_{k_j}(z))+H_j(z,y)=z^{[w_j]}.
\tag{1}
$$

Each $f_{j,A}$ is homogeneous of degree $D_j$ in the coordinates of
$y$. This means that every term has exactly $D_j$ factors, counting
repetitions. At $j=1$ the unused constant coordinate can be dropped,
giving the example above.

**Generation.** Put

$$
L=|\mathcal S_{3k_j}(b)|,\qquad V=|\mathcal S_{3j}(b)|.
$$

Sample a uniform $L$-bit string $q_0$ and set
$q_1=q_0+\mu_{3k_j}(u)$. Each query alone is uniform for every $u$.

**Evaluation.** Fix one summand $\kappa$ of $G$ and set
$z_i=P_{\kappa,i,x}(u)$. On Boolean inputs we can reduce $u_i^2$ to
$u_i$. Each coordinate of $\mu_{k_j}(z)$ then has degree at most $3k_j$
in $u$, and each $z^A$ in (1) has degree at most $3j$. Collect their
coefficients into a public matrix $\Theta_{\kappa,x}$ and public bits
$d_{\kappa,A,S}(x)$ so that

$$
\mu_{k_j}(z)=\Theta_{\kappa,x}\mu_{3k_j}(u),
\qquad
z^A=\sum_{S\in\mathcal S_{3j}(b)}d_{\kappa,A,S}(x)u^S.
$$

In particular, the two values $\Theta_{\kappa,x}q_a$ sum to the shift
in (1). One pair of queries works for all $x$ and all summands. Define
the public answer function $B$ with $V$ blocks of $R$ bits by

$$
B_S(x;q)=\sum_{\kappa,A}
  v_\kappa(x)d_{\kappa,A,S}(x)f_{j,A}(\Theta_{\kappa,x}q).
$$

Substituting into (1), collecting the coefficient of each $u^S$, and
summing over $\kappa$ gives

$$
G(x;u)=\sum_S u^S\big(B_S(x;q_0)+B_S(x;q_1)\big).
\tag{2}
$$

For $j\ge1$, each degree-$D_j$ monomial in $f_{j,A}$ becomes a product
of $2^j$ linear forms in $q$. Pair consecutive forms to obtain
$2^{j-1}\le w_{j-1}$ quadratic factors. Thus **the whole answer vector
$B$ is a level-$(j-1)$ function** with factors of degree at most two.
The coefficients $u^S$ in (2) still have to be hidden.

## 3. Four queries, three child secrets

Start with $R=1$. Apply (2) to $B$ on each branch $a\in\{0,1\}$ using
fresh independent randomness. The dimensions of this second split are

$$
L'=|\mathcal S_{3k_{j-1}}(L)|,\qquad
V'=|\mathcal S_{3(j-1)}(L)|.
$$

Choose independent uniform $L'$-bit strings $Q_{00},Q_{10}$ and set
$Q_{a1}=Q_{a0}+\mu_{3k_{j-1}}(q_a)$. Let $F(x;Q)$ be the resulting
public answer vector with coordinates indexed by $(S,T)$, one index
from each split. Substituting the second split into the first gives

$$
G(x;u)=\sum_{a,c\in\{0,1\}}
   \langle C_a,F(x;Q_{ac})\rangle,
\qquad (C_a)_{S,T}=u^S q_a^T.
\tag{3}
$$

Here $\langle\cdot,\cdot\rangle$ is the binary dot product. Each $C_a$
is known at generation time. For each of the four queries sample an
independent uniform $VV'$-bit mask $m_{ac}$. The table gives the
coefficient share sent **along with the query** to each child.

| Query | Child 1 | Child 2 | Child 3 |
|---|---|---|---|
| $Q_{00}$ | $m_{00}$ | $m_{00}+C_0$ | |
| $Q_{01}$ | | $m_{01}$ | $m_{01}+C_0$ |
| $Q_{10}$ | $m_{10}+C_1$ | | $m_{10}$ |
| $Q_{11}$ | $m_{11}$ | $m_{11}+C_1$ | |

The string $u_i$ concatenates the records in column $i$. Each record
$(Q,m)$ contributes $\langle m,F(x;Q)\rangle$ to $G_i(x;u_i)$.

**Correctness.** In each row the two coefficient shares add to $C_a$.
Adding the three columns therefore gives (3) for every random tape.

**Privacy.** Any three of the four queries consist of a complete pair
from one branch and a single query from the other. The pair is generated
from a uniform $q_a$ and an independent uniform $Q_{a0}$, so its law is
independent of $u$. Even after fixing both $q_0,q_1$ and the complete
pair, the remaining query is uniform by fresh randomness. This proves
joint privacy of any three queries, hence also of any smaller selection.
Now condition on the parent secret and all query randomness. A child
receives at most one share from each row, and these shares are independent
uniform strings because every row has its own mask. Removing the
conditioning proves privacy of the full column.

**Closure.** Each term of $F$ has the form $v(x)\prod_\ell R_\ell(Q)$,
with at most $w_{j-2}$ quadratic factors. After padding with ones, its
contribution to a column is

$$
\big(\langle m,v(x)\rangle R_1(Q)\big)\prod_{\ell>1}R_\ell(Q).
$$

The first factor has degree at most three in the concatenated secret
$(Q,m)$, and the others have degree at most two. Summing all records in
the column preserves this form. Each child therefore returns to the
original function class at level $j-2$.

**Length.** Each column has at most three records, each with $L'$ query
bits and $VV'$ coefficient bits. This gives $b'\le3(L'+VV')$. Since a
subset of size at most $d$ can be encoded as a sorted list padded with
zeros to length $d$, we have $|\mathcal S_d(b)|\le(b+1)^d$. Substitution
gives $\log(2+b')\le O(j^4)\log(2+b)$. This proves the split lemma
assuming (1).

## 4. Proof of the shift identity

We treat $z$ as Boolean and $y$ as formal variables. In particular,
we retain powers of $y_U$ even when they repeat. Temporarily allow
one coordinate $y_U$ for every subset of the positions, and write
$\delta(z)_U=z^U$. We will bound which coordinates are used.

### Doubling the width

Start with $H_0=y_{\{1\}}$. Its difference under the shift is $z_1$.
Given $H_{j-1}$, put $w=w_{j-1}$ and arrange $2w+1$ positions on a
circle. Let $B_a$ consist of the next $w$ positions after $a$ in cyclic
order. Write $H[B_a]$ for $H_{j-1}$ with both its $z$ positions and
its $y$ indices relabeled by that block. Form

$$
\widetilde H=\sum_a z_a H[B_a]H[B_{a+w}].
$$

The shift adds $z^{B_a}$ to $H[B_a]$. In the difference of
$\widetilde H$, each cross term containing a particular $H[B_b]$
appears twice, once from each position it can occupy in the product.
In both cases its coefficient is the product of the $z$ bits outside
$B_b$, so the two copies cancel. The remaining $2w+1$ terms are all
the product of every $z$ bit. Their sum is the desired product.

This construction doubles the $y$ degree to $D_j$ and keeps the index
size at most $k_{j-1}$. Its $z$ degree can reach $2j-1$. We must bring
that down to $j$.

### Removing the highest degree in $z$

Consider a term $z^A f(y)$ with $\ell=|A|>j$, where $f$ is homogeneous
of degree $D=2^j$. We will add a polynomial unchanged by the shift so
that the coefficient of $z^A$ cancels. The new terms will involve only
proper subsets of $A$ in $z$.

Number the positions in $A$ by $r_i=0,\ldots,\ell-1$. Introduce a formal
variable $T$ and, for a Boolean assignment $s$ on $A$, put

$$
a_s=\sum_{i\in A}s_i T^{r_i},\qquad
V_U(y)=\sum_{i\in A}T^{r_i}y_{U\cup\{i\}},\qquad
M_s y=V(y)+a_s y.
$$

If $z$ agrees with $s$ on $A$, the shift leaves $M_s y$ unchanged.
Indeed $z^{U\cup\{i\}}=z_i z^U$ even when $i\in U$, so the shift in
$V_U$ equals $a_s z^U$ and cancels the shift in $a_s y_U$.

The $2^\ell$ polynomials $a_s$ are distinct. Choose any $D+1$ assignments
to form a set $I$, possible since $\ell>j$. The polynomial
$f(V(y)+Xy)$ has degree at most $D$ in $X$ and leading degree-$D$
coefficient $f(y)$. Interpolate in $X$ at the $a_s$ over the fraction
field $\mathbb F_2(T)$. The degree-$D$ coefficient of the Lagrange
basis polynomial at $a_s$ is $1/\prod_{t\in I,\ t\ne s}(a_s+a_t)$.
Clearing denominators gives

$$
P f(y)=\sum_{s\in I}P_s f(M_s y),
\qquad P=\prod_{\{s,t\}\subseteq I,\ s\ne t}(a_s+a_t),
\qquad P_s=\frac{P}{\prod_{t\in I,\ t\ne s}(a_s+a_t)}.
$$

The product for $P$ uses each unordered pair once. Each $P_s$ is a
polynomial. Let $\nu$ be the least exponent with a nonzero coefficient
in $P$. That coefficient is one. Hence the polynomials

$$
g_s(y)=[T^\nu]\big(P_s f(M_s y)\big)
\qquad\text{satisfy}\qquad
\sum_{s\in I}g_s(y)=f(y).
$$

Let $\chi_s(z)=\prod_{i\in A}(1+z_i+s_i)$, the indicator that $z$
agrees with $s$ on $A$. Replace the original term by

$$
\sum_{s\in I}\big(z^A+\chi_s(z)\big)g_s(y).
\tag{4}
$$

Its difference from the original is $\sum_s\chi_s(z)g_s(y)$. Each
summand vanishes off its assignment and is shift invariant on that
assignment. Thus the desired difference is preserved. Meanwhile
$\chi_s$ has top term $z^A$ with coefficient one, so (4) has $z$ degree
at most $\ell-1$. Its $y$ degree remains $D$ and every $y$ index grows
by at most one position.

Process all terms of degree $2j-1$, then $2j-2$, down to $j+1$.
The $j-1$ passes leave $z$ degree at most $j$ and index size at most
$k_{j-1}+j-1=k_j$. We can now discard unused coordinates. This proves
(1) over the bits, with no extension-field assumption.

## 5. Bounding the number of linear products

The key bound uses the dimensions of the two queries. For a running
time bound we also want to **list** each $f_{j,A}$ as at most
$2^{O(2^j)}$ products of $D_j$ binary linear forms. Simply expanding every
substitution in (4) can lose this bound.

Use nested auxiliary fields $E_j$ of binary dimension $2^{j+1}$.
Start with $E_0=\mathbb F_4$ and take a quadratic extension at every
step. Such an extension exists because $v\mapsto v^2+v$ is additive
with kernel $\{0,1\}$. Choose $c$ outside its image and adjoin a root of
the irreducible polynomial $X^2+X+c$.

**Within one level.** For $j\ge2$, the degree in $T$ of
$P_s f(M_s y)$ is at most

$$
\left(\binom{D+1}{2}+D\right)(\ell-1)<2^{4j}\le |E_j|.
$$

Interpolate in $T$ over $E_j$ and extract $[T^\nu]$. Each $g_s$ is now
a sum of $2^{O(j)}$ terms $c f(My)$ with scalar and matrix over $E_j$.
This is an equality of formal polynomials, so successive matrices can
be composed. Each pass chooses an assignment, an interpolation node and
a subset of $A$ in (4), at most $2^{O(j)}$ choices in all. The cyclic
step has at most $w_j(w_{j-1}+1)^{2(j-1)}$ choices of pivot and two
old coefficient indices. Altogether each $f_{j,A}$ is a sum of at most
$2^{O(j^2)}$ terms

$$
c\,f_{j-1,A'}(M'y)\, f_{j-1,A''}(M''y).
\tag{5}
$$

At $j=1$ the explicit three-bit formula already has this form.

**Between levels.** Allow any binary linear functional $\psi$ on
$E_j$ applied to the output, and binary linear maps into $E_j$ on the
inputs. Expanding $u$ in a binary basis writes $\psi(cuv)$ as a sum of
at most $2^{j+1}$ products of one binary linear functional of $u$ and
one of $v$. Consider one side of (5), say $\chi(f_{j-1,A'}(y'))$.
Write $y'=a+\theta b$ in the quadratic basis over $E_{j-1}$. The
coordinates of $a,b$ are binary linear functions of the original input.
Interpolate $f_{j-1,A'}(a+Xb)$ at $D_{j-1}+1$ distinct points of
$E_{j-1}$, which has $2^{2^j}$ elements. Evaluating at $\theta$ and
applying $\chi$ turns each interpolation weight into part of a binary
linear functional on $E_{j-1}$. Each evaluation therefore has the
required form for the next level.

If $L_j^*$ bounds the number of products for one projected coefficient,
these two steps give

$$
L_0^*=1,\qquad L_j^*\le 2^{O(j^2)}(L_{j-1}^*)^2.
$$

Divide the logarithm by $2^j$ and sum the recurrence. Since
$\sum_{i\ge1} i^2/2^i$ converges, $\log_2 L_j^*=O(2^j)$. Each descent
doubles the number of factors, and the base case is a single linear
form. Restrict the top input to bits and choose $\psi(1)=1$. This gives
the claimed binary expansion.

To list it, enumerate the choices in (5) and the interpolation steps,
composing the maps down to the base case. Even dense matrices have at
most $2^{w_j}$ rows and columns. Constructing the fields by enumeration
and processing the $O(2^j)$ nodes of a product both fit in
$2^{O(2^j)}$ time per product, so the total has the same bound.

## Lean correspondence

* [Shift.tower](../DPF/Shift.lean) proves the Boolean identity.
  [ShiftLower](../DPF/ShiftLower.lean) and
  [ShiftSeries](../DPF/ShiftSeries.lean) eliminate degrees using
  formal series and their first nonzero coefficients. Section 4 writes
  this interpolation argument with cleared denominators.
* [decompose](../DPF/Split.lean) proves (2). Lean permits ordered
  products with repetitions in the monomial lists, still bounded by
  $(b+1)^d$.
* [Gate.correct and Gate.private_view](../DPF/Gate.lean) prove recovery
  and preserve a child's entire key under a permutation of random tapes.
  Child 3 has a zero record for padding.
  [step_exists](../DPF/Closure.lean) proves closure and the length bound.

The running time analysis in Section 5 is a mathematical argument.
The Lean key-size theorem only needs the Boolean identity and the
dimensions of the secrets. Continue with the
[tree privacy and length proof](single-tree.md).
