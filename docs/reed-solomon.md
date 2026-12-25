# Sharing the address across trees

The [layout proof](many-trees.md) gives one public list of $m$ trees.
For each allowed coalition, most trees hide their root secrets perfectly.
The exceptional trees can depend on the coalition. How can we tolerate
even one exception when the address must stay completely hidden?

Give each tree **a different share of the address**. We will arrange
that any set of exceptional roots can be revealed in full. We also need
every party to compute its answer locally, without first collecting the
shares. A polynomial equality test lets us do this.

For intuition, suppose only one root might be exposed. Hide a bit $b$
as the intercept of a random line $g(Z)=b+cZ$ over a field. At any
fixed nonzero point $z$, the value $g(z)$ is uniform because $c$ is
uniform. Two evaluations recover $b$. If we multiply two such lines,
three evaluations recover the product of the intercepts. The general
construction uses more random coefficients to hide more roots, and
more evaluation points to allow longer products.

The construction in Sections 1–5 is the one used in
[RS.honest_majority](../DPF/RSMain.lean). Section 6 describes a separate
way to reduce evaluation time.

## 1. Parameters and the sharing field

Use base-two logarithms. Take $S\ge\max\{16,N+1,p\}$ sufficiently large
and set

$$
\begin{aligned}
L&=\lfloor\log S\rfloor,& U&=\lfloor\log L\rfloor,&
V&=\lfloor\log U\rfloor+2,\\
a&=2^U,& d&=\left\lfloor\frac{L+U}{U}\right\rfloor,& D&=da.
\end{aligned}
$$

Fix $C$ and assume $2t<p$ and $1/2-t/p\ge (U+1)^{-C}$. Use the layout
for parameter $D$, and put

$$
\ell=\left\lfloor\frac{m}{4D}\right\rfloor.
$$

Two inequalities drive the proof. For each coalition of at most $t$
parties, **at most $\ell$ roots are marked**. Also **$D\ell<m$**,
since $D\ell\le m/4$ and $m>0$. The first inequality buys privacy.
The second leaves enough points for reconstruction after multiplication.

### A field with a binary coordinate system

Choose $r=2^{U+2}=4a$ and a field $K$ of $2^r$ elements. The following
construction supplies this field and all the smaller or larger fields of
binary dimension $2^i$ needed by the layout sampler.

Start with $\mathbb F_2$ and $c=1$. Maintain the property that
$x^2+x=c$ has no solution. Adjoin $u$ satisfying $u^2=u+c$.
The quadratic has no root in the old field, so each new element is
uniquely $x+yu$. For an explicit inverse, multiply it by its conjugate
$x+y+yu$. The product $x(x+y)+cy^2$ is nonzero for a nonzero input.
If $y=0$ this follows from $x\ne0$, and otherwise a zero product would
give $(x/y)^2+x/y=c$. Dividing the conjugate by the product gives
the inverse.

The coefficient of $u$ in $(x+yu)^2+(x+yu)$ is $y^2+y$. Consequently
$cu$ is a valid new distinguished element. Concatenating the binary
coordinates of $x$ and $y$ doubles the dimension and keeps addition
equal to bitwise XOR. Induction gives the required fields. Choose one
coordinate $\pi:K\to\mathbb F_2$ in which the representation of $1$
has a one. This is a binary linear map with $\pi(1)=1$.

### Enough points

Set $T=2^V\le4U$. The layout bounds give

$$
m\le p\,2^{T+128hT+32T},\qquad h\le T.
$$

Thus $\log m\le L+O(U^2)$, while $L<2a$ and $r=4a$. Eventually
$m<2^r$. Choose $m+1$ distinct elements and subtract the first from
all of them. This gives the secret point $0$ and distinct nonzero
public points $z_1,\ldots,z_m$. The binary field construction, the point
selection and the size inequalities are proved in
[BinaryField](../DPF/BinaryField.lean), [RSPoints](../DPF/RSPoints.lean)
and [RSBounds](../DPF/RSBounds.lean).

## 2. Key generation

Choose an alphabet $A\subset K$ of size $a$. Since $Ud>L$, the space
of $d$-digit base-$a$ strings has size $a^d>S$. Number the legal inputs
from $0$ to $N-1$ and reserve $N$ for the zero function. Use the
[base-$a$ encoding](../DPF/DigitBounds.lean) with digits replaced by
their corresponding letters to obtain an injection $E$ into $A^d$.
For secret $(\alpha,\beta)$ let $v=\alpha$ if $\beta=1$ and $v=N$
otherwise.

For each digit $j$, independently draw $\ell$ uniform field elements
$c_{j,1},\ldots,c_{j,\ell}$. Define

$$
g_j(Z)=E(v)_j+\sum_{s=1}^{\ell} c_{j,s} Z^s,\qquad
Y_i=(g_1(z_i),\ldots,g_d(z_i)).
$$

These are Shamir shares, obtained by evaluating low-degree polynomials
as in a Reed–Solomon code. The constant terms are the only places where
the secret enters.

Tree $i$ receives the $dr$-bit root secret $Y_i$. Its task on a public
input $y\in K^d$ is the equality test $[y=Y_i]$. Run the
[single-tree generator](single-tree.md) with independent coins at every
node of every tree. Each party gets its leaf strings in public order.
Even two identical tree layouts use separate coins.

## 3. Local evaluation and perfect correctness

For a public input $x$, define the polynomial

$$
P_x(y)=\prod_{j=1}^d
  \prod_{b\in A\setminus\{E(x)_j\}}
   \frac{y_j-b}{E(x)_j-b}.
$$

All denominators are nonzero. At $E(x)$ every factor is one. At any
other encoded address a mismatching digit supplies a zero factor. Thus
$P_x(E(v))=\beta[x=\alpha]$, including when $v=N$. Its total degree
is $d(a-1)\le D$. At the tree roots we evaluate it on arbitrary field
vectors, where the result need not be a bit.

Now $F_x(Z)=P_x(g_1(Z),\ldots,g_d(Z))$ has degree at most $D\ell<m$.
Its $m$ values $P_x(Y_i)$ determine $F_x(0)$. To see this directly,
the difference of two candidates vanishes at $m$ distinct points.
Each root $z_i$ allows division by $Z-z_i$, lowering the degree by
one and retaining the remaining roots. A nonzero polynomial cannot
have more roots than its degree.

Let $\lambda_i$ be the public interpolation weights at zero, for example

$$
\lambda_i=\prod_{k\ne i}\frac{-z_k}{z_i-z_k}.
$$

Each weight comes from evaluating a polynomial that is one at $z_i$
and zero at all other public points. The preceding uniqueness argument
therefore gives $F_x(0)=\sum_i\lambda_i P_x(Y_i)$.

Party $b$ can compute its own tree answer $B_{b,i}(y)$ from its leaves.
It returns the single bit

$$
\pi\left(\sum_{i=1}^m\lambda_i
      \sum_{y\in K^d}P_x(y) B_{b,i}(y)\right).
$$

Indeed $\bigoplus_b B_{b,i}(y)=[y=Y_i]$ for every random tape. By
linearity, XORing the party outputs leaves just $\pi(F_x(0))$, the
desired point function. No party has to learn $Y_i$ or request another
party's data.

In Lean, [UniPoly](../DPF/UniPoly.lean) proves the degree and root
bounds using Horner evaluation. [RSCode](../DPF/RSCode.lean) applies
them to the evaluation vectors. [Grid](../DPF/Grid.lean) implements
the equality polynomial. [Outer](../DPF/Outer.lean) chooses binary
reconstruction weights directly. This is possible because the bit
$\pi(F_x(0))$ is linear in the polynomial coefficients and is zero
whenever all public values are zero. Hence it factors through the
public evaluations, and a linear functional on their image extends
to all coordinates by extending a basis.

## 4. Perfect privacy of the joint key distribution

Fix a coalition and let $B$ be its marked roots. The layout is public,
so $B$ is fixed before sampling the coefficients. We have $|B|\le\ell$.

**The marked root addresses are jointly uniform.** For one digit,
fix any desired values on $B$ and the prescribed constant at zero.
These are at most $\ell+1$ distinct interpolation conditions. A
polynomial of degree at most $\ell$ achieves them all. For instance,
at a first node $z$ with value $w$, interpolate the remaining data
after replacing each value $w'$ at $z'$ by $(w'-w)/(z'-z)$. If $q$
is the result, use $w+(Z-z)q(Z)$. Induction proves existence.

For a fixed constant term the map from the $\ell$ random coefficients
to the observed values is affine and onto. All fibers have the same
size because they are translates of the kernel of its linear part.
The observed values
are therefore uniform independently of the constant. Independent
digit randomness gives the same conclusion for the entire tuple
$(Y_i)_{i\in B}$.

**The remaining keys cannot reveal the constant terms.** Condition on
all root secrets. Independent tree coins give a product of conditional
view distributions. Each unmarked tree contributes a fixed distribution
independent of its root secret, by the tree privacy induction. The
remaining factors depend only on the marked tuple. Averaging over
that tuple therefore gives exactly the same joint view for every
$(\alpha,\beta)$.

Equivalently, when changing the secret we can interpolate a correction
with the desired constant-term difference and zero values on $B$.
Translate the random coefficients by its nonconstant part. This
permutation keeps all marked addresses fixed. Use the tree privacy
permutation at each unmarked tree. This is the random-tape formulation
in [Shamir](../DPF/Shamir.lean) and [Outer](../DPF/Outer.lean).

## 5. Key length and the 49 percent theorem

The root address now uses $dr$ bits. Since $Ud\le3a$ and eventually
$U\ge12$, we have $4d\le a$. At $J=2U$,

$$
dr=4da\le a^2=2^{2U}\le w_J,\qquad J+1\le2^V.
$$

There is room for all $h$ splits because $h\le(3C+4)V$ and $V=o(U)$.
The [key accounting](../DPF/General.lean) multiplies the maximum length
of one leaf string by the number of leaves **owned by the party** across
the layout. That number is at most $A=4\cdot3^h m/p$. Since $h\le T=2^V$,

$$
\log A\le 2+2h+33T+128hT\le512T^2=2^{2V+9}.
$$

By the [single-tree recurrence](single-tree.md), with $v=V$ here,
a leaf string costs at most $2^{2^{3V+1+h(4V+7)}}$ bits.
Both this length and $A$ are bounded by $2^{2^{3V+10+h(4V+7)}}$.
Multiplying these bounds gives a common per-party limit

$$
2^{2^{3V+11+h(4V+7)}}\le
B_C(S):=2^{2^{(14+11(3C+4))V^2}}.
$$

Since $V=O(\log U)$ and $V^2=o(U)$, we have
$\log B_C(S)=2^{o(U)}=o(\log S)$. In particular for every fixed
integer $n\ge1$ we eventually have $B_C(S)^n\le S$.

Now take any fixed integer $k\ge0$, $1\le p\le N^k$ and
$t=\lfloor49p/100\rfloor$. Use $S=N^{k+2}$. The gap is at least
$1/100$, so $C=1$ works once $U\ge99$. Applying the bound with exponent
$n(k+2)$ gives $B_1(N^{k+2})^n\le N$. The same bound works for all
allowed $p$, including $p=N$ when $k=1$. The result is a **perfectly
correct, perfectly private DPF with $N^{o(1)}$ bits per party**.
The quantifiers and the rounding of $t$ appear in
[FortyNine.subpolynomial](../DPF/FortyNine.lean).

For a budget defined at **every** domain size, let $N_*$ be large enough
for the existence argument and take $b(N)=B_1(\max\{N,N_*\}^{k+2})$.
A larger scale still has room for the actual $N+1$ addresses and $p$
parties. It only changes finitely many values of the bound.
[FortyNine.family](../DPF/FortyNine.lean) makes this choice before the
quantifier over $n$. [FortyNine.bitKeys](../DPF/BitKeys.lean) writes the
keys as bit strings of length $b(N)$ and the randomness as a finite
uniform bit string.

## 6. A polynomial-time variant using one-hot digits

The Lean theorem above concerns key length, correctness and privacy.
The evaluator in Section 3 enumerates $2^{rd}$ possible root addresses.
With the chosen $r$ and $d$ this is superpolynomial in $S$. The
[curve construction](curves.md) controls this cost by using a smaller
field. The following alternative keeps Shamir sharing and changes the
function at the root. The [Lean time proof](runtime.md) uses the same idea with a larger alphabet and fewer digits. It counts all key generation and evaluation work given the public formulas.

For each position $j$ and each letter $b\in A$, share the bit
$[E(v)_j=b]$ as the constant term of an independent polynomial $g_{j,b}$
of degree at most $\ell$. The root secret of tree $i$ is now the array
$Y=(g_{j,b}(z_i))_{j,b}$ of $da$ field elements. Give that tree one
scalar task on the public input $x$,

$$
G_i(x;Y)=\pi\left(\lambda_i\prod_{j=1}^d Y_{j,E(x)_j}\right).
$$

The polynomial in $Z$ obtained by multiplying the selected $g_{j,b}$
has degree at most $d\ell\le D\ell<m$. Its value at zero is the desired
point function. Thus the XOR of the scalar tasks reconstructs the
answer directly. The same marked-root proof applies independently
to all $da$ coordinates.

To see why a **single** recursive tree suffices for this task, write
$Y_{j,b}=\sum_{s=1}^r e_s y_{j,b,s}$ in a binary basis. Then

$$
G_i(x;Y)=\sum_{s_1,\ldots,s_d\in[r]}
   \pi\left(\lambda_i\prod_{j=1}^d e_{s_j}\right)
   \prod_{j=1}^d y_{j,E(x)_j,s_j}.
$$

There are $r^d=2^{(U+2)d}=S^{O(1)}$ terms, each with $d\le w_U$
linear factors. The [split lemma](algebra.md) uses one pair of queries
for the entire sum. The term count increases public evaluation work
without multiplying the number of keys.

Start at $J=U$. The secret has $b_0=dar=O((\log S)^3)$ bits and
$2h\le J$ eventually. Applying the split length recurrence gives

$$
\log(2+b_h)\le O(U)\big(O(U^4)\big)^h=2^{O_C(V^2)}.
$$

Multiplying by the per-party leaf count, at most
$4\cdot3^h m/p=2^{O(U^2)}$, still gives $2^{2^{O_C(V^2)}}$ bits.
For work, the expansion in [Section 5 of the split proof](algebra.md)
costs a factor at most $2^{O(2^j)}$ per term at binary level $j$.
The product along a path is $2^{O(2^U)}=S^{O(1)}$. The initial term
count, the number of tree nodes, the field size and all coordinate
lengths are polynomially bounded in $S$. Field arithmetic, layout
generation, interpolation and the public coefficient computations
therefore fit in polynomial time. This variant retains the asymptotic
key bound, with no claim about the same numerical constant in its
exponent.
