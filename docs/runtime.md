# Polynomial online work with short keys

The [Reed–Solomon decoder](reed-solomon.md) can recover the right bit
by testing every possible tree address. This proves correctness but
requires $2^{rd}$ tests for $d$ field elements of $r$ bits each. The
one-hot construction lets a tree compute its contribution directly.

**Result.** Fix $k\ge0$. For all sufficiently large $N$, simultaneously
for $1\le p\le N^k$, there is a perfectly correct DPF with perfect
privacy against $t=\lfloor49p/100\rfloor$ colluding parties. Its key
length is $N^{o(1)}$ bits per party. In the formula model below,
**generating all keys, evaluating one party's answer and storing the
public formulas** each have a bound of $N^{14(k+2)}$ in the respective
units. Even if we explicitly evaluate all address selectors, the total
cost of sampling the tape, generating all keys and evaluating once at
**every** party is at most $4N^{14(k+2)}$. The exponent is a convenient
upper bound.

This is a **nonuniform** time bound. For given public parameters, the
whole table of Boolean formulas is supplied in advance. Lean bounds
its size and the work of executing the formulas. A uniform
algorithm that constructs the table in polynomial time has yet to be
verified.

## 1. What counts as work

The table contains a generator formula for each possible secret
$(\alpha,\beta)$, party and output key bit. It also contains an evaluator
formula for each party and public input $x$. The dealer privately selects
the row for its secret and runs all its formulas on **one shared tape**
of independent fair bits. Each evaluator reads only its own padded key.
Every possible row is present, so the public table itself is independent
of the chosen secret.

The [interpreter](../DPF/RunFormula.lean) visits a constant, an input bit,
an AND gate or an XOR gate in one step. It always evaluates both children
of a gate. A formula with $q$ leaf occurrences takes exactly $2q-1$
visits. Repeated reads and repeated subexpressions are charged each time.
Generation also pays one unit per random bit. The unit of table size is
a formula node. This accounting treats table indexing and bit access as
direct access and excludes the cost of constructing the table.
Section 5 also counts the work of selecting the rows.

[Online](../DPF/Online.lean) ties these concrete formulas to the DPF.
For every tape the XOR of the answers equals the desired point function.
For any two secrets and any allowed coalition, a permutation of the tape
matches the coalition's entire tuple of generated keys. The size and
privacy claims therefore apply to the same formulas.

## 2. A short expression for each tree

Let $S=N^{k+2}$. Use base-two logarithms and put

$$
U=\lfloor\log\lfloor\log S\rfloor\rfloor,\qquad
V=\lfloor\log U\rfloor+2,\qquad r=2^{U+2}.
$$

The formal proof makes a different parameter choice from the
[one-hot argument in Section 6](reed-solomon.md#6-a-polynomial-time-variant-using-one-hot-digits).
It trades a larger alphabet for fewer factors in each product.

| Parameter | Section 6 | Formal time proof |
|---|---|---|
| Starting level $J$ | $U$ | $\lfloor U/2\rfloor$ |
| Digit count $d$ | $\lfloor(\lfloor\log S\rfloor+U)/U\rfloor$ | $2^J$ |
| Alphabet size $a$ | $2^U$ | $2^{2^{J+3}}$ |

The new alphabet still gives $a^d>S$, enough for $N$ addresses and one
dummy address representing the zero function. The [layout](many-trees.md)
keeps its original degree budget $D$. We only need $d\le D$ because the
new equality test multiplies one factor per digit.

For a hidden address $v$, independently share each indicator
$[E(v)_j=b]$ using a polynomial of degree at most
$\ell=\lfloor m/(4D)\rfloor$, where $m$ is the number of trees.
Write $Y_{j,b}$ for the share of this indicator at tree $i$.
The tree computes

$$
G_i(x;Y)=\varphi_i\left(\prod_{j=1}^d Y_{j,E(x)_j}\right).
$$

Here $\varphi_i$ collects the binary reconstruction weights for tree
$i$. The product polynomial has degree at most $d\ell<m$. At zero it
equals the point function, so XORing the $G_i$ recovers the right bit.
At most $\ell$ marked roots expose shares, and interpolation gives joint
privacy for all those shares just as in the original construction.

To bound the cost, write the first factor in a binary basis
$Y=\sum_s e_s y_s$. For the remaining product $Z$,

$$
\varphi_i(YZ)=\bigoplus_{s=1}^r y_s\,\varphi_i(e_s Z).
$$

Each map $Z\mapsto\varphi_i(e_s Z)$ is again binary linear. Repeating
the argument gives $r^d$ products of $d$ input bits. All products
belong to a **single** root expression and share the same split
randomness. [OneHot](../DPF/OneHot.lean) proves this expansion,
reconstruction and the rank condition for privacy.

## 3. Bounding one recursive tree

The common bound in [TimeScale](../DPF/TimeScale.lean) is

$$
M=\operatorname{cap}(S)=2^{2^{J+128V^2}}.
$$

The key estimate is $M^{c(V+1)+c'}\le S$ eventually for every fixed
pair of natural numbers $c,c'$. Indeed $V^2=o(U)$, so the double
logarithm of the left side is at most $U/2+o(U)$ for positive
exponents. This leaves room to multiply by a fixed power of $M$ at
each of $h\le7V$ rounds.

The $dar$ input bits fit the initial length bound
$dar+1\le 2^{2^{J+6}}$. The root has $r^d\le M$ terms. For the
[shift identity](algebra.md), Lean uses the explicit count

$$
H(j)=(w_j+1)^{j+k_j2^j},\qquad
w_j=2^{j+1}-1,\quad k_j=1+\binom j2 .
$$

This counts ordered products, including repeated factors. The smaller
starting level makes $H(j)\le M$ for every $j\le J$, so this proof
can use the [direct count](../DPF/TermCount.lean) without the more
efficient expansion from the algebra chapter.

At a node with $n$ terms, the [two binary splits](../DPF/FastStep.lean)
give each child at most $b'nH(j)H(j-1)\le nM^3$ terms, where $b'\le M$
is the child secret length. Generating each child coordinate costs at
most $(w_j+1)^{16}\le M^{16}$ formula leaves. The seven random vectors
at the node use at most $7M$ bits in total.

[TimeTree](../DPF/TimeTree.lean) proves by induction that

$$
W(M,h,n)=(n+1)M^{20h+8}
$$

bounds the tape length, the formula size for one generated key bit and
the formula size for one local answer, measured in leaves. At height
zero the evaluator expands the cubic factors on the leaf coordinates.
At a split, substituting the child generator formulas and accounting
for all three tapes costs a factor at most $M^{17}$ over the child
bound. The increase in term count costs at most another $M^3$. The
same allowance covers the XOR of three local answers. At the root,
$W(M,h,M)\le M^{140(V+1)+10}\le S$ eventually.

## 4. From one tree to all keys

[TimeLayout](../DPF/TimeLayout.lean) gives $m\le S^4$ trees and an
outer tape of length $R\le S^5$. Each party owns at most $M$ leaves
in total, with at most $M$ bits per leaf. Thus $b=M^2$ bits suffice
for one padded key.

Each share bit is a constant for a fixed secret plus a parity of tape
bits, costing at most $R+2$ leaves. Write $W=W(M,h,M)$. Substituting
these [share formulas](../DPF/RandomCost.lean) into tree generation and
counting all tapes gives the bound $W(R+2)+R+mW$. Combining the tree
answers costs at most $mW+1$. [TimeMain](../DPF/TimeMain.lean) bounds
both by $q=S^8$. In particular the whole generator uses at most $q$
random bits and each individual formula has at most $q$ leaves.

The [batch count](../DPF/Batch.lean) now gives three bounds.

| Quantity | Bound |
|---|---|
| Sampling the tape and generating all $p$ keys | $q+pb(2q)$ |
| One party answering one query | $2q$ |
| Total nodes in the complete public table | $(2Npb+Np)(2q)$ |

Each is at most $S^{14}$ once $N,p,b\le S$ and $S\ge4$. The table count
includes both payloads at every address and every evaluator input.

Finally $1/2-t/p\ge1/100$ meets the layout condition once $U\ge99$.
For every fixed $n$, the scale estimate gives $M^{2n(k+2)}\le S$, hence
$b^n\le N$. [Time.polynomial](../DPF/PolynomialTime.lean) combines this
limit with the three online bounds for the same key length
$b=\operatorname{cap}(N^{k+2})^2$ and all $1\le p\le N^k$.

## 5. Fixed formulas for all addresses

Suppose the dealer prefers to execute the same instructions for every
secret. For one output bit, let $F_u(w)$ be the formula in row $u$ on
tape $w$. Give the dealer a one-hot input $z$ for the secret and use

$$
\bigoplus_{u\in[N]\times\{0,1\}} z_u F_u(w).
$$

Only the selected row contributes to the result. The interpreter still
visits **every** row. The same construction selects an evaluator with
the one-hot encoding of the query. These selectors act on the external
addresses. Section 2 uses one-hot digits for a different purpose, to
represent the input of a tree compactly.

With $a$ rows of at most $q$ leaves each, the [selector](../DPF/Selectors.lean)
uses at most $a(q+1)+1$ leaves. For $a,q\ge1$ this is at most $3aq$.
Thus the selectors and all formulas together cost at most three times
the table bound from Section 4. Sampling the shared random tape fits
in one more copy of the bound. The outputs agree bit for bit on every
tape, so the original privacy permutation still works after
[numbering the tape bits](../DPF/FixedTape.lean).

[Time.fixedFamily](../DPF/FixedTime.lean) proves this for every positive
domain size. For a fixed $k$ it chooses one cutoff $N_\star$ and uses
$\max(N_\star,N)$ as the scale for small domains. With the same
subpolynomial key budget for every $1\le p\le N^k$, the total cost is at most

$$
4\max(N_\star,N)^{14(k+2)}.
$$

The predicate [Bounded](../DPF/FixedTime.lean) sums the interpreter's
actual node counts for all key bits and all parties. It states exact
reconstruction and joint privacy for those same formulas. The cost
model takes the addresses in one-hot form as input. Constructing this
input from a binary index would require only a comparison with each
possible address.

## 6. A single tree with an honest majority

For any fixed $C$ and sufficiently large $N$, [Time.single](../DPF/TimeSingle.lean)
covers $p\le (U(N)+1)^C$ and **every** threshold $2t<p$. There is no
outer code. A single root compares the hidden address with the query
by taking one product of the selected digit indicators. The dummy
address makes this product zero for every query.

The [single-tree layout](single-tree.md) has height at most
$4(CV+1)+1$. With $S=N$, replace $128$ in the exponent of $M$ by
$128+11(4C+5)$ to pay for this height. The argument in Section 3 still
gives a subpolynomial key and the three bounds in Section 4 are now
at most $N^{14}$. Applying [RunsIn.bounded](../DPF/FixedTime.lean)
also bounds the total with explicit selectors by $4N^{14}$.
