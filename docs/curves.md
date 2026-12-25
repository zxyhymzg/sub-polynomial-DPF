# Appendix. Polynomial-time evaluation using curves

The [many-tree construction](many-trees.md) puts one share of a hidden address at each tree root. A simple evaluator sums over all possible root addresses. Its cost depends on the number of field elements in a root address **and** the size of the field.

With Shamir sharing, $m$ trees require at least $m+1$ field elements. When $m\ge p=S^{\Omega(1)}$ and each address has $d=\Theta(\log S/\log\log S)$ coordinates, enumeration of the $q^d$ possibilities is already superpolynomial in $S$. The Shamir proof of short keys does not require a running-time bound.

Here we use the original algebraic geometry code to keep $q$ small while allowing many evaluation points. This gives polynomial-time generation and evaluation in the mathematical construction. The Lean theorem for this variant takes the geometric facts as an explicit hypothesis.

## 1. The alphabet and the number of trees

Let $S\ge\max\{N+1,p,16\}$, with $S$ sufficiently large. All logarithms are base two. Use the exact integer parameters of [DigitBounds.lean](../DPF/DigitBounds.lean).

$$
\begin{aligned}
L&=\lfloor\log S\rfloor, &
U&=\lfloor\log L\rfloor, &
V&=\lfloor\log U\rfloor+2,\\
a&=2^U, &
d&=\left\lfloor\frac{L+U}{U}\right\rfloor, &
D&=da,\\
s&=2^{\lfloor\log(64D)\rfloor+1}, &
q&=s^2, &
r&=\log q .
\end{aligned}
$$

In particular $64D<s\le128D$, even when $64D$ is itself a power of two. Choose $a$ distinct letters $A\subseteq\mathbb F_q$. Since $Ud>L$, we have $a^d>S$. Write the $N$ legal addresses and one dummy address in base $a$, using $d$ digits and replacing each digit by the corresponding letter. Denote this injection by $E$.

Suppose $2t<p$ and $1/2-t/p\ge (U+1)^{-C}$ for fixed $C$. Take the public list of $n_h$ trees from the [layout proof](many-trees.md) with parameter $D$. Choose the least integer $e\ge1$ such that

$$
m=(s-1)s^e-1\ \ge n_h .
$$

Repeat the list cyclically to obtain $m$ trees. Each entry occurs at most $\lceil m/n_h\rceil\le 2m/n_h$ times. Thus a marked fraction at most $1/(16D)$ in the original list gives at most $m/(8D)$ marked roots in the new list. Each party holds at most $4\cdot3^h m/p$ leaves. Repeated layouts use fresh independent randomness.

## 2. Two properties of the outer code

At level $e$ of the Garcia–Stichtenoth tower over $\mathbb F_{s^2}$, the genus is $g\le s^e$. There are $m+1$ distinct finite rational points $P_0,\ldots,P_m$ and a separate point $P_\infty$. We use $P_0$ for the secret and $P_i$ for tree $i$. These are the tower parameters given by [Guo and Ron-Zewi, §5.2](https://zeyuguo.bitbucket.io/papers/BTT.pdf#page=26), with their $r$ denoted here by $s$.

Write $\mathcal L(bP_\infty)$ for the vector space of functions allowed a pole only at $P_\infty$, of order at most $b$. It contains the constants. Pole orders add under multiplication, so a product of $D$ functions from $\mathcal L(\ell P_\infty)$ belongs to $\mathcal L(D\ell P_\infty)$. This plays the same role as a degree bound for ordinary polynomials.

Set

$$
k=\left\lfloor\frac{m}{4D}\right\rfloor,\qquad
\ell=2s^e+k.
$$

We have $2g+k\le\ell$ and

$$
D\ell \le \frac{2D(m+1)}{s-1}+\frac m4
       \le \frac{2(m+1)}{63}+\frac m4 < m .
$$

The following consequences explain the choice of $\ell$.

**Privacy at any $k$ trees.** Let $T\subseteq[m]$ have size $z\le k$. Evaluate a function from $\mathcal L(\ell P_\infty)$ at $P_0$ and at the points indexed by $T$. The kernel is

$$
\mathcal L\left(\ell P_\infty-P_0-\sum_{i\in T} P_i\right).
$$

The smaller divisor has degree $\ell-1-z\ge 2g-1$. For both divisors the dimension is therefore the degree plus $1-g$ by [Riemann–Roch](https://zeyuguo.bitbucket.io/papers/BTT.pdf#page=24). Indeed the complementary divisor has negative degree since a canonical divisor has degree $2g-2$. The domain and kernel have sizes $q^{\ell+1-g}$ and $q^{\ell-z-g}$. Their ratio is $q^{z+1}$, so all possible tuples occur and each occurs equally often. Conditioned on the value at $P_0$, the other $z$ values remain jointly uniform.

**Linear reconstruction after multiplication.** A nonzero function in $\mathcal L(D\ell P_\infty)$ has at most $D\ell$ distinct rational zeros, since its zeros and poles have equal total degree. The $m$ public evaluations thus determine the function uniquely. Evaluation at $P_0$ is a linear functional on their image, which extends to a linear functional on $\mathbb F_q^m$. Equivalently, solving on a basis gives public weights $c_1,\ldots,c_m$ such that

$$
F(P_0)=\sum_{i=1}^m c_i F(P_i)
\qquad\text{for every }F\in\mathcal L(D\ell P_\infty).
$$

## 3. Generation, evaluation and proof

For payload one, let $u=\alpha$. For payload zero, let $u$ be the dummy address. Independently for each digit $j$, sample $g_j$ uniformly from $\mathcal L(\ell P_\infty)$ subject to $g_j(P_0)=E(u)_j$. Add the prescribed constant to a uniform element of the subspace vanishing at $P_0$ to do this. The root address of tree $i$ is

$$
y_i=(g_1(P_i),\ldots,g_d(P_i))\in\mathbb F_q^d.
$$

Run the [single-tree split](single-tree.md) independently at each root to share the indicator $[y=y_i]$. Each party retains only its assigned leaf strings.

For a legal input $x$, form the public polynomial

$$
P_x(Y)=\prod_{j=1}^d\prod_{v\in A\setminus\{E(x)_j\}}
       \frac{Y_j-v}{E(x)_j-v}.
$$

Its total degree is $d(a-1)\le D$. It equals one at $E(x)$ and vanishes at every other point of the grid $A^d$. Let $b_{w,i}(y)$ denote party $w$'s XOR of its leaf evaluations in tree $i$. Embed the bits as field elements. Fix an $\mathbb F_2$-linear map $\pi:\mathbb F_q\to\mathbb F_2$ with $\pi(1)=1$, for example the first coordinate in a basis beginning with one. Party $w$ outputs

$$
\pi\left(\sum_{i=1}^m c_i
        \sum_{y\in\mathbb F_q^d}P_x(y)b_{w,i}(y)\right).
$$

**Correctness.** Summing over the parties leaves precisely $P_x(y_i)$ in tree $i$. The function $P_x(g_1,\ldots,g_d)$ lies in $\mathcal L(D\ell P_\infty)$, so the weights recover $P_x(E(u))$. Projection gives $\beta[x=\alpha]$ for every choice of coins.

**Privacy.** Fix any allowed coalition. The marked trees form a fixed set of at most $k$ indices. Conditional on the root addresses, the tree views are independent. Each unmarked view has a fixed law regardless of its address. The marked addresses are jointly uniform by the first coding property and independence across digits. Even revealing them in full leaves the joint view independent of the secret.

## 4. Cost and the formal statement

By minimality of $e$, either $m\le s^2$ or $m\le s(n_h+1)$. Since $s$ is polynomial in $\log S$, the layout bounds give $m/p\le 2^{O_C(UV)}$ and $h=O_C(V)$. Multiplying the per-party leaf count by the [single-string bound](single-tree.md) gives at most $2^{2^{O_C(V^2)}}=S^{o(1)}$ bits per key. All coefficients, layouts and bases can be regenerated from public parameters.

Three bounds give polynomial time in $S$.

1. **Inner address space.** For $U\ge12$, [DigitBounds.lean](../DPF/DigitBounds.lean) proves $Ud\le 3a$ and $r\le 6U$. Thus $dr\le18a\le18\log S$, so $M=q^d=2^{dr}\le S^{18}$. The root level $J=U+10$ fits these bits and eventually satisfies $2h\le J$. The [algebraic expansion](algebra.md) costs $2^{O(2^J)}=S^{O(1)}$ along a path.
2. **Outer code.** Both $s^e$ and $D\ell$ are polynomial in $S$. The bases for both spaces and their evaluations at the finite points can be computed in polynomial time by [Guo and Ron-Zewi, Theorem 5.5](https://zeyuguo.bitbucket.io/papers/BTT.pdf#page=26). The point tuples themselves can be enumerated in $q^e=(s^e)^2$ trials using the equations in §5.2. Linear algebra gives the reconstruction weights and a basis for drawing masks using uniform bits.
3. **Full evaluation.** Even enumerating all $mM$ pairs of trees and inner addresses takes polynomially many iterations. Each uses polynomial work. The public layout and the $m$ sets of leaf keys also take polynomial time to generate.

In Lean, [`AG.Tower`](../DPF/Tower.lean) supplies the geometric data as evaluation vectors. [`AG.Basis`](../DPF/AG.lean) describes the spaces, their bases, multiplication and zero bound. [`AG.RR`](../DPF/Riemann.lean) supplies the two cardinality formulas. The formal proof derives surjectivity, uniformity and reconstruction, then combines the trees in [`DPF.Main`](../DPF/Main.lean). The geometric input and the running-time argument above remain mathematical results outside this Lean proof.
