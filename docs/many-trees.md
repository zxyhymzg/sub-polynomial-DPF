# Many shallow trees for a growing number of parties

The [single-tree proof](single-tree.md) protects every allowed coalition with the **same** tree. When $p=N$, its height bound is of order $\log N$. The splitting lemma gives us only $O(\log\log N)$ levels at the root. How can we still protect any 49 percent of the parties?

Consider a coalition that can see one root secret in full. If that root contains the address, privacy fails. But if it contains $a+zR$ in a finite field, with $z\ne0$ public and $R$ uniform, its distribution is uniform for every $a$. Several such values at different points let us recover $a$ by interpolation. This is the reason to place **shares of an address** at different roots.

There are two tasks.

1. Construct a public list of shallow trees. For **every allowed** coalition, only a small fraction of roots may be marked. A mark means the tree privacy proof makes no guarantee there.
2. Share the address so even the tuple of marked root secrets reveals nothing. The parties still have to evaluate the point function without exchanging keys.

This chapter proves the first part. The [Reed–Solomon proof](reed-solomon.md) solves the second and derives the main theorem. The [curve variant](curves.md) uses exactly the same layout.

## 1. Required parameters

Fix a public scale $S\ge\max\{16,N+1,p\}$. All logs are base two. Write

$$
L=\lfloor\log S\rfloor,\quad U=\lfloor\log L\rfloor,\quad
V=\lfloor\log U\rfloor+2,\quad T=2^V.
$$

Thus $2U<T\le4U$. The address has $d=\lfloor(L+U)/U\rfloor$ digits over an alphabet of size $a=2^U$. Testing one digit for equality takes a polynomial of degree at most $a-1$, so $D=da$ is an upper bound on the total degree. We will use $D\le 2^{2T}$ and $\log D=O(U)$. These follow from $Ud\le L+U\le 3a$.

Let $C$ be a fixed natural number. Suppose that

$$
2t<p,\qquad \gamma=\tfrac12-\tfrac tp\ \ge\ (U+1)^{-C}.
$$

For $t=\lfloor49p/100\rfloor$, we have $\gamma\ge 1/100$. We can use $C=1$ for all sufficiently large $S$.

**Layout lemma.** For all sufficiently large $S$, we can deterministically construct $m$ trees of height $h\le(3C+4)V$ with the following guarantees.

* For every coalition of at most $t$ parties, at most $\lfloor m/(4D)\rfloor$ roots are marked.
* Each party holds at most $4\cdot 3^h m/p$ leaf positions across all trees.
* $m/p\le 2^{T+128hT+32T}=2^{O_C(UV)}$.

These statements apply to the same list, with no randomness in the choice of layout. The factor $1/p$ in the second bound is essential when $p$ grows.

## 2. How many majority steps to take

Start with a list of $n_0$ leaves. Give position $i$ to party $i\bmod p$, using zero-based indices. Choose a power of two $n_0$ such that

$$
2p/\gamma\le n_0\le p\,2^T.
$$

For example, the Lean construction takes $n_0=2^{\lfloor\log p\rfloor+CV+2}$. This works because $(U+1)^C\le 2^{CV}$ and $CV+2\le T$ eventually. Fix any allowed coalition. It marks at most $t\lceil n_0/p\rceil$ of these leaves, so the marked fraction is at most

$$
t/p+p/n_0\le x_0:=1/2-\gamma/2.
$$

The ideal experiment takes three independent uniform entries of the current list and makes them the children of a new root. It changes a marked fraction $x$ to $F(x)=3x^2-2x^3$. Take the least $h$ with

$$
F^{\circ h}(x_0)\le 1/(32D).
$$

To bound $h$, observe that the gap $s=1/2-x$ grows to $3s/2-2s^3$. While $s\le1/4$ this is at least $11s/8$. The starting gap is at least $2^{-CV-1}$ and $(11/8)^3>2$. Hence after at most $3CV$ steps the fraction is at most $1/4$. One more step gives at most $5/32<1/6$. After that, $3F(x)\le(3x)^2$ squares the bound on $3x$. Another $V+3$ steps suffice since $32D\le 2^{2^{V+3}}$. This gives $h\le(3C+4)V$.

Taking **all** triples of $n$ trees would give $n^3$ new trees in one round. We need to achieve nearly the same marked fraction with a much shorter list.

## 3. A short list of triples

At a given round the list has size $n=2^b$. Identify positions with $b$-bit vectors. Addition of positions means bitwise XOR. Fix

$$
\varepsilon=\frac{1}{256D\,2^h}.
$$

We construct a multiset $H$ of shifts so that for each nonzero $w\in\mathbb F_2^b$,

$$
\left|\mathbb E_{u\in H}(-1)^{\langle w,u\rangle}\right|\le\varepsilon.
$$

To see why this helps, first look at the rule for forming the new list. For each ordered pair $u,v\in H$ and each position $z$, add the tree

$$
\operatorname{node}\big(\mathcal T_z,\mathcal T_{z+u},\mathcal T_{z+v}\big).
$$

For fixed $u,v$, each of the three child columns is a permutation of the old list. A tree used twice contributes two separate copies. The copies will use fresh independent coins. Even if some shifts coincide, we keep all their multiplicities.

**Constructing the shifts.** Put $M=(b+1)/\varepsilon$, an integer. Use a field of size $R=2^k$ where $k$ is a power of two and

$$
M\le R\le (2M)^2 .
$$

Indeed, take the least power of two strictly larger than $\lfloor\log M\rfloor+1$. It is at most twice that integer. The [quadratic field construction](reed-solomon.md) gives the required field with an additive nonzero bit coordinate $\chi$. Include, for every field pair $c,d'$, the shift

$$
u(c,d')=\big(\chi(c),\chi(cd'),\ldots,\chi(c(d')^{b-1})\big).
$$

For $w\ne0$ its dot product with this vector equals $\chi(cP_w(d'))$, where $P_w(Z)=\sum_{j=0}^{b-1}w_j Z^j$ is nonzero. It has at most $b-1$ roots. Away from those roots, multiplication by $P_w(d')$ permutes the field, and a nonzero additive bit is balanced by translation. Thus the bias is at most $(b-1)/R\le\varepsilon$. The new list has size $nR^4$, again a power of two.

## 4. Why the marked fraction follows the ideal experiment

For the fixed coalition let $f(z)\in\{0,1\}$ indicate a marked entry. Write $\mu=\mathbb E_z f(z)$ and $g(z)=\mathbb E_{u\in H}f(z+u)$. We first show

$$
\mathbb E_z (g(z)-\mu)^2\le\varepsilon^2.
$$

The $2^b$ functions $\psi_w(z)=(-1)^{\langle w,z\rangle}$ form an orthonormal basis under uniform averaging. For two distinct indices, flipping a bit where they differ pairs the terms in their inner product with opposite signs. Averaging translates of $\psi_w$ multiplies it by $\mathbb E_{u\in H}\psi_w(u)$. The constant term of $f$ is $\mu$, and every other coefficient shrinks in magnitude by a factor at most $\varepsilon$. Summing the squared coefficients gives the stated bound since $\mathbb E f^2\le1$.

For a given $z$, the pairs of shifts run through $H\times H$. The other two children are therefore independent under this counting measure, each with marked fraction $g(z)$. If $f(z)=0$, both must be marked, giving probability $g(z)^2$. If $f(z)=1$, at least one must be marked, giving $2g(z)-g(z)^2$.

Replacing $g(z)$ by $\mu$ changes either expression by at most $2|g(z)-\mu|$. By the mean-square estimate the average change is at most $2\varepsilon$. After replacement the average is exactly $F(\mu)$. Thus the marked fractions in successive lists satisfy

$$
\mu_{i+1}\le F(\mu_i)+2\varepsilon.
$$

Since $F$ is increasing and has derivative at most $3/2$ on $[0,1]$, using the looser factor two yields

$$
\mu_h\le F^{\circ h}(x_0)+2\varepsilon\sum_{i=0}^{h-1}2^i
<\frac{1}{16D}.
$$

The coalition was arbitrary, and the list never used its membership. We have proved a deterministic statement for **all allowed** coalitions. The quantity $\varepsilon$ bounds a discrepancy in counting roots. The DPF has zero privacy error.

## 5. Counting leaves per party

Let $n_i$ be the number of trees after $i$ rounds. A round multiplies $n_i$ by $R_i^4$ and every party's leaf count by $3R_i^4$, since each child column traverses every old position. After $h$ rounds each party holds at most

$$
\left\lceil n_0/p\right\rceil 3^h n_h/n_0\le 2\cdot3^h n_h/p
$$

leaves. We can cyclically repeat the list and truncate to any $m\ge n_h$. Each entry occurs at most $\lceil m/n_h\rceil\le2m/n_h$ times. This gives at most $4\cdot3^h m/p$ leaves per party and at most $m/(8D)$ marked roots, within the required integer budget.

For both code variants we use the same rounding rule. Choose $s=2^{\lfloor\log(64D)\rfloor+1}$ and the least $e\ge1$ with $m=(s-1)s^e-1\ge n_h$. This length is convenient for the curve variant. Shamir sharing could also use $m=n_h$. If $e=1$ then $m\le s^2$. Otherwise minimality gives $m\le s(n_h+1)$. As $s\le128D$ and $D\le2^{2T}$, in both cases $m\le n_h 2^{32T}$.

It remains to bound $n_h/p$. We claim that $n_i\le p\,2^{T+128iT}$ for $0\le i\le h$. The initial inequality holds by construction. In the induction step, $p\le S\le 2^{2^T}$ and $i<h\le T$ eventually, so the current index width satisfies

$$
b+1\le 2^T+T+128iT+1\le 2^{2T+8}.
$$

For the last inequality use $T\le 2^T$ and $i\le T$. Consequently

$$
R_i\le\big((b+1)512D\,2^h\big)^2
\le 2^{2(2T+8+9+2T+T)}\le 2^{32T}
$$

for sufficiently large $T$. Thus $n_{i+1}=n_iR_i^4\le p\,2^{T+128(i+1)T}$. The induction and the rounding rule give the claimed bound on $m/p$. In particular, even when $p=N$, each party holds only $S^{o(1)}$ strings. The [next chapter](reed-solomon.md) bounds their lengths and proves perfect privacy.

## Lean correspondence

| Step | File and declaration |
| --- | --- |
| Choose the stopping depth | [Stopping.lean](../DPF/Stopping.lean) and [Asymptotic.Choice.depth](../DPF/Asymptotic.lean) |
| Enumerate the shifts and prove their bias | [Bias.lean](../DPF/Bias.lean) and [Parameters.lean](../DPF/Parameters.lean) |
| Bound the squared error on the cube | [Walsh.mse](../DPF/Walsh.lean) |
| Control a majority step and the final fraction | [Sampler.Round.error and final_fraction](../DPF/Sampler.lean) |
| Count positions and repeat the list | [Placement.place](../DPF/Placement.lean) and [Size.Layout.capacity_exp](../DPF/Size.lean) |
