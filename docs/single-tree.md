# One tree for every allowed coalition

Five servers each hold the same database of $N$ bits. A client wants to read position five without revealing the position to any two servers. She can sample four independent uniform bit vectors of length $N$ and set the fifth so that their XOR is the unit vector $e_5$. Any two vectors look uniform together. If each server receives one vector $q_i$ and returns its inner product with the database $a$, the client recovers

$$
\bigoplus_{i=1}^{5}\langle q_i,a\rangle
=\langle e_5,a\rangle=a_5.
$$

The replies cost five bits, but sending the vectors costs $5N$ bits.

A **distributed point function** (DPF) replaces each vector with a key. We will build one by giving the five servers **eleven** small pieces in total. The interesting question is whether two servers can learn something by putting all their pieces together.

## 1. What a split must do

Let $[N]=\{1,\ldots,N\}$. The dealer knows a position $\alpha\in[N]$ and a bit $\beta$. The function to share is

$$
f_{\alpha,\beta}(x)=\beta [x=\alpha].
$$

The dealer runs $\mathrm{Gen}(\alpha,\beta)$ once and sends key $K_i$ to party $i$. For any public $x$, each party computes a bit locally. We require two exact guarantees.

* **Correctness.** For every choice of the dealer's coins and every $x$, the XOR of all $p$ local outputs equals $f_{\alpha,\beta}(x)$.
* **Privacy.** Fix any coalition $B\subseteq[p]$ of at most $t$ parties. For any two choices of $(\alpha,\beta)$, the **joint** distributions of $(K_i)_{i\in B}$ are identical. This includes changing $\beta$ from one to zero. The keys determine all local evaluations, so the guarantee holds for the entire vectors they generate.

All arithmetic on bits below is over $\mathbb F_2$, where addition is XOR. At a node of the tree we have a public function $G$ and a private bit string $u$. We want to choose three new strings $u_1,u_2,u_3$ so that

$$
G(x;u)=G_1(x;u_1)+G_2(x;u_2)+G_3(x;u_3)
$$

holds simultaneously for all $x$. Each $u_i$ on its own must have the same distribution for every $u$. The three strings may be correlated. Crucially, each child must admit the same kind of split, and its public function must be fixed independently of the secret and the coins.

The [three-way split lemma](algebra.md) supplies precisely this operation. At level $j$ let $\mathcal G_j$ consist of sums of products of at most $w_j=2^{j+1}-1$ factors. For fixed $x$ each factor is a polynomial of degree at most three in $u$. For $j\ge 2$, the lemma takes a function in $\mathcal G_j$ to three functions in $\mathcal G_{j-2}$. Section 5 below counts the extra bits it costs.

At the root, encode positions by the binary expansions of $0,\ldots,N-1$. Use the code for $\alpha$ when $\beta=1$ and the extra code $N$ when $\beta=0$. With $b=\lceil\log_2(N+1)\rceil$ bits and $x_r$ the bits of the public position's code, the root function is

$$
G(x;u)=\prod_{r=1}^{b}(1+x_r+u_r).
$$

A mismatch makes a factor zero. For $N=8$, position five has code $0100$ and position seven has code $0110$. They differ in the second bit from the right, so the corresponding factor vanishes. The extra code $1000$ never matches a legal input. In general $G=f_{\alpha,\beta}$ and the root belongs to $\mathcal G_J$ as soon as $w_J\ge b$.

## 2. Eleven leaves for five parties

Use the following public tree. Each branch point represents one three-way split. A number is the party that receives that leaf's string. The marks in parentheses show what happens when parties 2 and 5 compare keys.

~~~
root (0)
├── 1 (0)
├── split (0)
│   ├── 2 (1)
│   ├── 3 (0)
│   └── 4 (0)
└── split (1)
    ├── 1 (0)
    ├── split (1)
    │   ├── 2 (1)
    │   ├── 3 (0)
    │   └── 5 (1)
    └── split (1)
        ├── 2 (1)
        ├── 4 (0)
        └── 5 (1)
~~~

**Key generation.** Split from the root down, using fresh independent coins at every internal node. At a leaf, give the resulting string to its owner. Party 2 receives three strings and party 5 receives two. Each party's key is the tuple of its strings in public leaf order.

**Evaluation.** Each party XORs its leaves' function values at $x$. A party with no leaves returns zero. Across the parties, every leaf contributes exactly once. Replacing each triple of sibling values by their parent value recovers the root, proving correctness for every assignment of leaf owners.

**Privacy test.** Mark each leaf owned by the coalition. Mark an internal node when at least two of its children are marked. A mark means the test gives no privacy guarantee for that subtree. An unmarked root certifies privacy, as we prove next. Majority is used only in this test. Evaluation always uses XOR.

In the example the two deepest triples are marked, so the right child of the root is marked. The other two children are unmarked. In fact the root stays unmarked for **every** coalition of size at most two.

* If party 1 belongs to the coalition, the coalition contains at most one of parties 2 through 5. Every triple consisting of three distinct parties from that group stays unmarked. The right child has just one marked child, so the root also has just one.
* If party 1 is absent, marking the right child requires marking both deepest triples. With at most two parties this requires the pair common to both triples, namely $\{2,5\}$. That pair marks only one leaf of the middle triple. Therefore the middle and right children cannot both be marked.

The tree has height three. Choose $J\ge 6$ large enough that $w_J\ge b$, and pad with constant factors if necessary. [Five.lean](../DPF/Five.lean) proves the five-party result for every $N$. Its [layout](../DPF/Example.lean) numbers parties from zero.

## 3. Why the test protects the joint view

Fix a coalition $B$ and the entire public tree. **At every unmarked node, the distribution of all strings seen by $B$ below that node is independent of the node's input string.**

We prove this by induction. At an unmarked leaf, the coalition sees nothing. At an unmarked internal node, at least two children are unmarked. Call them children 1 and 2. Conditional on the three child secrets, the three subtrees use independent coins. By induction, the first two views have fixed distributions $\mu_1,\mu_2$ independent of their inputs. For child 3 let $\mu_3(a)$ be its view distribution on input $a$. The joint law given parent input $u$ is therefore

$$
\mu_1\otimes\mu_2\otimes
\left(\sum_a \Pr[u_3=a\mid u]\,\mu_3(a)\right).
$$

By the split lemma the probability in the sum is independent of $u$. This proves the claim, even if a party owns leaves in all three subtrees. Grouping the observed strings by party merely reorders them.

[Tree.lean](../DPF/Tree.lean) proves this claim as `Plan.private_tree`. The formal proof pairs the uniform random tapes for any two secrets by a bijection that preserves **every** observed key. The bijection first preserves the one child secret that might matter, then pairs the random tapes of the other subtrees conditional on that first choice.

## 4. Finding a tree for a growing number of parties

**Layout lemma.** Suppose $2t<p$ and $p\le 2^k$. There is one complete ternary tree of height $h=4k+1$ with public leaf labels for which every coalition of size at most $t$ leaves the root unmarked.

To prove it, assign each leaf independently and uniformly to one of the $p$ parties. Fix $B$ before sampling labels. Let $\delta_r$ be the probability that a node $r$ levels above the leaves is marked. Disjoint subtrees use independent labels, so

$$
\delta_0=\frac{|B|}{p},\qquad
\delta_{r+1}=3\delta_r^2(1-\delta_r)+\delta_r^3
              =3\delta_r^2-2\delta_r^3.
$$

For example, starting at $0.49$ gives $\delta_{15}\approx 3.0\cdot10^{-22}$ and $\delta_{16}\approx 2.7\cdot10^{-43}$. These are probabilities over **layouts for one coalition**. To cover all coalitions, we need to beat a factor of $2^p$, even when the initial honest majority is just one party.

Write $s_r=1/2-\delta_r$. Initially $s_0\ge 1/(2p)$. While $s_r\le 1/4$,

$$
s_{r+1}=\tfrac32s_r-2s_r^3\ge\tfrac{11}{8}s_r.
$$

The gap never decreases, and $(11/8)^3>2$. Thus after at most $3k$ rounds we have $\delta_{3k}\le 1/4$. One more round gives $\delta_{3k+1}\le 5/32<1/6$. Now $3\delta_{r+1}\le(3\delta_r)^2$. Repeating this bound $k$ times gives

$$
3\delta_{4k+1}\le (1/2)^{2^k}\le 2^{-p}.
$$

By the union bound the probability that *any* allowed coalition marks the root is at most $1/3$. Fix a successful layout once and for all. The only randomness left in key generation is the randomness of the splits. Sections 2 and 3 now give perfect correctness and perfect privacy. The argument is formalized by `short_tree` in [RandomTree.lean](../DPF/RandomTree.lean).

## 5. How many bits each party keeps

All logarithms below are base two. Write

$$
U=\lfloor\log\lfloor\log N\rfloor\rfloor,\qquad
V=\lfloor\log U\rfloor+2,\qquad J=U+6,\qquad v=V+2.
$$

Take $N\ge 4$. Then $w_J$ covers the root, $J+1\le 2^v$, and a tree of height $h$ fits if $2h\le J$. We count the length of one leaf string before counting how many leaves a party may own.

**One split.** At level $j\le J$ on $b$ secret bits, put $k_j=1+\binom j2$. The two vectors in the first binary split have length bounds

$$
L\le (b+1)^{3k_j},\qquad W\le (b+1)^{3j}.
$$

Here $L$ counts query coordinates and $W$ counts reconstruction coefficients (called $V$ in [the algebra proof](algebra.md)). A degree-$d$ monomial is encoded by $d$ choices of a bit or the constant one. This explains the bound $(b+1)^d$ even with repeated factors. Applying the same bounds at $j-1$ to $L$ bits gives $L',W'$. A child stores at most three records, each containing a second query and a share of a coefficient vector. Hence

$$
b'\le 3(L'+WW').
$$

**Iteration.** If $b+1\le 2^{2^e}$, each of $L+1,W+1$ is at most $2^{2^{e+2v+2}}$. Indeed, for either exponent $d$ above, $d+1\le 4(j+1)^2\le 2^{2v+2}$, and $(b+1)^d+1\le 2^{2^e(d+1)}$. Repeat once to bound all four lengths by $P=2^{2^{e+4v+4}}$. Then

$$
b'+1\le 3(P+P^2)+1\le P^8=2^{2^{e+4v+7}}.
$$

Thus each three-way split adds at most $4v+7$ to the double logarithm of the length plus one. The initial bound $e_0=3v+1$ suffices even if each binary digit is stored as two indicator bits, since there are at most $2w_J$ such bits. There are at most $3^h$ leaves. Using their public order, no party needs to store labels or strings belonging to other parties. A common bound on **bits per key** is

$$
\begin{aligned}
b(N,h)&=3^h\,2^{2^{3v+1+h(4v+7)}}\\
      &\le 2^{2^{E}},\qquad E=3v+2+h(4v+7).
\end{aligned}
$$

The last inequality absorbs $3^h$ by bounding it by the other factor. See `step_bound` in [Size.lean](../DPF/Size.lean), `boundedPlan` in [Compiler.lean](../DPF/Compiler.lean), and `price_bound` in [Direct.lean](../DPF/Direct.lean).

## 6. The single-tree theorem

For sufficiently large $N$, **every strict honest majority** $2t<p$ has a perfectly correct and perfectly private DPF in either of the following ranges.

* **A simple bound.** For any fixed natural number $C$, take $p\le (U+1)^C$. The choice $k=\lceil\log p\rceil$ gives $h=4k+1\le(4C+5)V$. Since $3v+2\le11V$ and $4v+7\le19V$, the bound is

$$
|K_i|\le 2^{2^{(11+19(4C+5))V^2}}
        =2^{2^{O_C((\log\log\log N)^2)}}=N^{o(1)}.
$$

* **A larger range.** Take $k=\lfloor U/(32V)\rfloor$ and allow $p\le 2^k$. Use the same height $h=4k+1$ for the entire range. Substitution gives

$$
E=3v+2+(4k+1)(4v+7)
 \le U/2+O(U/V+V).
$$

In both cases $2h\le J$ eventually. For every fixed positive integer $n$, eventually $E+n\le U$, so the **same** bound $b(N,h)$ satisfies

$$
 b(N,h)^n\le 2^{n2^E}\le 2^{2^{E+n}}\le 2^{2^U}\le N .
$$

This is the precise meaning of subpolynomial key size here. [Short.lean](../DPF/Short.lean) proves both statements as `DPF.Direct.quadratic` and `DPF.Direct.subpolynomial`, with no external coding hypotheses.

**Running time.** The layout can be found by testing $p^{3^h}$ assignments against at most $2^p$ coalitions, with $O(p+3^h)$ elementary operations per test. Even in the larger range, the logarithm of this total cost is at most $2^{O(1+U/V)}=o(\log N)$.

For evaluation, generate the public expression for a given $x$ along each needed path. Keep all output coordinates of each term together as a coefficient vector. The [algebraic expansion](algebra.md) introduces at most $2^{O(2^j)}$ terms per old term at binary level $j$. Since $\sum_{j=1}^J 2^j<2^{J+1}$, multiplying these bounds along a path gives $2^{O(2^J)}=N^{O(1)}$. To form a query map or coefficient vector, multiply factors successively, reducing repeated powers of bits after each multiplication. All intermediate degrees are bounded by $3k_j$ or $3j$ respectively, so dense arithmetic takes polynomial work in the coordinate lengths already bounded above. Key generation samples and distributes the corresponding vectors. This yields polynomial time in $N$ for the mathematical construction. The Lean results in [Short.lean](../DPF/Short.lean) establish correctness, privacy and key length. [The online time proof](runtime.md#6-a-single-tree-with-an-honest-majority) also counts Boolean operations for a variant with a larger digit alphabet in the range $p\le (U+1)^C$.

## 7. From one tree to many

For $p=N$ and $t=\lfloor0.49p\rfloor$, the height supplied by Section 4 would exceed the available $J/2$ splits. The next construction relaxes the layout requirement. For every fixed coalition, only a small fraction of roots may be marked. This works if the secrets placed at those roots **jointly** hide the address, even when revealed in full. [The many-tree proof](many-trees.md) builds such an encoding and bounds how many leaves each party receives.
