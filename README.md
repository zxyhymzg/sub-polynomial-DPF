# Distributed point functions with subpolynomial keys

A client wants entry five of a database replicated across several servers. She could send each server a share of the vector $00001000$ and XOR their inner products with the database. A distributed point function (DPF) lets her send short keys instead. How short can each key be if nearly half the servers compare everything they received?

**Main theorem.** Fix any integer $k\ge0$. For every $1\le p\le N^k$, there is a binary $p$-party DPF on $N$ inputs with perfect correctness, perfect privacy against up to $\lfloor49p/100\rfloor$ colluding parties, and **$N^{o(1)}$ bits per key**. In particular, $p$ can equal $N$.

The dealer hides both a position $\alpha$ and a bit $\beta$. Every party evaluates its key locally. For every random tape and every query $x$,

$$
\bigoplus_{i=1}^{p}\mathrm{Eval}_i(K_i,x)=\beta[x=\alpha].
$$

For every fixed allowed coalition, the joint distribution of its keys is identical for all $(\alpha,\beta)$. There is no computational assumption or residual failure probability. The same budget $b_k(N)$ works for all $p$ in the range. For every positive integer $n$, eventually $b_k(N)^n\le N$.

[Defense slides (PowerPoint, 26 slides)](docs/defense.pptx) · [Start with five parties](docs/single-tree.md) · [Read the bit-string theorem](DPF/BitKeys.lean) · [Check the proof](Audit.lean)

## How the construction works

A point function splits into three functions whose XOR recovers the original. Any single child secret hides the parent. Recursing gives a tree. To test a coalition, mark the leaves it owns and propagate marks upward by majority. An unmarked root certifies privacy. **Majority tests privacy. XOR reconstructs the output.**

One carefully labeled tree suffices for slowly growing party counts. For polynomially many parties, use many shallow trees and let each root hold a different share of the address. A coalition may mark some roots, but the tuple of shares there is independent of the address. A low-degree equality test lets the parties reconstruct the answer without opening any root.

| Reading order | Question | Lean entry points |
| --- | --- | --- |
| 1. [One tree](docs/single-tree.md) | Why do eleven leaves suffice for five parties? | [Five](DPF/Five.lean), [Short](DPF/Short.lean) |
| 2. [The algebra](docs/algebra.md) | How can a child be split again? | [Shift](DPF/Shift.lean), [Gate](DPF/Gate.lean), [Closure](DPF/Closure.lean) |
| 3. [Many trees](docs/many-trees.md) | How can one public layout work for all allowed coalitions? | [Placement](DPF/Placement.lean), [Sampler](DPF/Sampler.lean) |
| 4. [Shamir sharing](docs/reed-solomon.md) | Why is privacy perfect even if some roots are exposed? | [Shamir](DPF/Shamir.lean), [RSMain](DPF/RSMain.lean), [FortyNine](DPF/FortyNine.lean) |
| Appendix. [The original curve construction](docs/curves.md) | How can the inner address space stay polynomial in size? | [Tower](DPF/Tower.lean), [Main](DPF/Main.lean) |

## Verify locally

The project uses **Lean 4.36.0** and its standard library. There are no external Lake packages. With [elan](https://github.com/leanprover/elan) installed, run

~~~sh
git clone https://github.com/zxyhymzg/sub-polynomial-DPF.git
cd sub-polynomial-DPF
lake build
lake env lean Audit.lean
~~~

The audit restates the target with bit-string keys, displays the theorem types and rejects dependencies outside Lean's standard `propext`, `Classical.choice` and `Quot.sound`. To build only the main proof, run `lake build DPF.BitKeys`. This does not import the curve theorem.

For a small example, run `python examples/walkthrough.py` with Python 3.9 or later. It tests all 16 coalitions of up to two parties in the five-party layout, then enumerates every mask in a two-digit example of the outer code. The two checks illustrate separate parts of the proof.

## Scope of the results

| Result | Range and assumptions |
| --- | --- |
| [Direct.subpolynomial](DPF/Short.lean) | One tree. Every $2t<p$ with $p\le 2^{\lfloor U/(32V)\rfloor}$, where $U=\lfloor\log_2\lfloor\log_2 N\rfloor\rfloor$ and $V=\lfloor\log_2 U\rfloor+2$. |
| [RS.subpolynomial](DPF/RSMain.lean) | Many trees. At scale $S\ge\max\{N+1,p\}$, the gap $1/2-t/p$ may shrink as $(U(S)+1)^{-C}$ for fixed $C$. The key bound is $S^{o(1)}$. |
| [FortyNine.family](DPF/FortyNine.lean) and [FortyNine.bitKeys](DPF/BitKeys.lean) | The main theorem, including a finite random tape and fixed-length binary keys. No external algebraic hypotheses. |
| [Main.subpolynomial](DPF/Main.lean) | The alternative curve proof takes [AG.Tower](DPF/Tower.lean) as an explicit hypothesis. The main theorem above does not use it. |

**Efficiency.** The Lean statements prove existence, exact correctness, joint privacy and bit length. The formalized Shamir evaluator sums over a superpolynomial address space. [Section 6 of the Shamir proof](docs/reed-solomon.md#6-a-polynomial-time-variant-using-one-hot-digits) gives a separate polynomial-time construction using one-hot digits. The [curve appendix](docs/curves.md) gives another. Running time is analyzed mathematically. This repository is a proof development and does not supply a production DPF implementation.

## Background and credits

The split builds on the algebra of [Seyoon Ragavan, *Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication*, §9](https://hexagonmath.org/pdf/2612.01006v2#page=81). The curve appendix uses the tower parameters and algorithms described by [Zeyu Guo and Noga Ron-Zewi, *Efficient List-Decoding with Constant Alphabet and List Sizes*, §5.2](https://zeyuguo.bitbucket.io/papers/BTT.pdf#page=26).

The original project presentation credits 6.3 Astra as a collaborator. The exposition and Lean development also received AI assistance.
