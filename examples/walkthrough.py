"""Two small, exhaustive illustrations of the proofs. Run with Python 3.9+."""

from collections import Counter
from itertools import combinations, product

# The five-party layout from the talk. A repeated party owns distinct leaves.
TREE = (1, (2, 3, 4), (1, (2, 3, 5), (2, 4, 5)))


def marked(tree, coalition):
    if isinstance(tree, int):
        return tree in coalition
    return sum(marked(child, coalition) for child in tree) >= 2


def check_tree():
    children = tuple(marked(t, (2, 5)) for t in TREE)
    print("Coalition {2,5} marks the three children as", children)
    assert children == (False, False, True)
    tested = 0
    for size in range(3):
        for coalition in combinations(range(1, 6), size):
            assert not marked(TREE, coalition)
            tested += 1
    print(f"The root is unmarked for all {tested} allowed coalitions.")


# The outer code alone, using GF(32) = GF(2)[X] / (X^5 + X^2 + 1).
# A two-digit address has binary digits. Reserve 11 for the zero function.
# The conservative parameters are a=2, d=2, D=4, m=16, ell=1.
FIELD = range(32)
POINTS = range(1, 17)
LEGAL = ((0, 0), (0, 1), (1, 0))
DUMMY = (1, 1)


def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 32:
            a ^= 0b100101
    return result


def inv(a):
    return next(x for x in FIELD if mul(x, a) == 1)


def weight(i):
    w = 1
    for j in POINTS:
        if i != j:
            w = mul(w, mul(j, inv(i ^ j)))
    return w


def check_shares():
    # Every allowed marked set has at most one root. Check all 16 choices.
    assert all(mul(x, inv(x)) == 1 for x in FIELD if x)
    weights = {i: weight(i) for i in POINTS}
    trials = 0
    for u, v in (*LEGAL, DUMMY):
        views = {i: Counter() for i in POINTS}
        for a, b in product(FIELD, repeat=2):
            # Compute the two Shamir evaluations at each root.
            shares = {i: (u ^ mul(a, i), v ^ mul(b, i)) for i in POINTS}
            for i, share in shares.items():
                views[i][share] += 1
            for x, y in LEGAL:
                value = 0
                for i, (s, t) in shares.items():
                    # P_x(Y) evaluated on a *field* pair, with binary alphabet.
                    test = mul(1 ^ x ^ s, 1 ^ y ^ t)
                    value ^= mul(weights[i], test)
                assert value == int((u, v) == (x, y))
                trials += 1
        for counts in views.values():
            assert len(counts) == len(FIELD) ** 2
            assert set(counts.values()) == {1}
    print("Each root sees all 1,024 pairs exactly once for every address.")
    print(f"All {trials:,} reconstructions agree, including the dummy address.")


if __name__ == "__main__":
    check_tree()
    check_shares()
