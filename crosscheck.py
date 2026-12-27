"""Independent implementation and sample checks for the 3-graph paper.

This file does not import verify.py or access any files. It generates admissible
triples by testing the palette in every ordering. It searches all supports by
extending subsets one word at a time, checks closed sets directly, and tests
phaseability by row reduction modulo three. It compares the outputs with the
printed tables, then performs separate small-parameter tests.
"""
if not __debug__:
    raise RuntimeError('run without -O: assertions are part of the checks')
from itertools import product, combinations, combinations_with_replacement as rep
from fractions import Fraction
from collections import defaultdict


def bits(s):
    while s:
        mask = s & -s
        yield (mask.bit_length() - 1)
        s ^= mask


def affine(eqs, n):
    """Row reduction for the equations v_i+v_j+v_k = 1 mod 3."""
    A = {}
    for eq in eqs:
        v = [0] * n + [2]
        for j in eq:
            v[j] = (v[j] + 1) % 3
        for j in range(n):
            if v[j]:
                if j in A:
                    v = [(a - v[j] * b) % 3 for a, b in zip(v, A[j])]
                else:
                    A[j] = [v[j] * c % 3 for c in v]
                    break
        else:
            if v[-1]:
                return False
    return True


def accept(q, E, S, K):
    """Test disjoint masks, all proper nonempty subsets, then phases."""
    I = list(bits(S))
    n = len(I)
    masks = {E[i][j] & S for i, j in rep(I, 2)}

    def disjoint(m, R):
        if not m:
            return True
        if R.bit_count() < m:
            return False
        a = R & -R
        return disjoint(m, R - a) or any((disjoint(m - 1, R ^ x) for x in masks if x & a and x & R == x))
    if 0 in masks or disjoint(q, S):
        return False
    r = S - 1 & S
    while r:
        if all((not E[i][j] & S & ~r for i, j in rep(bits(r), 2))):
            return False
        r = r - 1 & S
    if K and affine(((i, j, k) for i, j, k in rep(range(n), 3) if E[I[i]][I[j]] >> I[k] & 1), n):
        return False
    return True


def allsets(q, U, legal, K=False, needed=lambda S: True, tests=True):
    """Search every subset using support masks. E[i][j] stores possible outputs."""
    U = sorted(U)
    n = len(U)
    E = [[0] * n for i in U]
    for i, j, k in rep(range(n), 3):
        if legal(U[i], U[j], U[k]):
            for x, y, z in ((i, j, k), (j, k, i), (k, i, j)):
                E[x][y] |= 1 << z
                E[y][x] |= 1 << z
    possible = sum((1 << i for i in range(n) if E[i][i]))
    adj = [sum((1 << i for i in range(n) if row[i])) for row in E]

    def scan(S, T, required):
        if not all((x & (S | T) for x in required)) or not needed([U[j] for j in bits(S | T)]):
            return
        if S and all((x & S for x in required)) and needed([U[j] for j in bits(S)]):
            if not tests or accept(q, E, S, K):
                yield frozenset((U[j] for j in bits(S)))
        for v in bits(T):
            T ^= 1 << v
            R = S | 1 << v
            yield from scan(R, T & adj[v], required | {E[v][j] for j in bits(R)})
    return set(scan(0, possible, set()))


def pre(S):
    return frozenset((t[:-1] for t in S))


def suf(S):
    return frozenset((t[1:] for t in S))


def trim(A):
    """Keep supports with arbitrarily long continuations in both directions."""
    forward = defaultdict(set)
    backward = defaultdict(set)
    for S in A:
        x, y = (pre(S), suf(S))
        forward[x].add(y)
        backward[y].add(x)

    def unbounded(graph):
        active = set(graph)
        while True:
            nxt = {x for x in active if graph[x] & active}
            if nxt == active:
                return active
            active = nxt
    left, right = (unbounded(backward), unbounded(forward))
    return {S for S in A if pre(S) in left and suf(S) in right}


def fmt(S):
    return ' '.join((''.join(map(str, x)) for x in sorted(S)))


def norm(q, S, phase=False):
    return min((fmt((tuple(((a + b) % q for a in x[i:] + x[:i])) for x in S)) for b in range(q) for i in range(3 if phase else 1)))


def work(q):
    print('q =', q)
    C = range(q)

    def ok(a, b, c):
        """For five labels the complement of an allowed rainbow is a nonadjacent pair."""
        if a == b == c:
            return True
        if len({a, b, c}) == 3:
            if q < 5:
                return True
            i, j = set(C) - {a, b, c}
            return abs(i - j) in (2, 3)
        if b == c:
            a, b, c = (b, c, a)
        if a == c:
            b, c = (c, b)
        return (c - a) % q == 1

    def adjacent(x, y, z):
        return all((ok(x[i], y[i], z[i + 1]) and ok(x[i], y[i + 1], z[i]) and ok(x[i + 1], y[i], z[i]) for i in range(len(x) - 1)))

    def honest(x, y, z):
        return adjacent(x, y, z) and ok(x[1], y[1], z[1])

    def mixed(x, y, z):
        if not all((ok(*t) for t in zip(x, y, z))):
            return False
        return all((ok(x[i], y[j], z[3 - i - j]) for i in range(3) for j in range(3) if i != j))

    def phased(x, y, z):
        return all((ok(x[i], y[i], z[i - 2]) and ok(x[i], y[i - 2], z[i]) and ok(x[i - 2], y[i], z[i]) for i in range(3)))
    B = allsets(q, product(C, repeat=2), honest, needed=lambda S: len({x[1] for x in S}) == q)
    assert {fmt(S) for S in B} == {' '.join((str(i) * 2 for i in C))}
    print('backwards', [fmt(S) for S in B])
    B = allsets(q, product(C, repeat=3), mixed, needed=lambda S: all((len({x[i] for x in S}) == q for i in range(3))))
    expected = {' '.join((str(i) * 3 for i in C))}
    if q == 3:
        expected.update(['012 120 201', '021 102 210'])
    assert {fmt(S) for S in B} == expected
    print('full', sorted(map(fmt, B)))
    if q > 3:
        B = allsets(q, product(C, repeat=3), phased, tests=False)
        Max = [S for S in B if not any((S < T for T in B))]
        assert (len(B), len(Max)) == {4: (141, 20), 5: (61, 16)}[q]
        actual = {norm(q, S, True) for S in Max}
        assert actual == PHASE[q]
        print('all phase sets and maximal sets', len(B), len(Max))
        for S in Max:
            D = [x for x in S if len(set(x)) > 1]
            E = [(x, y, z) for x, y in rep(D, 2) for z in S if phased(x, y, z)]
            assert all((z in D for x, y, z in E))
            assert any((all((x.count(c) == 1 for x in D)) and all((sum((x.index(c) for x in t)) % 3 == 1 for t in E)) for c in C))
    A = trim(allsets(q, product(C, repeat=2), adjacent, K=True, needed=lambda S: len({x[0] for x in S}) > 1))
    counts = [len(A)]
    for w in range(3, 6):
        nxt = set()
        for S in A:
            for T in A:
                if suf(S) != pre(T):
                    continue
                U = {x + (y[-1],) for x in S for y in T if x[1:] == y[:-1]}
                nxt.update(allsets(q, U, adjacent, K=True, needed=lambda A: pre(A) == S and suf(A) == T))
        A = trim(nxt)
        counts.append(len(A))
    print('counts', counts)
    assert counts == {3: [18, 6, 6, 6], 4: [333, 39, 11, 11], 5: [36, 16, 21, 6]}[q]
    actual = {norm(q, S) for S in A}
    assert actual == WINDOWS[q]
    print('windows', sorted(actual))


def cyclic():
    count = 0
    for Q in range(4, 16):
        for P in range(1, (Q - 1) // 3 + 1):
            for bits in range(1, 1 << Q):
                S = [x for x in range(Q) if bits >> x & 1]
                mult = {v: 0 for v in S}
                for t in range(Q):
                    u = max((v if v < t else v - Q for v in S))
                    for w in range(u + 1, u + P + 1):
                        if w % Q in mult:
                            mult[w % Q] += 1
                assert max(mult.values()) <= P
                count += 1
    assert count == 252754
    print('cyclic subsets checked', count)


def marked():
    cases = 0
    for Q in range(4, 22):
        for P in range(1, (Q - 1) // 3 + 1):
            marks = range(Q)

            def less(x, y):
                return 0 < (y - x) % Q <= P

            def compatible(t):
                return all((x == y or less(x, y) or less(y, x) for x, y in combinations(t, 2)))

            def output(x, y):
                if x == y:
                    return [(x + i) % Q for i in range(1, P + 1)]
                if less(x, y):
                    return [x]
                if less(y, x):
                    return [y]
                return []
            for x, y, z in product(marks, repeat=3):
                if not compatible((x, y, z)):
                    continue
                for a, b, c in product(output(y, z), output(x, z), output(x, y)):
                    if not compatible((a, b, c)):
                        continue
                    if x == y == z:
                        assert all((less(x, t) for t in [a, b, c]))
                    else:
                        assert len({a, b, c}) == 2
                        m, t = sorted({a, b, c}, key=lambda u: -(a, b, c).count(u))
                        assert less(m, t)
                        if x == y and less(x, z):
                            assert a == b == x
                    cases += 1
    assert cases == 107184
    print('marked updates', cases)


def rational():
    count = 0
    seen = set()
    for n in range(2, 501):
        for a in range(1, n):
            g = Fraction(a, n)
            if g in seen:
                continue
            seen.add(g)
            if g < Fraction(1, 5):
                x = g / (1 - 2 * g)
                assert 3 * x < 1 and x / (1 + 2 * x) == g
            elif g in (Fraction(1, 3), Fraction(1, 4), Fraction(1, 5)):
                pass
            elif g >= Fraction(1, 2):
                x = 2 - 1 / g
                assert 0 <= x < g and x.numerator < g.numerator and (1 / (2 - x) == g)
            else:
                q = 1 + g.denominator // g.numerator
                x = q * g - 1
                assert q in (3, 4, 5) and 0 < x < g and (x.numerator < g.numerator) and ((1 + x) / q == g)
            count += 1
    assert count == 76115
    print('distinct positive rational inputs checked', count)

PHASE = {
    4: {"000 001 010 100 111 222 333",
        "000 023 033 111 230 302 303 330",
        "000 032 033 111 203 303 320 330",
        "001 010 012 013 100 120 130 201 301",
        "001 010 021 031 100 102 103 210 310"},
    5: {"000 001 010 100 222 444",
        "000 111 222 333 444",
        "013 023 130 230 301 302",
        "031 032 103 203 310 320"},
}

WINDOWS = {
    3: {"00000 11111 22222", "01201 12012 20120",
        "02102 10210", "02102 10210 21021"},
    4: {"00000 11111 22222 33333", "01312 13020 20231",
        "03210 10321 21032", "03210 21032"},
    5: {"00000 11111 22222 33333 44444", "02413 13024 24130 30241"},
}

if __name__ == "__main__":
    for q in (3, 4, 5):
        work(q)
    rational()
    marked()
    cyclic()
    print("Cross-checks passed.")
