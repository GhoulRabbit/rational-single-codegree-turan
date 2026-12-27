"""Finite checks for Rational codegree Turan densities of single 3-graphs.

Run with CPython >= 3.10, without -O. No third-party packages, no data files.
All operations are on finite sets, integers or tuples of integers.
"""
from itertools import combinations, combinations_with_replacement as repeat
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("run without -O: assertions are part of the checks")


def alphabet(q):
    labels = range(q)
    triples = [(i, i, i) for i in labels]
    triples += [(i, i, (i + 1) % q) for i in labels]
    if q == 5:
        triples += [(i, (i + 1) % q, (i + 3) % q) for i in labels]
    else:
        triples += list(combinations(labels, 3))
    M = {(i, j): set() for i, j in product(labels, repeat=2)}
    for triple in triples:
        for i, j, k in permutations(triple):
            M[i, j].add(k)
    return M


def subsets(X, minimum=0):
    X = tuple(sorted(X))
    for r in range(minimum, len(X) + 1):
        for Y in combinations(X, r):
            yield frozenset(Y)


def fmt(S):
    return " ".join("".join(map(str, x)) for x in sorted(S))


def normalize(S, q, phases=False):
    rotations = range(3) if phases else [0]
    return min(fmt(tuple((i + t) % q for i in (x[j:] + x[:j])) for x in S)
               for t in range(q) for j in rotations)


def coarse():
    M = {(a, b): {(1 - a - b) % 3} for a, b in product(range(3), repeat=2)}
    M[2, 2].add(2)
    answers = set()
    for S in subsets(M):
        if len({x for x, y in S}) < 3:
            continue
        if all(M[a, d] & M[b, c] for (a, b), (c, d) in combinations(S, 2)):
            answers.add(fmt(S))
    assert answers == {"00 11 22", "01 12 20", "02 10 21"}
    print("Coarse relations:", sorted(answers))


def elementary(q, M):
    labels = set(range(q))
    pairs = list(combinations(range(q), 2))
    for a in labels:
        assert M[a, a] == {a, (a + 1) % q}
        assert all(M[a, b] != labels and len(M[a, b]) >= 2 for b in labels)
        assert not set.intersection(*(M[a, b] for b in labels))
    for a, b in pairs:
        assert min(len(M[a, t] & M[b, t]) for t in labels) <= 1
        triple = M[a, a], M[a, b], M[b, b]
        assert not set.intersection(*triple)
        if q in (4, 5):
            meets = [u & v for u, v in combinations(triple, 2)]
            if all(meets):
                assert q == 4 and all(len(z) == 1 for z in meets)
                D = set.union(*meets)
                assert any(not M[i, i] & M[j, j] for i, j in combinations(D, 2))
    rectangles = set()
    for R, S in repeat(subsets(labels, 2), 2):
        I = set.intersection(*(M[i, j] for i, j in product(R, S)))
        if I:
            rectangles.add((frozenset((R, S)), frozenset(I)))
    expected = set()
    if q == 4:
        for i in labels:
            R = frozenset({i, (i + 1) % 4})
            S = frozenset({(i + 1) % 4, (i + 3) % 4})
            expected.add((frozenset((R, S)), frozenset({(i + 2) % 4})))
    assert rectangles == expected


def maximal_cliques(U, out):
    # Maximal cliques in the graph where a pair has at least one output in U.
    adj = {x: {y for y in U if x != y and out[x, y]} for x in U}

    def visit(R, P, X):
        if not P and not X:
            yield R
            return
        pivot = max(P | X, key=lambda x: len(P & adj[x]))
        for v in P - adj[pivot]:
            yield from visit(R | {v}, P & adj[v], X & adj[v])
            P.remove(v)
            X.add(v)

    yield from visit(frozenset(), set(U), set())


def viable_sets(U, out, *, stop_first, full=lambda S: True):
    # If x,y have no completion within S, every valid subset loses x or y.
    # For maximal answers stop at the first valid set on each branch.
    # Otherwise visit the remaining subsets as well.
    seen = set()
    result = set()

    def visit(S):
        if not S or S in seen or not full(S):
            return
        seen.add(S)
        for x, y in repeat(S, 2):
            if not S & out[x, y]:
                visit(S - {x})
                visit(S - {y})
                return
        result.add(S)
        if not stop_first:
            for x in S:
                visit(S - {x})

    for S in maximal_cliques(U, out):
        visit(S)
    if stop_first:
        result = {S for S in result if not any(S < T for T in result)}
    return result


def phase_words(q, M):
    def outputs(p, s):
        masks = [M[p[i-1], s[i-1]] & M[p[i], s[(i+1) % 3]]
                 & M[p[(i+1) % 3], s[i]] for i in range(3)]
        return set(product(*masks))

    U = set(product(range(q), repeat=3))
    while True:
        new = {p for p in U if outputs(p, p) & U}
        if new == U:
            break
        U = new
    out = {(p, s): outputs(p, s) & U for p, s in product(U, repeat=2)}
    answer = viable_sets(U, out, stop_first=True)
    assert len(answer) == {4: 20, 5: 16}[q]
    table = {}
    for S in answer:
        W = {p for p in S if len(set(p)) > 1}
        assert all(out[p, s] & S <= W for p, s in product(W, repeat=2))
        def good(c):
            return (all(p.count(c) == 1 for p in W) and
                    all((p.index(c) + s.index(c) + h.index(c)) % 3 == 1
                        for p, s in product(W, repeat=2) for h in out[p, s] & W))
        assert any(good(c) for c in range(q))
        key = normalize(S, q, True)
        if fmt(S) == key:
            table[key] = min(c for c in range(q) if good(c)) if W else "-"
    assert set(table) == {normalize(S, q, True) for S in answer}
    print("Maximal phase sets:", len(answer))
    for k in sorted(table):
        print(" ", k, "|", table[k])


def disjoint(masks, q):
    if q == 0:
        return True
    if len(masks) < q:
        return False
    for j, x in enumerate(masks):
        if disjoint([y for y in masks[j+1:] if not x & y], q - 1):
            return True
    return False


def valid(q, S, out):
    """Covering, disjointness and closure tests. Equal inputs allowed."""
    masks = {S & out[x, y] for x, y in repeat(S, 2)}
    if frozenset() in masks or disjoint(sorted(masks, key=len), q):
        return False
    for x in S:
        R = {x}
        while len(R) < len(S):
            larger = R | set().union(*(S & out[u, v] for u, v in repeat(R, 2)))
            if R == larger:
                return False
            R = larger
    return True


def phased(S, out):
    # Solve v_x+v_y+v_z=1 mod 3 by exhaustive search, allowing equal cells.
    words = sorted(S)
    n = len(words)
    E = [(i, j, k) for i, j, k in repeat(range(n), 3)
         if words[k] in out[words[i], words[j]]]
    if any(i == k for i, j, k in E):
        return False
    # We may translate all values by a common residue, hence v[0]=0.
    for tail in product(range(3), repeat=n-1):
        v = (0,) + tail
        if all((v[i] + v[j] + v[k]) % 3 == 1 for i, j, k in E):
            return True
    return False


def pair_data(q, M):
    U = set(product(range(q), repeat=2))
    out = {}
    for x, y in product(U, repeat=2):
        a, b = x
        c, d = y
        out[x, y] = frozenset(product(M[a, d] & M[b, c], M[a, c]))
    return U, out


def extensions(X, Y, base):
    """Join two supports sharing the suffix/prefix of length one less."""
    Z = sorted({x + (y[-1],) for x in X for y in Y if x[1:] == y[:-1]})
    out = {(x, y): frozenset(z for z in Z
                             if all(z[i:i+2] in base[x[i:i+2], y[i:i+2]]
                                    for i in range(len(z) - 1)))
           for x, y in product(Z, repeat=2)}

    def visit(S, left, right, rest):
        if not rest:
            if not left and not right:
                yield S, out
            return
        if (not left <= {x[:-1] for x in rest}
                or not right <= {x[1:] for x in rest}):
            return
        x = rest[0]
        if all(out[x, y] for y in S | {x}):
            yield from visit(S | {x}, left - {x[:-1]}, right - {x[1:]},
                             [y for y in rest[1:] if out[x, y]])
        yield from visit(S, left, right, rest[1:])

    yield from visit(frozenset(), X, Y, Z)


def prefix(S):
    return frozenset(x[:-1] for x in S)


def suffix(S):
    return frozenset(x[1:] for x in S)


def prune(A):
    while True:
        both = set(map(prefix, A)) & set(map(suffix, A))
        new = {S for S in A if prefix(S) in both and suffix(S) in both}
        if new == A:
            return A
        A = new


def windows(q, M):
    U, base = pair_data(q, M)
    A = viable_sets(U, base, stop_first=False)
    A = {S for S in A if valid(q, S, base)}
    end_honest = {(x, y): frozenset(z for z in base[x, y]
                                    if z[1] in M[x[1], y[1]])
                  for x, y in product(U, repeat=2)}
    good = {fmt(S) for S in A if len({x[1] for x in S}) == q
            and valid(q, S, end_honest)}
    assert good == {" ".join(str(i)*2 for i in range(q))}
    A = prune({S for S in A if len({x[0] for x in S}) > 1 and not phased(S, base)})
    counts = [len(A)]
    for width in range(3, 6):
        A = prune({S for X in A for Y in A if suffix(X) == prefix(Y)
                   for S, out in extensions(X, Y, base)
                   if valid(q, S, out) and not phased(S, out)})
        counts.append(len(A))
    print("Surviving windows of widths 2 through 5:", counts)
    assert len(A) == len(set(map(prefix, A))) == len(set(map(suffix, A)))
    assert set(map(prefix, A)) == set(map(suffix, A))
    assert all(all(len({x[j] for x in S}) == len(S) for j in range(5)) for S in A)
    print("Window representatives:")
    for x in sorted({normalize(S, q) for S in A}):
        print(" ", x)
    ends = {normalize({x[-2:] for x in S}, q) for S in A}
    assert ends == {
        3: {"00 11 22", "01 12 20", "02 10 21", "02 10"},
        4: {"00 11 22 33", "03 21", "03 10 21", "01 13 20"},
        5: {"00 11 22 33 44", "02 13 24 30"}
    }[q]
    print("Last arrows:", sorted(ends))
    lag = {3: 2, 4: 6, 5: 12}[q]
    successor = {prefix(S): S for S in A}
    for S in A:
        f = {x[-2]: x[-1] for x in S}
        start = {x[-2]: x[-2] for x in S}
        if start == f:
            assert len(S) == q
            continue
        nxt = S
        for _ in range(1, lag):
            nxt = successor[suffix(nxt)]
            step = {x[-2]: x[-1] for x in nxt}
            f = {i: step[v] for i, v in f.items()}
        assert f != start


def triple_data(q, M):
    def outputs(x, y):
        masks = [M[x[i], y[i]] & M[x[(i+1) % 3], y[(i+2) % 3]]
                 & M[x[(i+2) % 3], y[(i+1) % 3]] for i in range(3)]
        return set(product(*masks))

    U = {x for x in product(range(q), repeat=3) if outputs(x, x)}
    out = {(x, y): outputs(x, y) & U for x, y in product(U, repeat=2)}
    def full(S):
        return all(len({x[j] for x in S}) == q for j in range(3))
    A = viable_sets(U, out, stop_first=False, full=full)
    answers = {fmt(S) for S in A if valid(q, S, out)}
    expected = {" ".join(str(i)*3 for i in range(q))}
    if q == 3:
        expected |= {"012 120 201", "021 102 210"}
    assert answers == expected
    print("Full triples:", sorted(answers))


if __name__ == "__main__":
    coarse()
    for q in (3, 4, 5):
        print(f"\nq = {q}")
        M = alphabet(q)
        elementary(q, M)
        if q >= 4:
            phase_words(q, M)
        windows(q, M)
        triple_data(q, M)
    print("\nAll checks passed.")

