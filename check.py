"""Exact finite checks for the single-hypergraph rational realization theorem.
Run with Python 3.10 or later, with assertions enabled.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement as cwr
from math import comb, gcd


def T(r, x):
    assert 0 <= x < Q(1, r)
    y = 1/(r+1-r*x)
    assert Q(1, r+1) <= y < Q(1, r)
    assert 1-r*y+r*x*y == y and 1-(1-y)/(r*y) == x
    return y


def check_recurrence(N):
    count = maxdepth = 0
    for q in range(2, N+1):
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            count += 1
            z = Q(p, q)
            seq = []
            while z != 0:
                a, b = z.numerator, z.denominator
                r = (b-1)//a
                x = Q((r+1)*a-b, r*a)
                assert T(r, x) == z and x.numerator < a
                seq.append(r)
                z = x
            for r in reversed(seq):
                z = T(r, z)
            assert z == Q(p, q) and len(seq) <= p
            maxdepth = max(maxdepth, len(seq))
    print(f"fractions: {count} targets, denominators 2..{N}, max depth {maxdepth}")


def crossing(k, r, B, repeats=False):
    """Truth table for a crossing edge. B is a tuple of B colors."""
    assert 1 <= len(B) < k
    if len(B) == 1:
        return not repeats
    if len(B) == 2:
        return B[0] == B[1]
    if len(B) == 3:
        return len(set(B)) > 1
    if len(B) == 4:
        for t, a in enumerate(B):
            i, j, l = B[:t]+B[t+1:]
            if i == j == l and a != (i+1) % r:
                return False
    return True


def check_profiles():
    count = forced1 = forced2 = 0
    for k in range(6, 11):
        M = 2*comb(k-1, 2)+1
        for r in range(2, 8):
            assert r*(1-Q(comb(k-1, 2), M)) > 1
            prob = Q(1)
            for j in range(k-1):
                prob *= Q(M-j, M)
            assert r*prob > 1
            for h in range(1, k):
                for B in cwr(range(r), h):
                    count += 1
                    if h == k-1:
                        assert crossing(k, r, B)
                        continue
                    # Candidate classes of B that work for the entire root.
                    choices = {i for i in range(r) if crossing(k, r, B+(i,))}
                    assert choices
                    if h == 1:
                        assert choices == {B[0]}
                        assert not crossing(k, r, B, repeats=True)
                        forced1 += 1
                    if h == 3 and len(set(B)) == 1:
                        assert choices == {(B[0]+1) % r}
                        assert not crossing(k, r, B)
                        forced2 += 1
    # The final pure-B test exposes the low-uniformity obstruction.
    assert not crossing(5, 2, (0, 0, 0, 0))
    print(f"crossing: {count} profiles, k=6..10, r=2..7, "
          f"forced preservation/shift = {forced1}/{forced2}")


def check_multiplicities():
    total = 0
    for r in range(2, 11):
        for e in range(1, r):
            for seq in cwr(range(r), e):
                n = Counter(seq)
                assert sum(max(n[i], n[(i-1) % r]) for i in range(r)) > e
                total += 1
    print(f"separated sets: {total} multiplicity vectors, r=2..10")


def five_permutations(r):
    pi = tuple((-i) % r if r % 2 else (i ^ 1) for i in range(r))
    tau = pi[1:]+pi[:1]
    assert sorted(pi) == list(range(r)) == sorted(tau)
    assert all(pi[pi[i]] == i and pi[i] != tau[i] for i in range(r))
    assert {i for i in range(r) if pi[i] == i} == ({0} if r % 2 else set())
    return pi, tau


def five_edge(r, verts, pi, tau):
    # The label constraint for A^4 B is checked separately in check_five.
    colors = [i for i, _ in verts]
    if len(verts) == 1:
        return r % 2 == 0 or colors[0] in (1, r-1)
    if len(verts) == 2:
        return colors[1] == pi[colors[0]]
    if len(verts) == 3:
        if len(set(colors)) == 3:
            if r % 2 and 1 in colors:
                x, y = sorted(set(colors)-{1})
                return y != pi[x]
            return True
        if r == 2:
            if len(set(colors)) == 1:
                return True
            return len(set(verts)) == 3
        for i, j in combinations(range(3), 2):
            if colors[i] == colors[j] and colors[3-i-j] != tau[colors[i]]:
                return False
        return True
    assert len(verts) == 4
    return True


def check_five(R):
    profiles = pivots = labels = support = 0
    for r in range(2, R+1):
        pi, tau = five_permutations(r)
        C = range(r)
        marks = (0, 1) if r == 2 else (0,)
        copies = tuple((i, h) for i in C for h in marks)
        for H in range(4):
            for B in cwr(copies, H):
                profiles += 1
                out = sorted(w for w in copies if five_edge(r, B+(w,), pi, tau))
                colors = {i for i, _ in out}
                if H == 0:
                    M = 13
                    prob = Q(1)
                    for t in range(4):
                        prob *= Q(M-t, M)
                    assert prob*len(out) > len(marks)
                    continue
                assert len(out) >= len(marks)
                if H == 1:
                    assert colors == {pi[B[0][0]]}
                if H == 2 and B[0] == B[1]:
                    i = B[0][0]
                    assert colors == {tau[i]}
                    assert five_edge(r, B, pi, tau) == bool(r % 2 and i == 0)
                if r % 2 and H == 2 and (1, 0) in B:
                    d = B[0][0]+B[1][0]-1
                    if d != r-1:
                        assert not five_edge(r, B, pi, tau)
                        assert pi[d] not in colors
                        pivots += 1
        for i in C:
            for row in product(range(4), repeat=3):
                labels += 1
                possible = any(len(set(row+(m,))) == 4 for m in range(4))
                assert possible == (len(set(row)) == 3)
                if r % 2 and i not in (r-1, 1):
                    assert pi[i] not in (r-1, 1)
        if not r % 2:
            continue
        a, b, j = r-1, 1, 0
        assert (pi[a], pi[b], tau[j], tau[a]) == (b, a, a, j)
        def new_colors(S):
            return {pi[i] for i in S} | {tau[i] for i in S if i != j}
        for n in range(2, r):
            for subset in combinations(C, n):
                S = set(subset)
                support += 1
                U = new_colors(S)
                if len(U) == n:
                    assert a in S and b not in S and a not in U
                    assert len(new_colors(U)) > n
                if j in S:
                    Y = {tau[i] for i in S if i != j}
                    assert len(Y) == n-1 and a not in Y
                    if len(new_colors(Y)) < n:
                        assert Y == {j} and n == 2
                        assert {a, b}.isdisjoint(new_colors(Y))
    print(f"five-uniform: r=2..{R}, profiles={profiles}, pivot tests={pivots}, "
          f"label lists={labels}, proper supports={support}")


def check_edge_lists():
    """Exhaust all small collections of equal-size subsets as neighborhoods.
    Lists with repetitions have immediate intersections.
    """
    total = disjoint = 0
    for n in range(3, 10):
        for r in range(1, 5):
            d = n//(r+1)+1
            if r >= 3 and n >= 8:
                continue
            sets = [sum(1 << i for i in S) for S in combinations(range(n), d)]
            for group in combinations(sets, r+1):
                total += 1
                assert any(x & y for x, y in combinations(group, 2))
            for group in combinations(sets, r):
                if any(x & y for x, y in combinations(group, 2)):
                    continue
                disjoint += 1
                union = 0
                for x in group:
                    union |= x
                assert union.bit_count() == r*d
                # At g = 1/(r+1) the input density is zero.
                assert union.bit_count()-(n-d) > 0
    print(f"intersection: {total} lists of r+1 distinct sets, "
          f"{disjoint} disjoint r-lists")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_recurrence(160)
    check_profiles()
    check_five(15)
    check_edge_lists()
    check_multiplicities()
    print("All finite checks passed.")
