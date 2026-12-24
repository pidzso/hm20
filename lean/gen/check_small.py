"""Brute-force check of the small graphs and of the parity statement.
Usage: python check_small.py      (standard library only, prints to the screen)"""
from itertools import combinations, permutations

K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
PRISM = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
K33 = [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]


def cycles(verts, edges):
    """edge sets of the hamiltonian cycles of the subgraph induced on verts"""
    adj = {frozenset(e) for e in edges}
    first, rest = verts[0], verts[1:]
    out = set()
    if len(verts) < 3:
        return out
    for perm in permutations(rest):
        c = (first,) + perm + (first,)
        es = [frozenset(c[i:i + 2]) for i in range(len(c) - 1)]
        if all(e in adj for e in es):
            out.add(frozenset(es))
    return out


def paths(verts, edges, y, x):
    adj = {frozenset(e) for e in edges}
    for perm in permutations([v for v in verts if v not in (x, y)]):
        p = (y,) + perm + (x,)
        if all(frozenset(p[i:i + 2]) in adj for i in range(len(p) - 1)):
            yield p


for name, n, edges, want in (("K4", 4, K4, 3), ("prism", 6, PRISM, 3), ("K33", 6, K33, 6)):
    got = len(cycles(list(range(n)), edges))
    deleted = [len(cycles([v for v in range(n) if v != y], edges)) for y in range(n)]
    print(name, "hamiltonian cycles", got, "expected", want, "| after deleting a vertex", deleted)
    assert got == want

graphs = cases = bad = control = 0
allp = list(combinations(range(6), 2))
for mask in range(1 << 15):
    edges = [allp[i] for i in range(15) if mask >> i & 1]
    deg = [sum(v in e for e in edges) for v in range(6)]
    odd = all(d % 2 for d in deg)
    if not odd and mask % 97:      # a sample of the other graphs is the control
        continue
    graphs += odd
    es = {frozenset(e) for e in edges}
    for y in range(6):
        cyc = cycles([v for v in range(6) if v != y], edges)
        for x in range(6):
            if x == y:
                continue
            ps = list(paths(range(6), edges, y, x))
            for w in range(6):
                if w in (x, y) or frozenset((x, w)) not in es:
                    continue
                a = sum(p[-2] == w for p in ps)
                b = sum(frozenset((x, w)) in c for c in cyc)
                if odd:
                    cases += 1
                    bad += (a - b) % 2
                else:
                    control += (a - b) % 2
print("parity statement, all labelled graphs of order 6 with odd degrees:", graphs, "graphs,",
      cases, "cases,", bad, "violations; violations in a sample of other graphs:", control)
assert bad == 0 and control > 0
