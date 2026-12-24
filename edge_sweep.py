"""Proposition 5.1: the six numbers of GP(n,2) and the states of the strips, edge by edge.

Usage:  python edge_sweep.py gp N [N ...]   null pairs and bad pairs of GP(N,2)
        python edge_sweep.py strip SHIFT    strips of lengths 2 and 2+SHIFT, 5 and 5+SHIFT

gp:     for y = u_0, v_0 and every x != y, one line "six ..." with the numbers pi_e(y,x) of
        hamiltonian paths from y to x with last edge e, and l_e(y,x) of spanning lollipops with
        end y and branch vertex x that arrive at x by e. The edge e is given by its other end.
        Pass: no null pair and no bad pair.
strip:  Pass (this is the case SHIFT = 6): the states of the first two lengths are equal modulo 2
        and the supports of the last two are equal.
Exact integers only. The last line is PASS (exit status 0) or FAIL (exit status 1).
"""
import sys


def path_systems(vertices, edges, dangling):
    """The path systems of a graph with dangling edges, as a dict {pattern: number}.

    dangling is a list of pairs (name, vertex). In a path system every vertex has degree 2 and
    there is no cycle, so every path starts and ends with a dangling edge. The pattern is the
    sorted tuple of the pairs of names that are joined by a path.

    The edges are processed one after the other. The frontier holds the vertices with both
    processed and unprocessed edges, and the names of the processed dangling edges. A situation
    is a tuple with one entry for each frontier element c: c itself if it has degree 0 so far,
    the other end of its path if it is an end of a path, None if it has degree 2.
    """
    pos = {v: i for i, v in enumerate(vertices)}
    todo = [(max(pos[a], pos[b]), min(pos[a], pos[b]), a, b) for a, b in edges]
    todo += [(pos[v], -1, v, name) for name, v in dangling]
    todo.sort(key=lambda t: t[:2])
    names = {name for name, _ in dangling}
    first, last = {}, {}
    for i, (_, _, a, b) in enumerate(todo):
        for c in (a, b):
            first.setdefault(c, i)
            last[c] = i
    frontier = []
    count = {(): 1}
    for i, (_, _, a, b) in enumerate(todo):
        for c in (a, b):
            if first[c] == i:
                frontier.append(c)
                count = {s + (c,): k for s, k in count.items()}
        at = {c: j for j, c in enumerate(frontier)}
        finished = [at[c] for c in (a, b) if last[c] == i and c not in names]
        keep = [j for j in range(len(frontier)) if j not in finished]
        new = {}
        for s, k in count.items():
            choices = [s]                               # the edge ab is not used
            end_a, end_b = s[at[a]], s[at[b]]
            if end_a is not None and end_b is not None and end_a != b:
                t = list(s)                             # it is used; it closes no cycle
                if end_a != a:
                    t[at[a]] = None
                if end_b != b:
                    t[at[b]] = None
                t[at[end_a]] = end_b
                t[at[end_b]] = end_a
                choices.append(t)
            for t in choices:
                if all(t[j] is None for j in finished):     # a finished vertex has degree 2
                    key = tuple(t[j] for j in keep)
                    new[key] = new.get(key, 0) + k
        frontier = [frontier[j] for j in keep]
        count = new
    result = {}
    for s, k in count.items():                          # only names are left in the frontier
        pairs = {tuple(sorted((c, d))) for c, d in zip(frontier, s) if d != c}
        pattern = tuple(sorted(pairs))
        result[pattern] = result.get(pattern, 0) + k
    return result


def petersen(n):
    """GP(n,2); the vertex u_i is 2i and v_i is 2i+1"""
    edges = []
    for i in range(n):
        edges += [(2*i, 2*((i+1) % n)), (2*i, 2*i+1), (2*i+1, 2*((i+2) % n)+1)]
    return edges


def label(v):
    return "uv"[v % 2] + str(v // 2)


def six_numbers(n, y, x):
    """(neighbours of x, the numbers pi_e(y,x), the numbers l_e(y,x)), e in the order of the neighbours

    x is deleted and its three edges are dangling edges 0, 1, 2. One more dangling edge Y at y
    is the start of the path or lollipop: if it is used, y has degree 1 without it.
    """
    edges = petersen(n)
    nb = sorted(a + b - x for a, b in edges if x in (a, b))
    count = path_systems([v for v in range(2*n) if v != x],
                         [e for e in edges if x not in e],
                         [("Y", y)] + [(str(j), w) for j, w in enumerate(nb)])
    pi = [count.get(((str(j), "Y"),), 0) for j in range(3)]
    lol = [count.get(tuple(sorted([(str(j), "Y"), others])), 0)
           for j, others in enumerate([("1", "2"), ("0", "2"), ("0", "1")])]
    return nb, pi, lol


def run_gp(ns):
    total = 0
    for n in ns:
        for y in (0, 1):
            null = bad = 0
            for x in range(2*n):
                if x == y:
                    continue
                nb, pi, lol = six_numbers(n, y, x)
                null += all(k % 2 == 0 for k in pi + lol)
                bad += sum(pi) == 0
                print(f"six n={n} y={label(y)} x={label(x)} pi",
                      *(f"{label(w)}:{k}" for w, k in zip(nb, pi)), "l",
                      *(f"{label(w)}:{k}" for w, k in zip(nb, lol)))
            print(f"GP({n},2) y={label(y)}: {2*n-1} vertices x, null pairs {null}, bad pairs {bad}",
                  flush=True)
            total += null + bad
    return total == 0


def strip_state(length):
    """The state of the strip with columns 1, ..., length: {pattern: number}

    The dangling edges on the left are a at u_1, b at v_1, c at v_2; those on the right are
    A at u_L, B at v_(L-1), C at v_L. So equal patterns of two strips have equal names.
    """
    columns = range(1, length + 1)
    vertices = [(i, t) for i in columns for t in "uv"]
    edges = [((i, "u"), (i, "v")) for i in columns]
    edges += [((i, "u"), (i+1, "u")) for i in columns if i+1 <= length]
    edges += [((i, "v"), (i+2, "v")) for i in columns if i+2 <= length]
    return path_systems(vertices, edges,
                        [("a", (1, "u")), ("b", (1, "v")), ("c", (2, "v")),
                         ("A", (length, "u")), ("B", (length-1, "v")), ("C", (length, "v"))])


def run_strip(shift):
    odd, support = {}, {}
    for length in (2, 2+shift, 5, 5+shift):
        state = strip_state(length)
        odd[length] = {p for p, k in state.items() if k % 2}
        support[length] = {p for p, k in state.items() if k}
        print(f"strip of length {length}: {sum(state.values())} path systems,",
              f"{len(support[length])} patterns with a positive number, {len(odd[length])} with an odd number")
    same_odd = odd[2] == odd[2+shift]
    same_support = support[5] == support[5+shift]
    print(f"states of lengths 2 and {2+shift} equal modulo 2: {same_odd}")
    print(f"supports of lengths 5 and {5+shift} equal: {same_support}")
    return same_odd and same_support


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "gp":
        passed = run_gp([int(a) for a in sys.argv[2:]])
    elif len(sys.argv) == 3 and sys.argv[1] == "strip":
        passed = run_strip(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
    print("PASS" if passed else "FAIL")
    sys.exit(0 if passed else 1)
