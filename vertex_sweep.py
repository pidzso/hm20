"""Proposition 5.1: the states of the strips, vertex by vertex.

Usage:  python vertex_sweep.py SHIFT    strips of lengths 2 and 2+SHIFT, 5 and 5+SHIFT

The vertices are processed column by column. An edge is open if exactly one of its ends has been
processed; the six dangling edges stay open for ever. A situation says for every open edge
whether it is unused, or else which open edge is at the other end of its path.
Pass (this is the case SHIFT = 6): the states of the first two lengths are equal modulo 2 and the
supports of the last two are equal. Exact integers only. The last line is PASS (exit status 0) or
FAIL (exit status 1).
"""
import sys

UNUSED = "-"


def add_vertex(situation, edges, unused):
    """Process a vertex with the three given edges, all used but one.

    Returns the new situation, or None if this is not possible.
    """
    partner = dict(situation)
    already_open = [e for e in edges if e in partner]
    if partner.setdefault(unused, UNUSED) != UNUSED:
        return None
    e, f = [g for g in edges if g != unused]
    p, q = partner.setdefault(e, e), partner.setdefault(f, f)
    if UNUSED in (p, q) or p == f:                      # p == f: e and f would close a cycle
        return None
    partner[p], partner[q] = q, p
    for g in already_open:
        del partner[g]
    return frozenset(partner.items())


def strip_state(length):
    """The state of the strip with columns 1, ..., length: {pattern: number}"""
    # ("u", i) is the edge u_i u_(i+1), ("v", i) is v_i v_(i+2), ("s", i) is u_i v_i
    count = {frozenset(): 1}
    for i in range(1, length + 1):
        for edges in ([("u", i-1), ("s", i), ("u", i)], [("s", i), ("v", i-2), ("v", i)]):
            new = {}
            for situation, k in count.items():
                for unused in edges:
                    t = add_vertex(situation, edges, unused)
                    if t is not None:
                        new[t] = new.get(t, 0) + k
            count = new
    # names of the dangling edges that do not depend on the length
    name = {("u", 0): "left u", ("v", -1): "left v, first", ("v", 0): "left v, second",
            ("u", length): "right u", ("v", length-1): "right v, first",
            ("v", length): "right v, second", UNUSED: UNUSED}
    return {frozenset((name[e], name[f]) for e, f in s): k for s, k in count.items()}


def main(shift):
    lengths = (2, 2+shift, 5, 5+shift)
    state = {length: strip_state(length) for length in lengths}
    odd = {length: {p for p, k in state[length].items() if k % 2} for length in lengths}
    for length in lengths:
        print(f"strip of length {length}: {sum(state[length].values())} path systems,",
              f"{len(state[length])} patterns with a positive number, {len(odd[length])} with an odd number")
    same_odd = odd[2] == odd[2+shift]
    same_support = state[5].keys() == state[5+shift].keys()
    print(f"states of lengths 2 and {2+shift} equal modulo 2: {same_odd}")
    print(f"supports of lengths 5 and {5+shift} equal: {same_support}")
    return same_odd and same_support


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    passed = main(int(sys.argv[1]))
    print("PASS" if passed else "FAIL")
    sys.exit(0 if passed else 1)
