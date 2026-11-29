"""Data of the counterexample for the Lean files. tools/gen.py uses this module."""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent.parent))
import verify as V  # noqa: E402


def bfs_order(cells):
    cs = set(cells)
    start = min(cells)
    order = [start]
    par = {start: None}
    i = 0
    while i < len(order):
        c = order[i]
        i += 1
        for d in V.CELLDIR:
            x = V.add(c, d)
            if x in cs and x not in par:
                par[x] = c
                order.append(x)
    assert len(order) == len(cells)
    return order, par


CELLS, _PAR = bfs_order(V.C52)
IDX = {c: i for i, c in enumerate(CELLS)}
H = len(CELLS)
PARL = [0] + [IDX[_PAR[c]] for c in CELLS[1:]]
assert all(PARL[i] < i for i in range(1, H))
ADJ = [[IDX[V.add(c, d)] for d in V.CELLDIR if V.add(c, d) in IDX] for c in CELLS]
NBRL = [sum(1 << j for j in a) for a in ADJ]


def parts():
    """A maximum matching of the tree of hexagons: pairs of adjacent hexagons and single ones."""
    used = [False] * H
    ps = []
    for i in range(H - 1, 0, -1):  # leaves first (reverse BFS order)
        p = PARL[i]
        if not used[i] and not used[p]:
            used[i] = used[p] = True
            ps.append([p, i])
    ps += [[i] for i in range(H) if not used[i]]
    # The order matters for the size of the enumeration: parts near the root come first.
    return ps[::-1]


PARTS = parts()


def kekule():
    """The Kekule structure in which each hexagon is alternating. Directed pairs."""
    cs = set(CELLS)
    es = set()
    for c in CELLS:
        cor = V.corners(c)
        ring = [(cor[i], cor[(i + 1) % 6]) for i in range(6)]
        shared = [i for i in range(6)
                  if any(V.add(c, d) in cs and set(ring[i]) <= set(V.corners(V.add(c, d)))
                         for d in V.CELLDIR)]
        par = {i % 2 for i in shared}
        assert len(par) == 1
        p = par.pop()
        for i in range(p, 6, 2):
            es.add(ring[i])
            es.add((ring[i][1], ring[i][0]))
    return sorted(es)


KL = kekule()

SYS = V.System(CELLS)
VERTS = SYS.verts
assert len({e[0] for e in KL}) == len(KL) == len(VERTS)
VHEX = [[i for i, c in enumerate(CELLS) if v in V.corners(c)] for v in VERTS]
VNB = [[SYS.verts[w] for w in SYS.nb[SYS.vid[v]]] for v in VERTS]


def independent_sets(k):
    """Masks of all sets of k pairwise nonadjacent hexagons, in increasing order."""
    sfx = [V.independence_bound(NBRL, (1 << H) - (1 << i)) for i in range(H + 1)]
    out = []

    def rec(i, m, banned, left):
        if left == 0:
            out.append(m)
            return
        if sfx[i] < left:
            return
        if not banned >> i & 1:
            rec(i + 1, m | 1 << i, banned | NBRL[i], left - 1)
        rec(i + 1, m, banned, left)

    rec(0, 0, 0, k)
    return sorted(out)


def enum_parts(ps, k, ch):
    """The same function as enumParts in Lean."""
    if not ps:
        return [ch]
    p = ps[0]
    out = [] if k == 0 else enum_parts(ps[1:], k - 1, ch)
    for c in p:
        if all(c not in ADJ[y] for y in ch):
            out += enum_parts(ps[1:], k, [c] + ch)
    return out


CALLS = [0]


def pm_count(R):
    """The same function as pmCount in Lean (with the true neighbours)."""
    CALLS[0] += 1
    if not R:
        return 1
    v, rest = R[0], R[1:]
    t = 0
    for w in VNB[VERTS.index(v)]:
        if w in rest:
            t += pm_count([x for x in rest if x != v and x != w])
    return t


def rest_list(l):
    return [v for v, hx in zip(VERTS, VHEX) if all(i not in l for i in hx)]


if __name__ == '__main__':
    print('parts', len(PARTS), [len(p) for p in PARTS].count(2), 'pairs')
    for k, skip in ((27, 0), (26, 1)):
        ls = [l for l in enum_parts(PARTS, skip, []) if len(set(l)) == k]
        CALLS[0] = 0
        tot = sum(pm_count(rest_list(l)) for l in ls)
        print('k', k, 'lists', len(ls), 'all lists', len(enum_parts(PARTS, skip, [])),
              'sum of pmCount', tot, 'calls', CALLS[0])
    for k in (25, 26, 27, 28):
        print('independent sets of size', k, len(independent_sets(k)))
