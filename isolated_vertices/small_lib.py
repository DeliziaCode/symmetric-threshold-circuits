"""Library for the exact lower-bound certificates of the small cases n = 5, 6, 7 (Appendix D of the note on
symmetric depth-two threshold circuits for the parity of the number of isolated vertices).

Needs Python 3.9+ and numpy.  All arithmetic that decides a statement is exact (Python integers, or int64 numpy
arrays whose values are checked to stay below 2**62 before use).

CONVENTIONS (the statement of every file in data/isolated_vertices/small567/ is made in these terms)
* Vertices 0..n-1.  The C(n,2) vertex pairs are numbered in graph6 order: (0,1),(0,2),(1,2),(0,3),(1,3),(2,3),...
  A graph is a set of pairs (edges), stored as an integer bit mask: bit e is set when pair e is an edge.
  graph6 strings are decoded in this order.  I(G) is the number of isolated vertices; s(G) = +1 when I(G) is odd and
  -1 when it is even; m(G) is the number of edges.
* A TYPE is a coloring of the pairs (a list giving the block number of each pair).  Its GATES are the distinct
  images of the coloring under the n! relabelings of the vertices; their number is the index of the type.  A gate
  reads the vector q of the numbers of edges of a graph in each of its blocks (its block counts).  The grid of the
  type is the box of all q with 0 <= q_b <= (size of block b).  For a class G (a graph) and a grid point q let
  cnt(G, q) be the number of gates of the type whose block counts on G equal q (a class function of G).
* A halfspace dichotomy of the grid is a set S = {q : c.q >= t} with integer c, t.  The column of S on a graph G is
  N_S(G) = sum_{q in S} cnt(G, q) = the number of gates of the type that fire on G when the gate is
  [c.q >= t] (the same threshold on every gate of the type).
* A RAY for a list of fixed gates and a list of free types is a vector y >= 0, y != 0, of integers indexed by
  isomorphism classes of graphs with
    (R1) for every m: sum over the classes with m edges of s(G) y(G) = 0;
    (R2) for every fixed gate (type, S): sum_G s(G) y(G) N_S(G) = 0;
    (R3) for every free type and every grid point q: sum_G s(G) y(G) cnt(G, q) = 0.
  FACT (taken from the note, Lemma F; its easy direction is two lines): if a ray exists, no circuit made of the
  fixed gates' orbits, any gates whatever of the free types and any gates that read only the edge count computes
  the parity of the number of isolated vertices.  (Sum y(G) s(G) (L(G) - theta) over the classes; each term has
  the sign of the output error, and the sum vanishes by R1-R3.)
* A NODE claims: for the fixed gates and free types of the node and EVERY halfspace dichotomy S of the grid of its
  slot type (the grid restricted to one edge count m if the node says so), a ray exists for the fixed gates plus
  (slot type, S).  Evidence: integer vectors y_1..y_k satisfying R1-R3 for the node's fixed gates and free types
  (and the slot's own R1).  A dichotomy S is KILLED when l_j(S) = sum_{q in S} F_j(q) is 0 for some j or has both
  signs over j, where F_j(q) = sum_G s(G) y_j(G) cnt(G, q); a positive combination of y_i and y_j is then a
  ray for S.  A dichotomy that is not killed must appear among the node's children, up to the equivalence
  "same column up to adding a function of m, a nonzero factor and complement" (the key below); the child node then
  carries the dichotomy as a fixed gate.  This equivalence is sound for rays, which satisfy R1.  It is NOT sound
  for the vectors of a node of kind 'runs' (they are balanced on two runs of edge counts only, not on every m), so
  on a path that leads to a 'runs' node every dichotomy must match its child up to a constant, a nonzero factor and
  complement only (the exact key below): the child then carries the dichotomy's own column.
"""
import itertools
import math
import hashlib
import functools
from collections import defaultdict

import numpy as np

# ----------------------------------------------------------------------------------------------- graphs


def pair_list(n):
    return [(i, j) for j in range(1, n) for i in range(j)]


_PERM_CACHE = {}


def perm_tables(n):
    """perms: list of tuples; pm[p][e] = index of the image of pair e under perm p."""
    if n in _PERM_CACHE:
        return _PERM_CACHE[n]
    pl = pair_list(n)
    pid = {p: k for k, p in enumerate(pl)}
    perms = list(itertools.permutations(range(n)))
    pm = [[pid[tuple(sorted((p[a], p[b])))] for (a, b) in pl] for p in perms]
    _PERM_CACHE[n] = (perms, pm)
    return perms, pm


def g6_decode(s, n):
    assert ord(s[0]) - 63 == n, 'wrong vertex count in ' + s
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        assert 0 <= v < 64
        bits += [(v >> (5 - k)) & 1 for k in range(6)]
    ne = n * (n - 1) // 2
    assert len(bits) >= ne and not any(bits[ne:]), 'bad graph6 length/padding in ' + s
    mask = 0
    for e in range(ne):
        if bits[e]:
            mask |= 1 << e
    return mask


def g6_encode(mask, n):
    ne = n * (n - 1) // 2
    bits = [(mask >> e) & 1 for e in range(ne)]
    bits += [0] * (-len(bits) % 6)
    out = chr(63 + n)
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k + 6]:
            v = (v << 1) | b
        out += chr(63 + v)
    return out


class Canon:
    """Canonical form (minimum image over all relabelings) by table lookup."""

    def __init__(self, n):
        self.n = n
        perms, pm = perm_tables(n)
        ne = n * (n - 1) // 2
        self.nc = (ne + 7) // 8
        tab = np.zeros((len(perms), self.nc, 256), dtype=np.int64)
        for pi, img in enumerate(pm):
            for c in range(self.nc):
                for v in range(256):
                    r = 0
                    for b in range(8):
                        if (v >> b) & 1 and 8 * c + b < ne:
                            r |= 1 << img[8 * c + b]
                    tab[pi, c, v] = r
        self.tab = tab
        self.idx = np.arange(self.nc)

    def __call__(self, mask):
        chunks = np.array([(mask >> (8 * c)) & 255 for c in range(self.nc)])
        imgs = np.bitwise_or.reduce(self.tab[:, self.idx, chunks], axis=1)
        return int(imgs.min())


def burnside_classes(n):
    """Number of isomorphism classes of graphs on n vertices (Burnside)."""
    perms, pm = perm_tables(n)
    ne = n * (n - 1) // 2
    tot = 0
    for img in pm:
        seen = [False] * ne
        cyc = 0
        for e in range(ne):
            if not seen[e]:
                cyc += 1
                x = e
                while not seen[x]:
                    seen[x] = True
                    x = img[x]
        tot += 2 ** cyc
    assert tot % len(perms) == 0
    return tot // len(perms)


def popcount(x):
    return bin(x).count('1')


def isolated(mask, n):
    pl = pair_list(n)
    deg = [0] * n
    for e, (a, b) in enumerate(pl):
        if (mask >> e) & 1:
            deg[a] += 1
            deg[b] += 1
    return sum(1 for d in deg if d == 0)


class Universe:
    """All isomorphism classes of graphs on n vertices, as listed in a data file, verified."""

    def __init__(self, n, g6list):
        self.n = n
        self.canon = Canon(n)
        self.masks = [g6_decode(s, n) for s in g6list]
        cn = [self.canon(x) for x in self.masks]
        assert len(set(cn)) == len(cn), 'two listed graphs are isomorphic'
        assert len(cn) == burnside_classes(n), 'the list has %d graphs, there are %d classes' % (len(cn), burnside_classes(n))
        self.cn = cn
        self.index = {c: i for i, c in enumerate(cn)}
        self.g6 = list(g6list)
        self.num = len(cn)
        self.s = np.array([1 if isolated(x, n) % 2 else -1 for x in self.masks], dtype=np.int64)
        self.m = np.array([popcount(x) for x in self.masks], dtype=np.int64)
        self.layers = sorted(set(self.m.tolist()))

    def class_of(self, g6):
        return self.index[self.canon(g6_decode(g6, self.n))]


# ----------------------------------------------------------------------------------------------- types


class GateType:
    def __init__(self, n, coloring, name=''):
        self.n = n
        self.name = name
        self.coloring = tuple(coloring)
        perms, pm = perm_tables(n)
        ne = n * (n - 1) // 2
        assert len(coloring) == ne
        self.nb = max(coloring) + 1
        assert sorted(set(coloring)) == list(range(self.nb))
        self.sizes = [coloring.count(b) for b in range(self.nb)]
        imgs = set()
        for img in pm:
            c2 = [0] * ne
            for e in range(ne):
                c2[img[e]] = coloring[e]
            imgs.add(tuple(c2))
        self.images = sorted(imgs)
        self.index = len(self.images)
        self.bmasks = [[sum(1 << e for e in range(ne) if c[e] == b) for b in range(self.nb)] for c in self.images]
        self.grid = list(itertools.product(*[range(s + 1) for s in self.sizes]))
        self.gidx = {q: i for i, q in enumerate(self.grid)}
        self.radix = [1] * self.nb
        for b in range(self.nb - 2, -1, -1):
            self.radix[b] = self.radix[b + 1] * (self.sizes[b + 1] + 1)

    def block_counts(self, mask):
        return [tuple(popcount(mask & bm) for bm in bms) for bms in self.bmasks]

    def cnt_matrix(self, uni):
        """int64 matrix (classes x grid): number of gates whose block counts on the class equal the grid point."""
        M = np.zeros((uni.num, len(self.grid)), dtype=np.int64)
        for g, mask in enumerate(uni.masks):
            for q in self.block_counts(mask):
                M[g, sum(a * r for a, r in zip(q, self.radix))] += 1
        return M


# ------------------------------------------------------------------------------ halfspace dichotomies


def _prim(v):
    g = 0
    for x in v:
        g = math.gcd(g, abs(x))
    return tuple(x // g for x in v) if g else tuple(v)


def _canon_sign(v):
    for x in v:
        if x != 0:
            return tuple(v) if x > 0 else tuple(-y for y in v)
    return tuple(v)


def _cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def _cmp_angle(a, b):
    """order of 2D vectors by angle in [0, 2 pi)"""
    ha = 0 if (a[1] > 0 or (a[1] == 0 and a[0] > 0)) else 1
    hb = 0 if (b[1] > 0 or (b[1] == 0 and b[0] > 0)) else 1
    if ha != hb:
        return ha - hb
    cr = a[0] * b[1] - a[1] * b[0]
    return -1 if cr > 0 else (1 if cr < 0 else 0)


def generic_directions(points):
    """points: list of integer tuples of one length k in {1,2,3} spanning R^k affinely.
    Returns (dirs, ncells_expected): `dirs` are integer vectors c, at least one in every open cell of the arrangement
    of the hyperplanes {c : c.(p - p') = 0} (p != p' points), so that every halfspace dichotomy {q : c.q >= t} of the
    point set is a prefix (in decreasing order of c.q) of the order given by some listed c, up to complement
    (complements are prefixes of the reversed order of -c, which is not listed when k = 3).  `ncells_expected` is the
    number of cells computed from the arrangement (a separate formula); the caller compares it with the number of
    distinct orders found.  For k = 3 only half of the cells are listed (those meeting a ray with canonical sign), and
    `ncells_expected` is the number of such cells counted as the total divided by 2 is NOT used: see below."""
    k = len(points[0])
    pts = [tuple(p) for p in points]
    normals = set()
    for a in range(len(pts)):
        for b in range(a + 1, len(pts)):
            d = tuple(pts[b][i] - pts[a][i] for i in range(k))
            normals.add(_canon_sign(_prim(d)))
    normals = sorted(normals)
    if k == 1:
        return [(1,), (-1,)], 2
    if k == 2:
        rays = set()
        for (dx, dy) in normals:
            r = (-dy, dx)
            rays.add(r)
            rays.add((dy, -dx))
        rays = sorted(rays, key=lambda v: _CK(v))
        out = []
        for i in range(len(rays)):
            r1, r2 = rays[i], rays[(i + 1) % len(rays)]
            cr = r1[0] * r2[1] - r1[1] * r2[0]
            if cr > 0:
                out.append((r1[0] + r2[0], r1[1] + r2[1]))
            else:
                out.append((-r1[1], r1[0]))
        return out, len(rays)
    assert k == 3
    nrm = np.array(normals, dtype=np.int64)
    # rays = intersections of two critical planes; group the planes through each ray
    through = defaultdict(set)
    nn = len(normals)
    for a in range(nn):
        na = nrm[a]
        # cross with all later normals
        B = nrm[a + 1:]
        if len(B) == 0:
            continue
        cx = np.stack([na[1] * B[:, 2] - na[2] * B[:, 1], na[2] * B[:, 0] - na[0] * B[:, 2],
                       na[0] * B[:, 1] - na[1] * B[:, 0]], axis=1)
        g = np.gcd(np.gcd(np.abs(cx[:, 0]), np.abs(cx[:, 1])), np.abs(cx[:, 2]))
        ok = g > 0
        cx = cx[ok] // g[ok][:, None]
        bb = np.nonzero(ok)[0] + a + 1
        # canonical sign: first nonzero positive
        sgn = np.where(cx[:, 0] != 0, np.sign(cx[:, 0]), np.where(cx[:, 1] != 0, np.sign(cx[:, 1]), np.sign(cx[:, 2])))
        cx = cx * sgn[:, None]
        for row, b in zip(cx.tolist(), bb.tolist()):
            t = tuple(row)
            through[t].add(a)
            through[t].add(b)
    nrays = len(through)
    # number of cells of the central arrangement in R^3: 2 + 2 * sum over projective rays (m_p - 1)
    expected_total = 2 + 2 * sum(len(v) - 1 for v in through.values())
    if nrays == 0:
        return [normals[0], tuple(-x for x in normals[0])], 2
    dirs = []
    for r, planes in through.items():
        ru = [r[0], r[1], r[2]]
        us = []
        for a in planes:
            u = _prim(_cross(r, normals[a]))
            us.append(u)
            us.append(tuple(-x for x in u))
        # coordinates in the plane r-perp: basis e1 = us[0], e2 = r x e1
        e1 = us[0]
        e2 = _cross(r, e1)
        co = lambda v: (v[0] * e1[0] + v[1] * e1[1] + v[2] * e1[2], v[0] * e2[0] + v[1] * e2[1] + v[2] * e2[2])
        us = sorted(set(us), key=lambda v: _CK(co(v)))
        for i in range(len(us)):
            u1, u2 = us[i], us[(i + 1) % len(us)]
            a1, a2 = co(u1), co(u2)
            if a1[0] * a2[1] - a1[1] * a2[0] > 0:
                w = (u1[0] + u2[0], u1[1] + u2[1], u1[2] + u2[2])
            else:                                   # opposite directions: half plane; w = r x u1 (a quarter turn)
                w = _cross(r, u1)
            # smallest K with c = K r + w generic
            rn = nrm @ np.array(r, dtype=np.int64)
            wn = nrm @ np.array(w, dtype=np.int64)
            nz = rn != 0
            assert (wn[~nz] != 0).all()
            K = 1 if not nz.any() else max(1, int((np.abs(wn[nz]) // np.abs(rn[nz])).max()) + 1)
            dirs.append((K * r[0] + w[0], K * r[1] + w[1], K * r[2] + w[2]))
    return dirs, expected_total


def orders_of(points, dirs):
    """array (len(dirs) x npoints) of point indices sorted by decreasing c.q for each c (all strict)."""
    P = np.array(points, dtype=np.int64)
    C = np.array(dirs, dtype=np.int64)
    V = C @ P.T
    out = np.argsort(-V, axis=1, kind='stable')
    s = np.take_along_axis(V, out, axis=1)
    assert (s[:, 1:] < s[:, :-1]).all(), 'direction not generic'
    return out


_CK = functools.cmp_to_key(_cmp_angle)


def cell_dirs(points, chunk=4000):
    """One integer direction for every cell of the arrangement, both signs (so that every dichotomy of the
    point set, complements included, is a prefix of the order of some listed direction).  The number of distinct
    orders found is compared with the number of cells computed from the arrangement (2 + 2 sum (m_p - 1) for
    k = 3; twice the number of critical lines for k = 2; 2 for k = 1)."""
    k = len(points[0])
    dirs, expected = generic_directions(points)
    if k == 3:
        dirs = dirs + [tuple(-x for x in d) for d in dirs]
    seen = set()
    keep = []
    for a in range(0, len(dirs), chunk):
        part = dirs[a:a + chunk]
        O = orders_of(points, part).astype(np.int16)
        for d, row in zip(part, O):
            h = hashlib.blake2b(row.tobytes(), digest_size=16).digest()
            if h not in seen:
                seen.add(h)
                keep.append(d)
    assert len(keep) == expected, 'cell enumeration incomplete or inconsistent: %d cells found, %d expected' % (len(keep), expected)
    return keep


def count_dichotomies(points, chunk=2000):
    """number of distinct halfspace dichotomies (empty and full included) of the point set"""
    dirs = cell_dirs(points)
    sets = set()
    for a in range(0, len(dirs), chunk):
        O = orders_of(points, dirs[a:a + chunk])
        for row in O.tolist():
            msk = 0
            sets.add(0)
            for ix in row:
                msk |= 1 << ix
                sets.add(msk)
    return len(sets)


def gate_set(gt, c, t):
    """indices of the grid points of the type in {q : c.q >= t}"""
    return [i for i, q in enumerate(gt.grid) if sum(a * b for a, b in zip(c, q)) >= t]


def column_key(N, uni):
    """key of a column N (int vector over classes) up to adding a function of m, a nonzero factor (any sign):
    the complement of a dichotomy changes N into const - N and has the same key."""
    r = [0] * uni.num
    for L in uni.layers:
        idx = np.nonzero(uni.m == L)[0]
        tot = int(N[idx].sum())
        for g in idx:
            r[g] = int(N[g]) * len(idx) - tot
    g0 = 0
    for x in r:
        g0 = math.gcd(g0, abs(x))
    if g0 == 0:
        return ('const',)
    r = [x // g0 for x in r]
    f = next(x for x in r if x != 0)
    if f < 0:
        r = [-x for x in r]
    return tuple(r)


def column_key_exact(N, uni):
    """key of a column N up to adding a CONSTANT and a nonzero factor (any sign); used on paths to 'runs' nodes."""
    tot = int(N.sum())
    r = [int(x) * uni.num - tot for x in N]
    g0 = 0
    for x in r:
        g0 = math.gcd(g0, abs(x))
    if g0 == 0:
        return ('const',)
    r = [x // g0 for x in r]
    f = next(x for x in r if x != 0)
    if f < 0:
        r = [-x for x in r]
    return tuple(r)


class Ctx:
    """Everything a node check needs: classes, types, count matrices."""

    def __init__(self, n, g6list, types):
        """types: dict name -> coloring list"""
        self.n = n
        self.uni = Universe(n, g6list)
        self.types = {nm: GateType(n, col, nm) for nm, col in types.items()}
        self.cnt = {nm: gt.cnt_matrix(self.uni) for nm, gt in self.types.items()}
        for nm, gt in self.types.items():
            assert (self.cnt[nm].sum(axis=1) == gt.index).all(), nm
        self._cells = {}

    def ray_vec(self, y):
        assert y, 'empty vector (a ray must be nonzero)'
        v = np.zeros(self.uni.num, dtype=np.int64)
        for g6, w in y.items():
            assert isinstance(w, int) and w > 0, 'weights must be positive integers'
            c = self.uni.class_of(g6)
            assert v[c] == 0, 'a class listed twice in a vector'
            v[c] = w
        return v

    def gate_column(self, tn, c, t):
        gt = self.types[tn]
        return self.cnt[tn][:, gate_set(gt, c, t)].sum(axis=1)

    def rows_ok(self, y, fixed, free):
        """R1, R2, R3 for the vector y (int64); returns None or a reason"""
        if y.max() > 2 ** 40:
            return 'weight beyond the range of the int64 test'
        sy = self.uni.s * y
        for L in self.uni.layers:
            if int(sy[self.uni.m == L].sum()) != 0:
                return 'R1 fails on the layer with %d edges' % L
        for (tn, c, t) in fixed:
            if int(sy @ self.gate_column(tn, c, t)) != 0:
                return 'R2 fails for the fixed gate %s %s %s' % (tn, c, t)
        for tn in free:
            if (sy @ self.cnt[tn] != 0).any():
                return 'R3 fails for the free type ' + tn
        return None

    def slot_points(self, slot, sl):
        gt = self.types[slot]
        if sl is None:
            gidx = list(range(len(gt.grid)))
            pts = [gt.grid[i] for i in gidx]
        else:
            gidx = [i for i, q in enumerate(gt.grid) if sum(q) == sl]
            pts = [gt.grid[i][:-1] for i in gidx]
        return gidx, pts

    def cells(self, slot, sl):
        key = (slot, sl)
        if key not in self._cells:
            gidx, pts = self.slot_points(slot, sl)
            self._cells[key] = (gidx, pts, cell_dirs(pts))
        return self._cells[key]


def alive_dichotomies(ctx, node, chunk=300):
    """Check the vertices of the node and return the set of NOT killed halfspace dichotomies of the slot grid
    as a dict: bit mask over the slot points (the smaller of a complementary pair) -> (c, t, is_mask) with
    c.q >= t realizing the mask itself (is_mask) or its complement; or raise AssertionError."""
    uni = ctx.uni
    fixed = [(tn, tuple(c), t) for tn, c, t in node['fixed']]
    free = list(node.get('free', []))
    slot = node['slot']
    sl = node.get('slice')
    ys = []
    for y in node['vertices']:
        v = ctx.ray_vec(y)
        why = ctx.rows_ok(v, fixed, free)
        assert why is None, why
        assert v.max() > 0, 'zero vertex'
        if sl is not None:
            assert (v[uni.m != sl] == 0).all(), 'vertex of a slice node must be supported on the slice'
        ys.append(v)
    memo_key = (slot, sl, tuple(sorted(tuple(sorted(y.items())) for y in node['vertices'])), tuple(fixed), tuple(sorted(free)))
    gidx, pts, dirs = ctx.cells(slot, sl)
    memo = ctx.__dict__.setdefault('_alive_memo', {})
    if memo_key in memo:
        return memo[memo_key]
    N = len(pts)
    if ys:
        sy = np.array([uni.s * v for v in ys], dtype=np.int64)
        Fm = (sy @ ctx.cnt[slot])[:, gidx]
        bound = int(np.abs(Fm).sum(axis=1).max())
        assert bound < 2 ** 62
    else:
        Fm = np.zeros((0, N), dtype=np.int64)
    full = (1 << N) - 1
    dich = {}
    for a in range(0, len(dirs), chunk):
        O = orders_of(pts, dirs[a:a + chunk])
        if ys:
            G = np.cumsum(Fm[:, O], axis=2)          # vertices x cells x N: prefix sums
            al = ((G > 0).all(axis=0) | (G < 0).all(axis=0))[:, :N - 1]
        else:
            al = np.ones((O.shape[0], N - 1), dtype=bool)
        cs, js = np.nonzero(al)
        for ci, j in zip(cs.tolist(), js.tolist()):
            msk = 0
            for ix in O[ci, :j + 1].tolist():
                msk |= 1 << ix
            cm = min(msk, full ^ msk)
            if cm not in dich:
                c = dirs[a + ci]
                last = pts[O[ci, j]]
                dich[cm] = (c, sum(x * y for x, y in zip(c, last)), msk == cm)
    memo[memo_key] = (dich, gidx)
    return dich, gidx


def mask_column(ctx, slot, gidx, mask):
    """column over all classes of the dichotomy given by a bit mask over the slot points (full grid, not a slice)"""
    sel = [gidx[i] for i in range(len(gidx)) if (mask >> i) & 1]
    return ctx.cnt[slot][:, sel].sum(axis=1)


def check_ray_node(ctx, node, free_needed=()):
    """a node used as a plain ray: its vectors satisfy R1, R2 for its fixed gates and R3 for its free types, which
    must include `free_needed`"""
    assert set(free_needed) <= set(node.get('free', [])), 'free types of the ray node'
    assert node['vertices'], 'no vector'
    fixed = [(tn, tuple(c), t) for tn, c, t in node['fixed']]
    for y in node['vertices']:
        v = ctx.ray_vec(y)
        why = ctx.rows_ok(v, fixed, list(node.get('free', [])))
        assert why is None, why


def check_runs(ctx, node):
    """kind 'runs': the fixed gates (one orbit each) plus at most ONE edge-count gate, i.e. a top threshold
    function of the form  sum of the orbits' weights times their counts + alpha + beta*[m >= t].  For t = none and for
    every t = 1..max m the file gives a vector y >= 0, y != 0 with sum s y = 0, sum_{m >= t} s y = 0 (t given) and
    sum s y N = 0 for every fixed gate: such a vector shows that these circuits do not compute the parity.
    check_tree reaches a 'runs' node only through dichotomies whose own columns equal the node's fixed columns up to a
    constant, a factor and complement (the exact key), so these sums are those of the real gates."""
    uni = ctx.uni
    fixed = [(tn, tuple(c), t) for tn, c, t in node['fixed']]
    mx = int(uni.m.max())
    got = {}
    for key, y in node['rays'].items():
        t = None if key == 'none' else int(key)
        v = ctx.ray_vec(y)
        assert v.max() <= 2 ** 40
        sy = uni.s * v
        assert int(sy.sum()) == 0, 'sum of signed weights'
        if t is not None:
            assert int(sy[uni.m >= t].sum()) == 0, 'edge count step %d' % t
        for tn, c, th in fixed:
            assert int(sy @ ctx.gate_column(tn, c, th)) == 0, 'fixed gate'
        got[t] = True
    for t in [None] + list(range(1, mx + 1)):
        assert t in got, 'no vector for the step at %s' % t


STATS = {'exact_matches': 0}   # dichotomies matched by the exact key (on paths to 'runs' nodes)


def check_tree(ctx, nodes, root, ray_children=False, free_needed_children=()):
    """nodes: dict id -> node.  Every alive dichotomy of every node reachable from `root` must be matched (by key)
    by a child; a slice node or a node flagged "leaf" must kill everything.  A child of kind 'runs' is verified by
    check_runs.  With ray_children the children of `root` are only required to be ray nodes (see check_ray_node).
    Returns (nodes checked, alive dichotomies matched)."""
    stack = [(root, False)]
    seen = set()
    nchild = 0
    runs_memo = {}
    while stack:
        i, as_ray = stack.pop()
        if (i, as_ray) in seen:
            continue
        seen.add((i, as_ray))
        node = nodes[i]
        if node.get('kind') == 'runs':
            check_runs(ctx, node)
            continue
        if as_ray or node.get('kind') == 'ray':
            check_ray_node(ctx, node, free_needed_children)
            continue
        dich, gidx = alive_dichotomies(ctx, node)
        kids = node.get('children', [])
        if node.get('slice') is not None or node.get('leaf'):
            assert not dich, 'node %s: %d dichotomies are not killed' % (i, len(dich))
            assert not kids
            continue
        fixed = [tuple([tn, tuple(c), t]) for tn, c, t in node['fixed']]
        keys = {}       # key up to a function of m -> children with that key
        exact = {}      # key up to a constant -> child
        for kid in kids:
            ch = nodes[kid]
            cf = [tuple([tn, tuple(c), t]) for tn, c, t in ch['fixed']]
            assert cf[:-1] == fixed, 'child %s does not extend node %s' % (kid, i)
            tn, c, t = cf[-1]
            assert tn == node['slot']
            col = ctx.gate_column(tn, c, t)
            keys.setdefault(column_key(col, ctx.uni), []).append(kid)
            exact[column_key_exact(col, ctx.uni)] = kid
            stack.append((kid, ray_children and i == root))
        for mask in dich:
            col = mask_column(ctx, node['slot'], gidx, mask)
            k = column_key(col, ctx.uni)
            assert k in keys, 'node %s: an alive dichotomy has no child' % i
            if any(_leads_to_runs(nodes, kid, runs_memo) for kid in keys[k]):
                # the vectors of a 'runs' node are not balanced on every m: the child must carry this very column
                ke = column_key_exact(col, ctx.uni)
                assert ke in exact and exact[ke] in keys[k], \
                    'node %s: an alive dichotomy on a path to a runs node has no child with its own column' % i
                STATS['exact_matches'] += 1
            nchild += 1
    return len(seen), nchild


def _leads_to_runs(nodes, i, memo):
    """True when node i is of kind 'runs' or has one below it (memo: a dict owned by the caller)"""
    if i not in memo:
        nd = nodes[i]
        memo[i] = nd.get('kind') == 'runs' or any(_leads_to_runs(nodes, k, memo) for k in nd.get('children', []))
    return memo[i]


def closed_types(n, maxindex):
    """All closed types of index <= maxindex, found by listing every set partition of the pairs (n <= 5 only):
    a partition P of the pairs is CLOSED when the group K(P) of relabelings that map every block to itself has
    exactly the blocks of P as its orbits on pairs.  The index of the type is n!/|K(P)|.  Returns a dict
    normalized coloring -> index, one entry per relabeling class (the colorings are normalized so that blocks are
    numbered by first occurrence, and the least image under all relabelings is kept)."""
    assert n <= 5
    perms, pm = perm_tables(n)
    ne = n * (n - 1) // 2
    PM = np.array(pm, dtype=np.int64)               # nperm x ne : PM[p][e] = image pair
    out = {}

    def norm(lab):
        mp = {}
        r = []
        for x in lab:
            if x not in mp:
                mp[x] = len(mp)
            r.append(mp[x])
        return tuple(r)

    def rgs(pos, cur, mx):
        if pos == ne:
            yield tuple(cur)
            return
        for v in range(mx + 2):
            cur.append(v)
            yield from rgs(pos + 1, cur, max(mx, v))
            cur.pop()
    nf = len(perms)
    for lab in rgs(0, [], -1):
        la = np.array(lab)
        ok = (la[PM] == la[None, :]).all(axis=1)
        k = int(ok.sum())
        idx = nf // k
        if idx > maxindex:
            continue
        # orbits of K on pairs
        par = list(range(ne))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for p in np.nonzero(ok)[0]:
            for e in range(ne):
                a, b = find(e), find(int(PM[p, e]))
                if a != b:
                    par[a] = b
        orb = norm([find(e) for e in range(ne)])
        if orb != norm(lab):
            continue
        best = min(norm([lab[int(np.nonzero(PM[p] == e)[0][0])] for e in range(ne)]) for p in range(nf))
        out[best] = idx
    return out
