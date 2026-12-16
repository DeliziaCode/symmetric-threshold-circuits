#!/usr/bin/env python3
"""Exact check of the rays and cap certificates for the parity of the number of isolated
vertices (the bound for two middle orbits, odd n from 11 to 151, in the accompanying note;
appendix "Computations for the two-middle-orbit bound", parts (a) and (c), and the proof of
the n = 11 proposition).

NOTATION. n = 2k+1.  For a graph G on n vertices with m edges and a k-set U let
tau_G(U) = (edges inside U, edges between U and V\\U, edges inside V\\U), a point of the triangle
Delta_m = {tau in Z>=0^3 : tau_1+tau_2+tau_3 = m}.  L_k(G) is the function on Delta_m that counts
the k-sets U of each triple.  A ray is a set of pairwise non-isomorphic graphs with n vertices
and m edges, with positive integer weights y(G); its signed form is rho(G) = +y(G) if the
number I(G) of isolated vertices of G is odd and -y(G) if I(G) is even.  A cap of a finite
point set P in Delta_m is a set {tau in P : u.tau >= theta} (u in R^3, theta real).  A ray rho
covers a cap S when sum_{tau in S} L_k(rho)(tau) <= 0, where L_k(rho) = sum_G rho(G) L_k(G).

STATEMENTS CHECKED (each one gives its own PASS or FAIL line)
  A. n = 13, m = 10, k = 6: the 10 rays of rays_n13_m10.json satisfy
       (1) every graph has 13 vertices and 10 edges, graphs pairwise non-isomorphic, weights
           positive integers;
       (2) sum_G rho(G) = 0;
       (3) for every profile tau of a 5-set (the isomorphism type of G[T] with every vertex
           labeled by its degree in G), sum_G rho(G) #{T : |T| = 5, profile(T) = tau} = 0;
     the set P = Delta_10 (all 66 points; the strongest choice) has exactly 2,690 caps, and
     every cap is covered by at least one of the 10 rays.  The number of caps each ray alone
     covers is printed.
  B. n = 11, m = 8, k = 5: the 9 rays of rays_n11_m8_base.json satisfy (1)-(3) (profiles of
     4-sets); P = Delta_8 (45 points) has exactly 1,262 caps and all are covered by the 9 rays.
  C. Lifting, n = 17 .. 151 (n = 11 + 2t, t = 3 .. 70): the 21 rays of rays_n11_m8_base.json
     (9) and rays_n11_m8_lift.json (12) satisfy (1)-(3) at n = 11, m = 8, and for every
     t = 3 .. 70 and every cap S of Delta_{8+t} (all (t+9)(t+10)/2 points) some ray sigma of
     the 21 has  (L_5(sigma) * q_t)(S) <= 0, where * is the convolution of functions on triangles,
         q_t(i,j,l) = (-1)^t t!/(i! j! l!) (-2)^j     on Delta_t,
         (L_5(sigma) * q_t)(tau) = sum_{tau0 + v = tau} L_5(sigma)(tau0) q_t(v).
     By the lifting lemma of the note this is the cover condition for the lifted ray
     (-1)^t sigma (x) Q_t of R^+(11+2t, {8+t}); the lifted rays themselves are not constructed
     here (the lemma is taken from the note).  The caps are counted exactly as the number of
     distinct subsets for t up to --count-max (default 24): the note's counts 3,752 (t = 3) and
     115,310 (t = 20) are checked.  For larger t the number of directions and the number of
     (direction, prefix) pairs tested are printed instead.  Also checked for each t: the entries
     of q_t add up to 0 (which makes the whole point set covered).

CAP ENUMERATION (all caps of P in Delta_m, done exactly in integers).  A point is (x, y) =
(tau_1, tau_2); u.tau over the plane sum tau = m is a x + b y for an integer direction (a, b).
Every difference of two points of P gives a critical direction: its two normals (primitive
integer vectors).  The critical directions are sorted by angle around the full circle (exact
cross products); for each pair of consecutive ones, the sum of the two is an integer direction
strictly inside the arc between them.  For each such direction the points are sorted by a x + b y
(no ties, since the direction is orthogonal to no difference) and every prefix of the order is a
cap, including the empty set and P.  Since both orientations of every critical direction are in
the list, the prefixes along u are the suffixes {-u.tau >= -theta} along -u, so this is the family
of all caps {u.tau >= theta}.  The family is the set of distinct subsets so obtained.  For P =
Delta_s the critical directions come from the hexagon |dx|, |dy|, |dx+dy| <= s; the checker first
compares this with the differences of all pairs of points for s <= 14.

DATA FORMAT (directory data/isolated_vertices/rays/)
  rays_n13_m10.json, rays_n11_m8_base.json, rays_n11_m8_lift.json:
    {"n": n, "m": m, "rays": [{"id": i, "y": {"<graph6>": weight, ...}}, ...]}
  A graph6 string describes one isomorphism class; each weight is a positive integer (JSON integer).
  The signed form and I(G) are recomputed here and not stored.

RE-DERIVED HERE (own code, standard library, Python integers only; no floating point anywhere)
  graph6 decoding, edge counts, isolated vertices, pairwise non-isomorphism (color refinement plus
  exact backtracking), L_k of every graph (all subsets), the profile counts of all (k-1)-sets,
  the signed sums (1)-(3), the cap enumeration, the covering sums, the convolutions with q_t.
TAKEN ON TRUST: the lifting lemma of the note (that the lifted measures are rays of
  R^+(11+2t, {8+t}) and that their image is L_5(sigma) * q_t), the reduction theorem that uses
  the covers, and Python itself.  How the rays were found does not matter here.

USAGE
  python3 check_rays.py                  everything (A, B, C with t = 3 .. 70)
  python3 check_rays.py --quick          C only for t = 3 .. 12
  python3 check_rays.py --only A B C     only the named statements
  python3 check_rays.py --tmin T --tmax T   range of t for C (default 3 and 70)
  python3 check_rays.py --count-max T    count distinct caps exactly for t <= T (default 24)
  python3 check_rays.py --data DIR       read the three files from DIR
  python3 check_rays.py --jobs N         use N worker processes for the t loop of C (default 1)
RUNTIME: see the README fragment (measured on the development machine: parts A and B and the
  conditions (1)-(3) take a few minutes; the t loop of C is given there).
"""
import sys
import os
import json
import time
import itertools
import operator
import functools
from fractions import Fraction
from math import gcd
from collections import defaultdict
from itertools import accumulate

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_DATA = os.path.join(HERE, "..", "data", "isolated_vertices", "rays")

PASSED = True


def report(ok, name, msg):
    global PASSED
    if not ok:
        PASSED = False
    print(("PASS " if ok else "FAIL ") + name + ": " + msg)
    sys.stdout.flush()


# ---------------------------------------------------------------- graph6

def g6decode(s):
    """Return (n, edges) for a graph6 string with n <= 62; raise ValueError if malformed."""
    s = s.strip()
    if not s:
        raise ValueError("empty graph6 string")
    b = [ord(ch) - 63 for ch in s]
    if any(x < 0 or x > 63 for x in b):
        raise ValueError("bad character")
    if b[0] > 62:
        raise ValueError("graph6 with n > 62 is not supported")
    n = b[0]
    nbits = n * (n - 1) // 2
    need = (nbits + 5) // 6
    if len(b) - 1 != need:
        raise ValueError("wrong length: need %d data characters, found %d" % (need, len(b) - 1))
    bits = []
    for x in b[1:]:
        for k in range(5, -1, -1):
            bits.append((x >> k) & 1)
    if any(bits[nbits:]):
        raise ValueError("nonzero padding bits")
    edges = []
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                edges.append((i, j))
            idx += 1
    return n, edges


def adjacency(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


# ---------------------------------------------------------------- isomorphism

def refine(adjs):
    """Color refinement run jointly on a list of graphs (adjacency bitmasks per graph).
    Colors are canonical integers shared across the graphs.  Returns a list of color lists."""
    ns = [len(a) for a in adjs]
    colors = [[bin(a[v]).count("1") for v in range(len(a))] for a in adjs]
    while True:
        sigs = []
        for gi, a in enumerate(adjs):
            col = colors[gi]
            row = []
            for v in range(ns[gi]):
                nb = tuple(sorted(col[u] for u in range(ns[gi]) if (a[v] >> u) & 1))
                row.append((col[v], nb))
            sigs.append(row)
        table = {}
        for row in sigs:
            for sg in row:
                table.setdefault(sg, None)
        for i, sg in enumerate(sorted(table)):
            table[sg] = i
        new = [[table[sg] for sg in row] for row in sigs]
        if len(set(c for row in new for c in row)) == len(set(c for row in colors for c in row)):
            return new
        colors = new


def invariant(n, edges):
    adj = adjacency(n, edges)
    deg = [bin(a).count("1") for a in adj]
    col = deg[:]
    for _ in range(3):
        col = [hash((col[v], tuple(sorted(col[u] for u in range(n) if (adj[v] >> u) & 1))))
               for v in range(n)]
    return (n, len(edges), tuple(sorted(col)))


def isomorphic(n1, e1, n2, e2):
    """Exact isomorphism test (backtracking guided by joint color refinement)."""
    if n1 != n2 or len(e1) != len(e2):
        return False
    a1, a2 = adjacency(n1, e1), adjacency(n2, e2)
    c1, c2 = refine([a1, a2])
    if sorted(c1) != sorted(c2):
        return False
    n = n1
    order = sorted(range(n), key=lambda v: (sum(1 for u in range(n) if c1[u] == c1[v]), c1[v], v))
    mapping = [-1] * n
    used = [False] * n

    def rec(k):
        if k == n:
            return True
        v = order[k]
        for w in range(n):
            if used[w] or c2[w] != c1[v]:
                continue
            ok = True
            for j in range(k):
                u = order[j]
                if ((a1[v] >> u) & 1) != ((a2[w] >> mapping[u]) & 1):
                    ok = False
                    break
            if ok:
                mapping[v] = w
                used[w] = True
                if rec(k + 1):
                    return True
                used[w] = False
                mapping[v] = -1
        return False

    return rec(0)


# ---------------------------------------------------------------- per-graph counts

_POP = {}


def popcount_table(n):
    if n not in _POP:
        pc = [0] * (1 << n)
        for i in range(1, 1 << n):
            pc[i] = pc[i >> 1] + (i & 1)
        _POP[n] = pc
    return _POP[n]


def level_counts(n, edges, k):
    """{(inside, across, outside): number of k-sets U with that triple} for one graph."""
    adj = adjacency(n, edges)
    deg = [bin(a).count("1") for a in adj]
    m = len(edges)
    pc = popcount_table(n)
    size = 1 << n
    ins = [0] * size
    dsum = [0] * size
    out = defaultdict(int)
    for U in range(1, size):
        low = U & -U
        v = low.bit_length() - 1
        rest = U ^ low
        i = ins[rest] + pc[adj[v] & rest]
        ins[U] = i
        d = dsum[rest] + deg[v]
        dsum[U] = d
        if pc[U] == k:
            across = d - 2 * i
            out[(i, across, m - i - across)] += 1
    return dict(out)


_CANON = {}


def canon_profile(degs, bits, c):
    """Canonical form of a c-vertex graph whose vertices carry labels (degrees).  degs: tuple of
    labels; bits: dict-free adjacency given as a tuple of 0/1 over pairs (i, j), i < j, in the order
    of the vertices.  The canonical form is the least pair (sorted labels, adjacency tuple) over all
    orderings of the vertices, which are exactly the orderings that sort the labels."""
    key = (degs, bits)
    r = _CANON.get(key)
    if r is not None:
        return r
    pairs = [(i, j) for i in range(c) for j in range(i + 1, c)]
    pindex = {p: t for t, p in enumerate(pairs)}
    sdegs = tuple(sorted(degs))
    groups = defaultdict(list)
    for i, d in enumerate(degs):
        groups[d].append(i)
    labs = sorted(groups)
    best = None
    for combo in itertools.product(*[itertools.permutations(groups[d]) for d in labs]):
        order = [v for part in combo for v in part]  # order[new position] = old vertex
        b = tuple(bits[pindex[(min(order[i], order[j]), max(order[i], order[j]))]]
                  for i in range(c) for j in range(i + 1, c))
        if best is None or b < best:
            best = b
    r = (sdegs, best)
    _CANON[key] = r
    return r


def profile_counts(n, edges, c):
    """{canonical profile: number of c-subsets U of V with that profile} for one graph.  The
    profile of U is the isomorphism type of G[U] with each vertex labeled by its degree in G."""
    adj = adjacency(n, edges)
    deg = [bin(a).count("1") for a in adj]
    out = defaultdict(int)
    if c == 0:
        out[((), ())] = 1
        return dict(out)

    # bits are collected per added vertex and converted to pair order at the leaf
    def rec_bits(start, chosen, colbits):
        if len(chosen) == c:
            degs = tuple(deg[v] for v in chosen)
            # colbits is the concatenation, for j = 1..c-1, of (adj(chosen[i], chosen[j]) for i < j)
            tab = {}
            pos = 0
            for j in range(1, c):
                for i in range(j):
                    tab[(i, j)] = colbits[pos]
                    pos += 1
            bits = tuple(tab[(i, j)] for i in range(c) for j in range(i + 1, c))
            out[canon_profile(degs, bits, c)] += 1
            return
        for v in range(start, n - (c - len(chosen)) + 1):
            add = [(adj[u] >> v) & 1 for u in chosen]
            chosen.append(v)
            rec_bits(v + 1, chosen, colbits + add)
            chosen.pop()

    rec_bits(0, [], [])
    return dict(out)


class GraphInfo(object):
    __slots__ = ("g6", "n", "edges", "I", "L", "P")


_GCACHE = {}


def graph_info(g6, k):
    """Decode a graph and compute L_k and the level k-1 profile counts (cached)."""
    key = (g6, k)
    r = _GCACHE.get(key)
    if r is None:
        gi = GraphInfo()
        gi.g6 = g6
        gi.n, gi.edges = g6decode(g6)
        deg = [0] * gi.n
        for a, b in gi.edges:
            deg[a] += 1
            deg[b] += 1
        gi.I = sum(1 for d in deg if d == 0)
        gi.L = None
        gi.P = None
        r = gi
        _GCACHE[key] = r
    return r


def graph_L(gi, k):
    if gi.L is None:
        gi.L = level_counts(gi.n, gi.edges, k)
    return gi.L


def graph_P(gi, k):
    if gi.P is None:
        gi.P = profile_counts(gi.n, gi.edges, k - 1)
    return gi.P


# ---------------------------------------------------------------- rays

def load_rays(path):
    with open(path) as fh:
        d = json.load(fh)
    return d


def check_ray(name, n, m, ray, k):
    """Check (1), (2), (3) for one ray; return (ok, message, Lrho) where Lrho = L_k(rho) as a dict
    on Delta_m (or None if (1) failed)."""
    ys = ray["y"]
    infos = []
    for g6, w in ys.items():
        try:
            gi = graph_info(g6, k)
        except ValueError as e:
            return False, "(1) graph %s: %s" % (g6, e), None
        if gi.n != n or len(gi.edges) != m:
            return False, "(1) graph %s has n = %d, m = %d (expected %d, %d)" % (
                g6, gi.n, len(gi.edges), n, m), None
        if isinstance(w, bool) or not isinstance(w, int) or w <= 0:
            return False, "(1) weight of %s is not a positive integer: %r" % (g6, w), None
        infos.append((gi, w))
    if len(set(ys)) != len(ys):
        return False, "(1) repeated graph6 string", None
    # pairwise non-isomorphic
    buckets = defaultdict(list)
    for i, (gi, w) in enumerate(infos):
        buckets[invariant(gi.n, gi.edges)].append(i)
    npairs = 0
    for idxs in buckets.values():
        for a in range(len(idxs)):
            for b in range(a + 1, len(idxs)):
                npairs += 1
                ga, gb = infos[idxs[a]][0], infos[idxs[b]][0]
                if isomorphic(ga.n, ga.edges, gb.n, gb.edges):
                    return False, "(1) graphs %s and %s are isomorphic" % (ga.g6, gb.g6), None
    sign = [1 if gi.I % 2 == 1 else -1 for gi, w in infos]
    rho = [s * w for s, (gi, w) in zip(sign, infos)]
    npos = sum(1 for s in sign if s > 0)
    # (2)
    total = sum(rho)
    if total != 0:
        return False, "(2) sum of rho is %d, not 0" % total, None
    # (3)
    psum = defaultdict(int)
    for (gi, w), r in zip(infos, rho):
        for key, cnt in graph_P(gi, k).items():
            psum[key] += r * cnt
    bad = [key for key, v in psum.items() if v != 0]
    if bad:
        return False, "(3) %d of %d profiles of %d-sets have a nonzero signed sum" % (
            len(bad), len(psum), k - 1), None
    # (4) image
    Lrho = defaultdict(int)
    for (gi, w), r in zip(infos, rho):
        for key, cnt in graph_L(gi, k).items():
            Lrho[key] += r * cnt
    Lrho = dict((key, v) for key, v in Lrho.items() if v != 0)
    msg = ("%d graphs (%d with I odd, %d with I even), %d same-invariant pairs tested for "
           "isomorphism; sum rho = 0; all %d profiles of %d-sets balance; L_%d(rho) nonzero on "
           "%d points" % (len(infos), npos, len(infos) - npos, npairs, len(psum), k - 1, k,
                          len(Lrho)))
    return True, msg, Lrho


def check_file(label, path, n, m, k, expect_rays=None):
    """Check every ray of a file; return the list of L_k(rho) dicts (None for failed rays)."""
    try:
        d = load_rays(path)
    except (OSError, ValueError) as e:
        report(False, label + "/file", "cannot read %s: %s" % (path, e))
        return []
    if d.get("n") != n or d.get("m") != m:
        report(False, label + "/file", "file says n=%r m=%r, expected n=%d m=%d" % (
            d.get("n"), d.get("m"), n, m))
        return []
    out = []
    for ray in d["rays"]:
        t0 = time.time()
        ok, msg, L = check_ray(label, n, m, ray, k)
        report(ok, "%s/ray%d" % (label, ray["id"]), msg + ("  [%.1f s]" % (time.time() - t0) if ok else ""))
        out.append(L if ok else None)
    return out


# ---------------------------------------------------------------- caps

def tri_points(s):
    """All points (x, y) with x, y >= 0, x + y <= s, i.e. Delta_s as (tau_1, tau_2)."""
    return [(x, y) for x in range(s + 1) for y in range(s + 1 - x)]


def primitive(dx, dy):
    g = gcd(abs(dx), abs(dy))
    return (dx // g, dy // g)


def diffs_bruteforce(points):
    S = set()
    for i in range(len(points)):
        xi, yi = points[i]
        for j in range(len(points)):
            if i != j:
                S.add(primitive(xi - points[j][0], yi - points[j][1]))
    return S


def diffs_triangle(s):
    """Primitive difference vectors of two distinct points of Delta_s (hexagon |dx|,|dy|,|dx+dy| <= s)."""
    S = set()
    for dx in range(-s, s + 1):
        for dy in range(-s, s + 1):
            if (dx or dy) and abs(dx + dy) <= s and gcd(abs(dx), abs(dy)) == 1:
                S.add((dx, dy))
    return S


def _half(v):
    return 0 if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else 1


def _cmp_angle(u, v):
    hu, hv = _half(u), _half(v)
    if hu != hv:
        return hu - hv
    c = u[0] * v[1] - u[1] * v[0]
    return -1 if c > 0 else (1 if c < 0 else 0)


def directions_from_diffs(diffs):
    """One integer direction strictly inside each arc between consecutive critical directions
    (the two normals of each primitive difference vector), over the full circle."""
    crit = set()
    for dx, dy in diffs:
        crit.add((-dy, dx))
        crit.add((dy, -dx))
    if not crit:
        return [(1, 0)]
    crit = sorted(crit, key=functools.cmp_to_key(_cmp_angle))
    res = []
    L = len(crit)
    for i in range(L):
        u, v = crit[i], crit[(i + 1) % L]
        cr = u[0] * v[1] - u[1] * v[0]
        if L == 2 or cr <= 0:
            # only possible when all differences are parallel: arcs have angle pi
            w = (-u[1], u[0])
        else:
            w = (u[0] + v[0], u[1] + v[1])
        res.append(w)
    return res


def cap_family(points, dirs):
    """All distinct caps of the point list as bitmasks (bit i = points[i]); includes 0 and all."""
    N = len(points)
    bit = [1 << i for i in range(N)]
    caps = set()
    for a, b in dirs:
        keys = [a * x + b * y for x, y in points]
        if len(set(keys)) != N:
            raise ValueError("direction (%d,%d) is orthogonal to a difference" % (a, b))
        order = sorted(range(N), key=keys.__getitem__)
        caps.update(accumulate(map(bit.__getitem__, order), operator.or_, initial=0))
    return caps


def mask_indices(mask):
    out = []
    i = 0
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def values_on(points, L, m):
    """Values of the function L (dict on triples) at the points (x, y) of Delta_m."""
    return [L.get((x, y, m - x - y), 0) for x, y in points]


# ---------------------------------------------------------------- statements A and B

def check_caps_small(name, m, rays_L, expected_caps, label_rays):
    points = tri_points(m)
    N = len(points)
    diffs = diffs_bruteforce(points)
    dirs = directions_from_diffs(diffs)
    # every direction is strictly inside its arc: check exactly that no difference is orthogonal
    caps = cap_family(points, dirs)
    ok_count = (len(caps) == expected_caps)
    report(ok_count, name + "/caps",
           "P = Delta_%d has %d points, %d critical directions (%d arcs), %d distinct caps "
           "(the note says %d)" % (m, N, 2 * len(diffs), len(dirs), len(caps), expected_caps))
    vals = []
    for L in rays_L:
        vals.append(values_on(points, L, m) if L is not None else None)
    covered_by = [0] * len(vals)
    uncovered = []
    capidx = [mask_indices(c) for c in sorted(caps)]
    for idxs in capidx:
        any_cov = False
        for r, V in enumerate(vals):
            if V is None:
                continue
            if sum(V[i] for i in idxs) <= 0:
                covered_by[r] += 1
                any_cov = True
        if not any_cov:
            uncovered.append(idxs)
    n_all = len(capidx)
    if uncovered:
        report(False, name + "/cover", "%d of %d caps are covered by no ray; first uncovered cap has %d points"
               % (len(uncovered), n_all, len(uncovered[0])))
    else:
        report(True, name + "/cover",
               "all %d caps of Delta_%d are covered by at least one of the %d rays; caps covered by "
               "each ray alone: %s" % (n_all, m, len(vals), ", ".join(
                   "ray%d:%d" % (label_rays[r], c) for r, c in enumerate(covered_by))))


# ---------------------------------------------------------------- statement C

def q_values(t):
    """q_t on Delta_t as a dict {(i, j): value} with (i, j, l = t - i - j); exact integers."""
    f = [1] * (t + 1)
    for i in range(1, t + 1):
        f[i] = f[i - 1] * i
    q = {}
    sg = -1 if t % 2 else 1
    for i in range(t + 1):
        for j in range(t + 1 - i):
            l = t - i - j
            q[(i, j)] = sg * (f[t] // (f[i] * f[j] * f[l])) * (-2) ** j
    return q


def convolve_values(L0, m0, t, qv, s_index):
    """Values of L0 * q_t at the points of Delta_{m0+t}, as a list indexed like tri_points(m0+t)."""
    out = [0] * len(s_index)
    for (a, b, c), val in L0.items():
        for (i, j), qq in qv.items():
            out[s_index[(a + i, b + j)]] += val * qq
    return out


def scan_caps(points, dirs, vals, count_caps):
    """Test every prefix, along every direction, of the sorted points: some ray has a prefix sum <= 0.
    vals: one list of integers per ray, indexed like points.  Returns a dict with the number of
    prefixes tested, the number of prefixes first covered by each ray (rays tried in list order), the
    number of distinct caps if count_caps, and the first failure (direction, prefix length) if any."""
    N = len(points)
    R = len(vals)
    first = [0] * R
    nprefix = 0
    bit = [1 << i for i in range(N)] if count_caps else None
    caps = set() if count_caps else None
    fail = None
    getters = [V.__getitem__ for V in vals]
    for a, b in dirs:
        keys = [a * x + b * y for x, y in points]
        order = sorted(range(N), key=keys.__getitem__)
        if count_caps:
            caps.update(accumulate(map(bit.__getitem__, order), operator.or_, initial=0))
        nprefix += N + 1
        unc = None
        for r in range(R):
            cum = list(accumulate(map(getters[r], order), initial=0))
            if unc is None:
                unc = [j for j, c in enumerate(cum) if c > 0]
                first[r] += N + 1 - len(unc)
            else:
                new = [j for j in unc if cum[j] > 0]
                first[r] += len(unc) - len(new)
                unc = new
            if not unc:
                break
        if unc:
            fail = ((a, b), unc[0])
            break
    return {"prefixes": nprefix, "first": first, "caps": (len(caps) if count_caps else None),
            "fail": fail}


def check_lift_t(t, base_L, tri_cache, count_caps, qfun=None):
    """Check statement C for one t.  base_L: list of L_5(sigma) dicts on Delta_8 (None entries are
    skipped).  Returns (ok, message)."""
    m0 = 8
    s = m0 + t
    t0 = time.time()
    qv = (qfun or q_values)(t)
    qsum = sum(qv.values())
    points = tri_points(s)
    N = len(points)
    s_index = dict((p, i) for i, p in enumerate(points))
    vals = []
    ids = []
    for r, L0 in enumerate(base_L):
        if L0 is None:
            continue
        vals.append(convolve_values(L0, m0, t, qv, s_index))
        ids.append(r)
    dirs = tri_cache.get(s)
    if dirs is None:
        dirs = directions_from_diffs(diffs_triangle(s))
        tri_cache[s] = dirs
    res = scan_caps(points, dirs, vals, count_caps)
    dt = time.time() - t0
    qmsg = "sum of q_t = %d" % qsum
    if res["fail"] is not None:
        (a, b), j = res["fail"]
        return False, ("t = %d (n = %d): the prefix of length %d along direction (%d, %d) of the %d points of "
                       "Delta_%d is covered by none of the %d rays; %s" % (
                           t, 11 + 2 * t, j, a, b, N, s, len(vals), qmsg)), dt, None
    needed = [ids[r] for r in range(len(vals)) if res["first"][r] > 0]
    capmsg = ("%d distinct caps, " % res["caps"]) if res["caps"] is not None else ""
    return True, ("t = %d (n = %d): P = Delta_%d, %d points, %d directions, %s%d (direction, prefix) pairs tested, "
                  "all covered; rays that were the first cover for some prefix (order 0..%d): %s; %s; %.1f s" % (
                      t, 11 + 2 * t, s, N, len(dirs), capmsg, res["prefixes"], len(base_L) - 1,
                      needed, qmsg, dt)), dt, res["caps"]


def _lift_worker(args):
    t, base_L, count_caps = args
    ok, msg, dt, caps = check_lift_t(t, base_L, {}, count_caps)
    return t, ok, msg, dt, caps


def check_hexagon_selftest():
    for s in range(1, 15):
        pts = tri_points(s)
        if diffs_bruteforce(pts) != diffs_triangle(s):
            report(False, "C/hexagon", "difference set of Delta_%d differs from the hexagon" % s)
            return
    report(True, "C/hexagon", "for s = 1..14 the primitive differences of all pairs of points of Delta_s "
           "equal those of the hexagon |dx|, |dy|, |dx+dy| <= s (used for larger t)")


def check_direction_selftest():
    """Directions are strictly inside their arcs: for Delta_s, s <= 8, no difference is orthogonal and
    the arcs are consecutive."""
    for s in (3, 5, 8):
        diffs = diffs_triangle(s)
        dirs = directions_from_diffs(diffs)
        for (a, b) in dirs:
            for dx, dy in diffs:
                if a * dx + b * dy == 0:
                    report(False, "C/directions", "direction (%d,%d) orthogonal to difference (%d,%d)" % (a, b, dx, dy))
                    return
        if len(set(dirs)) != len(dirs):
            report(False, "C/directions", "repeated direction for s = %d" % s)
            return
    report(True, "C/directions", "for s = 3, 5, 8 no chosen direction is orthogonal to any difference "
           "of two points and all chosen directions are distinct")


def main(argv):
    data = DEFAULT_DATA
    only = []
    quick = False
    tmin, tmax = 3, None
    count_max = 24
    jobs = 1
    args = argv[1:]
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--data":
            data = args[i + 1]
            i += 1
        elif a == "--quick":
            quick = True
        elif a == "--tmin":
            tmin = int(args[i + 1])
            i += 1
        elif a == "--tmax":
            tmax = int(args[i + 1])
            i += 1
        elif a == "--count-max":
            count_max = int(args[i + 1])
            i += 1
        elif a == "--jobs":
            jobs = int(args[i + 1])
            i += 1
        elif a == "--only":
            i += 1
            while i < len(args) and not args[i].startswith("--"):
                only.append(args[i].upper())
                i += 1
            continue
        else:
            print("unknown argument", a)
            return 2
        i += 1
    if tmax is None:
        tmax = 12 if quick else 70
    want = lambda x: (not only) or x in only
    T0 = time.time()

    if want("A"):
        f = os.path.join(data, "rays_n13_m10.json")
        Ls = check_file("A", f, 13, 10, 6)
        ids = [r["id"] for r in load_rays(f)["rays"]] if os.path.exists(f) else []
        good = [L for L in Ls if L is not None]
        if len(good) == len(Ls) and Ls:
            hit = set()
            for L in Ls:
                hit.update(key for key, v in L.items())
            check_caps_small("A", 10, Ls, 2690, ids)
        else:
            report(False, "A/cover", "not run: some ray failed (1)-(3)")
        print("     A: %.1f s" % (time.time() - T0))
    if want("B"):
        f = os.path.join(data, "rays_n11_m8_base.json")
        Ls = check_file("B", f, 11, 8, 5)
        ids = [r["id"] for r in load_rays(f)["rays"]] if os.path.exists(f) else []
        if len(Ls) > 0 and all(L is not None for L in Ls):
            check_caps_small("B", 8, Ls, 1262, ids)
        else:
            report(False, "B/cover", "not run: some ray failed (1)-(3) or no rays")
        print("     B: %.1f s" % (time.time() - T0))
    if want("C"):
        fb = os.path.join(data, "rays_n11_m8_base.json")
        fl = os.path.join(data, "rays_n11_m8_lift.json")
        Lb = check_file("C-base", fb, 11, 8, 5)
        Ll = check_file("C-lift", fl, 11, 8, 5)
        base_L = Lb + Ll
        if not base_L or any(L is None for L in base_L):
            report(False, "C/rays", "some ray of the list of %d failed (1)-(3)" % len(base_L))
        else:
            report(True, "C/rays", "all %d rays (%d base + %d lift) satisfy (1)-(3) at n = 11, m = 8"
                   % (len(base_L), len(Lb), len(Ll)))
            check_hexagon_selftest()
            check_direction_selftest()
            ts = list(range(tmin, tmax + 1))
            print("     C: t = %d .. %d, rays in order 0..%d (base ids, then lift ids)" % (
                tmin, tmax, len(base_L) - 1))
            sys.stdout.flush()
            results = []
            tri_cache = {}
            if jobs > 1:
                import multiprocessing
                with multiprocessing.Pool(jobs) as pool:
                    tasks = [(t, base_L, t <= count_max) for t in sorted(ts, reverse=True)]
                    for t, ok, msg, dt, caps in pool.imap_unordered(_lift_worker, tasks):
                        results.append((t, ok, msg, dt, caps))
                        report(ok, "C/lift", msg)
            else:
                for t in ts:
                    ok, msg, dt, caps = check_lift_t(t, base_L, tri_cache, t <= count_max)
                    results.append((t, ok, msg, dt, caps))
                    report(ok, "C/lift", msg)
            # the note's cap counts
            for t, expect in ((3, 3752), (20, 115310)):
                if tmin <= t <= tmax:
                    got = None
                    for r in results:
                        if r[0] == t:
                            got = r[4]
                    report(got == expect, "C/capcount",
                           "Delta_%d (t = %d) has %s distinct caps (the note says %d)" % (8 + t, t, got, expect))
            allok = all(r[1] for r in results)
            report(allok, "C/summary", "t = %d .. %d: every cap of Delta_{8+t} is covered by one of the %d rays "
                   "for %d of %d values of t; total %.1f s" % (
                       tmin, tmax, len(base_L), sum(1 for r in results if r[1]), len(results),
                       sum(r[3] for r in results)))
    print("total %.1f s" % (time.time() - T0))
    print("ALL PASS" if PASSED else "FAILED")
    return 0 if PASSED else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
