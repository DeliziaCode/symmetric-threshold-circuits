#!/usr/bin/env python3
"""Exact check of the eight-vertex lower bound of the note (Appendix "Circuits and certificates for the small cases", paragraph
n = 8): no S_8-symmetric THR o THR circuit with 162 bottom gates computes the parity of the number of isolated vertices of an
8-vertex graph.  Needs numpy (scipy only for the optional sampling test).  All FOUR stages of the exclusion are checked here.

WHAT THE CLAIM IS.  A circuit with 162 gates of the only shape left by the note's reduction (taken on trust: 56 + 28 + 8 + 70, one
orbit each of the four gate types D, S, V, F, no edge-count gate) is described, slice by slice (a slice = the graphs with m edges),
by one CUT per gate type and slice: the set of values of the type's profile at which the gate fires.  A cut is a halfspace
dichotomy of the profile values.  A FOOLING POINT for such a choice of cuts on a set of slices is a vector y >= 0, y != 0, on the
isomorphism classes of graphs with m edges, m in the set of slices, such that
        (B)  sum_G s_G y_G = 0                   (s_G = +1 if G has an odd number of isolated vertices, else -1: one balance),
        (T)  sum_G s_G y_G N^T(G) = 0 for T = D, S, V, F,   where N^T(G) is the number of structures of type T of G whose profile
             lies in the cut of T on the slice of G (the number of gates of the orbit that fire at G).
Then no top weights can separate the odd from the even classes, so the cuts are not those of a circuit.  The note proves that every
circuit's cuts, restricted to the slices 0..11, are halfspace dichotomies: for each gate type ONE halfspace of the profile space,
the same on every slice.  The claim checked HERE is that every such choice (one halfspace per type, read on the slices 0..11)
has a fooling point, by a four-stage funnel on the cuts restricted to the slices
5..11 (the SIGNATURE of a gate): stage 1 leaves 6,342 classes of pairs (D, S) of signatures, stage 2 leaves 4,330 triples (D, S, V),
stage 3 leaves 808 quadruples (D, S, V, F) (the SURVIVORS, survivors.json), stage 4 leaves none.  Stages 1 to 3 are checked by
check_small8_s123.py (called by this program; its docstring states each stage), stage 4 by the replay below.

WHAT THE PROGRAM DOES.  (a) decodes the 12,346 graph6 strings of classes8.g6 (graphs on 8 vertices; their number is tested against
the known count 12,346 and pairwise non-isomorphism is tested by degree-sequence refinement plus an exact isomorphism test inside
each invariant class), builds the classes' structures and profiles directly from the edges (D: 3-set W, profile (edges inside the
other 5, edges between, edges inside W); S: pair, (inside the other 6, between, the pair's edge); V: vertex, (degree, other
edges); F: 4-set A, (inside A, between, inside the complement); one structure per set, 56 + 28 + 8 + 70).  (b) ENUMERATES, from the
profile points of slices 0..11, ALL halfspace dichotomies of each type (the cells of the arrangement: planes through three affinely
independent points, together with all lower-dimensional dichotomies of the points on the plane), records every signature on the
slices 5..11 (the start of stages 1 to 3) and the extensions to the slices 0..4 of the survivors' signatures (stage 4), and tests
that enumerator on random point sets (counts against the closed formula; every dichotomy found is realized by an LP; sampled
halfspaces are found).  (c) REPLAYS stage 4: from each survivor, a node is a choice of cuts of the four gates on slices 4..4-d+1; it
is COVERED if the data gives a fooling point for it, which the program verifies in integers (support on the slices used, y > 0, (B)
and (T)); otherwise it must have children, one per joint choice of the next slice's cuts among those that some enumerated
dichotomy of that type extends, and at depth 5 (slices 0..4 all chosen) an uncovered node is a FAILURE.  The number of nodes and of
fooling points is printed and compared with manifest.json.  (d) CHECKS STAGES 1-3 (check_small8_s123.py): the survivors are
DERIVED there (808 equals the program's own count), every exact point, pruning witness and sample is verified in integers.
TAKEN ON TRUST: the note's reduction to this finite statement, the enumeration's completeness (tested as above, not proved),
python and numpy.  How the fooling points were found does not matter here.

DATA (data/isolated_vertices/small8/): classes8.g6 (12,346 lines, geng order); survivors.json (list of 808 objects {"D": [7 masks], "S", "V", "F"}
with the masks of the cut on slices 5..11); stage4_0.jsonl.gz, one line per fooling point {"s": survivor index, "c": [[D masks],
[S masks], [V masks], [F masks]] (masks on slices 4, 3, ... down to the node's depth; all four lists have the node's length),
"y": [[class index, positive integer], ...]}; manifest.json; and for stages 1-3 the files named in check_small8_s123.py's run().
A MASK is an integer whose bit p says that the gate fires at the p-th profile point of the slice, the profile points of a type on
the slice (those profile tuples that occur at some class with m edges) in increasing lexicographic order.

USAGE   python3 check_small8.py [--selftest] [--quick] [--only=I,J,...] [--no-sample] [--no-stages123]
  --quick     check only the survivors with index < 40 (stages 1-3 are skipped, the counts of the manifest are not compared)
  --only=I,J  check only the survivors with these indices (stages 1-3 skipped)
  --selftest  after the checks, run the mutation tests (each corrupted copy must be rejected)
  --no-stages123  stage 4 only
"""
import sys, os, json, gzip, time, itertools, random
from math import gcd, comb
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
DATA = os.path.join(os.path.dirname(HERE), "data", "isolated_vertices", "small8")
N = 8
MS = list(range(5, 12))
LOW = [4, 3, 2, 1, 0]
TYPES = "DSVF"
PAIRS = [(i, j) for j in range(1, N) for i in range(j)]
PASSED = True


def report(ok, name, msg):
    global PASSED
    if not ok:
        PASSED = False
    print(("PASS " if ok else "FAIL ") + name + ": " + msg)
    sys.stdout.flush()


# ----------------------------------------------------------------------------------------------- the graphs
def g6_bits(s):
    assert ord(s[0]) - 63 == N, s
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        assert 0 <= v < 64
        bits.extend((v >> k) & 1 for k in range(5, -1, -1))
    return bits[:len(PAIRS)]


def load_classes():
    path = os.path.join(DATA, "classes8.g6")
    g6 = [ln.strip() for ln in open(path) if ln.strip()]
    E = np.array([g6_bits(s) for s in g6], dtype=np.int64)          # classes x 28 edge indicators
    return g6, E


def iso_test(E):
    """pairwise non-isomorphism of the classes: group by (degree sequence, sorted neighbor degree sequences) and test every
    pair inside a group by an exact backtracking isomorphism test."""
    n = len(E)
    adj = np.zeros((n, N, N), dtype=np.int64)
    for k, (i, j) in enumerate(PAIRS):
        adj[:, i, j] = adj[:, j, i] = E[:, k]
    deg = adj.sum(2)
    groups = {}
    for g in range(n):
        inv = tuple(sorted((int(deg[g, v]), tuple(sorted(int(deg[g, u]) for u in range(N) if adj[g, v, u]))) for v in range(N)))
        groups.setdefault(inv, []).append(g)

    def iso(a, b):
        A, B = adj[a], adj[b]
        dA, dB = deg[a], deg[b]
        perm = [-1] * N
        used = [False] * N

        def rec(k):
            if k == N:
                return True
            for t in range(N):
                if used[t] or dA[k] != dB[t]:
                    continue
                if all(A[k, u] == B[t, perm[u]] for u in range(k)):
                    perm[k] = t; used[t] = True
                    if rec(k + 1):
                        return True
                    used[t] = False
            return False
        return rec(0)
    clash = 0
    for g in groups.values():
        for x in range(len(g)):
            for y in range(x + 1, len(g)):
                if iso(g[x], g[y]):
                    clash += 1
    return clash, len(groups)


def structures():
    """for each type, the list of structures as (inside edge-incidence column, rest-inside column) over the 28 pair indices."""
    P = {}
    sets = {"D": list(itertools.combinations(range(N), 3)), "S": list(itertools.combinations(range(N), 2)),
            "V": [(v,) for v in range(N)], "F": list(itertools.combinations(range(N), 4))}
    for T, ss in sets.items():
        ins = np.zeros((len(PAIRS), len(ss)), dtype=np.int64)
        rest = np.zeros((len(PAIRS), len(ss)), dtype=np.int64)
        inc = np.zeros((len(PAIRS), len(ss)), dtype=np.int64)
        for c, S in enumerate(ss):
            R = [v for v in range(N) if v not in S]
            for k, (i, j) in enumerate(PAIRS):
                if i in S and j in S:
                    ins[k, c] = 1
                if i in R and j in R:
                    rest[k, c] = 1
                if (i in S) or (j in S):
                    inc[k, c] = 1
        P[T] = (len(ss), ins, rest, inc)
    return P


class Data:
    def __init__(self):
        self.g6, self.E = load_classes()
        self.n = len(self.g6)
        self.m = self.E.sum(1)
        deg = np.zeros((self.n, N), dtype=np.int64)
        for k, (i, j) in enumerate(PAIRS):
            deg[:, i] += self.E[:, k]; deg[:, j] += self.E[:, k]
        self.iso = (deg == 0).sum(1)
        self.sgn = np.where(self.iso % 2 == 1, 1, -1)
        P = structures()
        self.vals = {}; self.L = {}
        for T in TYPES:
            ns, ins, rest, inc = P[T]
            inside = self.E @ ins                           # classes x structures
            if T == "V":
                deg_v = self.E @ inc                        # the degree of v (edges incident to v)
                tup = [deg_v, self.m[:, None] - deg_v]
            elif T == "F":
                r = self.E @ rest
                tup = [inside, self.m[:, None] - inside - r, r]
            else:
                r = self.E @ rest
                tup = [r, self.m[:, None] - inside - r, inside]
            code = np.zeros(inside.shape, dtype=np.int64)
            for a in tup:
                code = code * 64 + a
            uc = np.unique(code)
            self.vals[T] = [self._decode(c, len(tup)) for c in uc]
            col = np.searchsorted(uc, code)
            L = np.zeros((self.n, len(uc)), dtype=np.int64)
            for s in range(ns):
                np.add.at(L, (np.arange(self.n), col[:, s]), 1)
            assert (L.sum(1) == ns).all()
            self.L[T] = L
        self.pts = {}                                       # (T, m) -> columns of the profile points with coordinate sum m
        for T in TYPES:
            for mm in range(29):
                self.pts[T, mm] = [j for j, v in enumerate(self.vals[T]) if sum(v) == mm]
        self.cls = {mm: np.nonzero(self.m == mm)[0] for mm in range(29)}
        self.local = {}
        for mm in range(29):
            for k, g in enumerate(self.cls[mm]):
                self.local[int(g)] = k
        self._cv = {}

    @staticmethod
    def _decode(c, k):
        out = []
        for _ in range(k):
            out.append(int(c % 64)); c //= 64
        return tuple(reversed(out))

    def cutvec(self, T, mm, mask):
        """N^T(G) for the classes of slice mm (local order) for the cut with the given mask; cached."""
        key = (T, mm, mask)
        v = self._cv.get(key)
        if v is None:
            cols = [c for p, c in enumerate(self.pts[T, mm]) if (mask >> p) & 1]
            assert mask >> len(self.pts[T, mm]) == 0, "mask has a bit beyond the profile points of the slice"
            v = self.L[T][np.ix_(self.cls[mm], cols)].sum(1) if cols else np.zeros(len(self.cls[mm]), dtype=np.int64)
            self._cv[key] = v
        return v


# ----------------------------------------------------------------------------------------------- dichotomies
def mask_of(idx):
    m = 0
    for i in idx:
        m |= 1 << int(i)
    return m


def dich1(t, idx=None):
    if idx is None:
        idx = list(range(len(t)))
    out = {0, mask_of(idx)}
    for v in sorted(set(t)):
        out.add(mask_of(idx[i] for i in range(len(t)) if t[i] >= v))
        out.add(mask_of(idx[i] for i in range(len(t)) if t[i] <= v))
    return out


def prim(v):
    g = 0
    for x in v:
        g = gcd(g, int(x))
    v = tuple(int(x) // g for x in v)
    for x in v:
        if x != 0:
            if x < 0:
                v = tuple(-y for y in v)
            break
    return v


def dich2(P, idx=None):
    """all subsets {p : a.p > b} (a in R^2, b real) of the point set P, both orientations, incl. empty and full, as bitmasks over
    idx (default: positions in P).  Rays of the central arrangement in (a, b): lines through two points; the points off the line get
    their side, the points on the line take every threshold of their order along it."""
    P = [tuple(int(c) for c in p) for p in P]
    k = len(P)
    if idx is None:
        idx = list(range(k))
    full = mask_of(idx)
    out = {0, full}
    if k <= 1:
        return out
    A = np.array(P, dtype=np.int64)
    d0 = None
    for j in range(1, k):
        if P[j] != P[0]:
            d0 = A[j] - A[0]; break
    if d0 is None:
        return out
    cr = d0[0] * (A[:, 1] - A[0, 1]) - d0[1] * (A[:, 0] - A[0, 0])
    if (cr == 0).all():
        return dich1(list((A - A[0]) @ d0), idx)
    lines = set()
    for i in range(k):
        for j in range(i + 1, k):
            if P[i] == P[j]:
                continue
            n = prim((-(P[j][1] - P[i][1]), P[j][0] - P[i][0]))
            lines.add((n, n[0] * P[i][0] + n[1] * P[i][1]))
    for (n, b) in lines:
        v = A @ np.array(n) - b
        pos = mask_of(idx[i] for i in np.nonzero(v > 0)[0]); neg = mask_of(idx[i] for i in np.nonzero(v < 0)[0])
        on = [int(i) for i in np.nonzero(v == 0)[0]]
        t = [int(x) for x in A[on] @ np.array([n[1], -n[0]])]
        for s in dich1(t, [idx[i] for i in on]):
            out.add(pos | s); out.add(neg | s)
    return out


def planes3(A):
    k = len(A)
    planes = set()
    tri = np.array(list(itertools.combinations(range(k), 3)), dtype=np.int64)
    for c0 in range(0, len(tri), 200000):
        T = tri[c0:c0 + 200000]
        n = np.cross(A[T[:, 1]] - A[T[:, 0]], A[T[:, 2]] - A[T[:, 0]])
        ok = (n != 0).any(1)
        n = n[ok]; p0 = A[T[ok, 0]]
        g = np.gcd(np.gcd(np.abs(n[:, 0]), np.abs(n[:, 1])), np.abs(n[:, 2]))
        n = n // g[:, None]
        first = np.where(n[:, 0] != 0, n[:, 0], np.where(n[:, 1] != 0, n[:, 1], n[:, 2]))
        n = n * np.sign(first)[:, None]
        b = (n * p0).sum(1)
        for row in np.unique(np.column_stack([n, b]), axis=0):
            planes.add(tuple(int(x) for x in row))
    return planes


def dich3_iter(P):
    """yields bitmasks (with repeats) of all halfspace dichotomies {p : a.p > b} of the 3-dimensional point set P, which must span R^3
    affinely: the empty and full set, and for every plane through three affinely independent points the two sides together with every
    dichotomy (dich2) of the points on the plane."""
    A = np.array(P, dtype=np.int64)
    k = len(P)
    assert np.linalg.matrix_rank((A - A[0]).astype(float)) == 3
    yield 0
    yield (1 << k) - 1
    for (n0, n1, n2, b) in planes3(A):
        v = A @ np.array([n0, n1, n2]) - b
        pos = mask_of(np.nonzero(v > 0)[0]); neg = mask_of(np.nonzero(v < 0)[0])
        on = [int(i) for i in np.nonzero(v == 0)[0]]
        drop = 0 if n0 != 0 else (1 if n1 != 0 else 2)
        keep = [c for c in range(3) if c != drop]
        Q = [tuple(int(A[i, c]) for c in keep) for i in on]
        for s in dich2(Q, on):
            yield pos | s
            yield neg | s


def enum_selftest():
    """the enumerator against the closed count and against an LP, on random and lattice point sets."""
    from itertools import product
    rng = np.random.default_rng(8)
    P = [tuple(int(x) for x in rng.integers(-1000, 1000, 2)) for _ in range(7)]
    ok = len(dich2(P)) == 7 * 6 + 2                                          # a generic planar set of k points has k(k-1)+2
    P3 = [tuple(int(x) for x in rng.integers(-1000, 1000, 3)) for _ in range(9)]
    exp = 2 * sum(comb(8, i) for i in range(4))                                # generic: 2 * sum_{i<=3} C(k-1, i)
    got = len(set(dich3_iter(P3)))
    ok = ok and got == exp
    G = list(product(range(3), range(3), range(2)))                            # a lattice set with many coplanar points
    Dset = set(dich3_iter(G))
    Ag = np.array(G, float)
    seen = set()
    for _ in range(30000):
        a = rng.normal(size=3); val = Ag @ a; th = rng.choice(val) + rng.normal() * 0.3
        seen.add(mask_of(np.nonzero(val > th)[0]))
    ok = ok and seen <= Dset
    try:
        from scipy.optimize import linprog
        for mask in Dset:                                                      # every dichotomy found is realized (float LP, margin 1)
            rows = [([-x for x in list(G[i]) + [-1]] if (mask >> i) & 1 else list(G[i]) + [-1]) for i in range(len(G))]
            r = linprog(np.zeros(4), A_ub=np.array(rows, float), b_ub=-np.ones(len(G)), bounds=(None, None), method="highs")
            ok = ok and r.status == 0
    except ImportError:
        lp_ran = False
    else:
        lp_ran = True
    return ok, (got, exp, len(Dset), len(seen), lp_ran)


# ----------------------------------------------------------------------------------------------- the search
class Layout:
    """the profile points of slices 0..11 of one type, concatenated (slice 0 first); the offsets of the slices."""
    def __init__(self, D, T):
        self.T = T
        self.ks = [len(D.pts[T, m]) for m in range(12)]
        self.off = [sum(self.ks[:m]) for m in range(12)]
        self.points = [tuple(D.vals[T][j]) for m in range(12) for j in D.pts[T, m]]
        self.low_bits = self.off[5]
        self.ms_bits = sum(self.ks[5:12])

    def ms_key(self, masks):                    # masks of slices 5..11 -> one integer over slices 5..11
        key = 0
        for m, mk in zip(MS, masks):
            key |= int(mk) << (self.off[m] - self.off[5])
        return key

    def low_split(self, low):                   # integer over slices 0..4 -> masks (slice 4, 3, 2, 1, 0)
        return tuple((low >> self.off[m]) & ((1 << self.ks[m]) - 1) for m in LOW)


def enumerate_extensions(D, T, need, verbose=True):
    """for the type T: {ms_key: set of low integers} over all dichotomies of the profile points of slices 0..11 whose slice 5..11 part
    is in 'need' (a set of keys)."""
    Ly = Layout(D, T)
    t0 = time.time()
    if T == "V":
        it = iter(dich2([p[:2] for p in Ly.points]))
        npts = len(Ly.points)
    else:
        it = dich3_iter(Ly.points)
        npts = len(Ly.points)
    ext = {key: set() for key in need}
    allkeys = set()                                      # every signature on slices 5..11 (stages 1-3 start from these)
    msmask = (1 << Ly.ms_bits) - 1
    lowmask = (1 << Ly.low_bits) - 1
    o5 = Ly.low_bits
    ngen = 0
    for mask in it:
        ngen += 1
        key = (mask >> o5) & msmask
        allkeys.add(key)
        s = ext.get(key)
        if s is not None:
            s.add(mask & lowmask)
    if verbose:
        print("  type %s: %d profile points on slices 0..11, %d dichotomies generated (with repeats), %d signatures on slices 5..11, %.0f s" % (T, npts, ngen, len(allkeys), time.time() - t0))
    return Ly, ext, allkeys


def sample_test(D, T, Ly, ext, nsig=25, nper=60, seed=3):
    """optional: for some needed signatures, LP vertices of the cell (float, margin 1 on the slices 5..11) give real halfspaces; the low
    part of each must be among the extensions the enumeration found for that signature."""
    try:
        from scipy.optimize import linprog
    except ImportError:
        return None
    rng = np.random.default_rng(seed)
    keys = sorted(ext)
    pick = [keys[i] for i in rng.permutation(len(keys))[:nsig]]
    pts = np.array(Ly.points, dtype=float)
    if T == "V":
        pts = pts[:, :2]
    d = pts.shape[1]
    o5 = Ly.low_bits
    tested = bad = 0
    for key in pick:
        ms_pts = pts[o5:]
        fire = np.array([(key >> i) & 1 for i in range(Ly.ms_bits)], dtype=bool)
        # fire: a.p - b >= 1 ; not fire: a.p - b <= 0
        Aub = np.vstack([np.column_stack([-ms_pts[fire], np.ones(fire.sum())]), np.column_stack([ms_pts[~fire], -np.ones((~fire).sum())])])
        bub = np.r_[-np.ones(fire.sum()), np.zeros((~fire).sum())]
        for _ in range(nper):
            c = rng.normal(size=d + 1)
            r = linprog(c, A_ub=Aub, b_ub=bub, bounds=[(-40, 40)] * (d + 1), method="highs")
            if r.status != 0:
                continue
            val = pts @ r.x[:d] - r.x[d]
            low = val[:o5]
            if (np.abs(low) < 1e-6).any():
                continue
            lm = mask_of(np.nonzero(low > 0)[0])
            tested += 1
            if lm not in ext[key]:
                bad += 1
    return tested, bad


class Checker:
    def __init__(self, D, SV, certs):
        self.D, self.SV, self.certs = D, SV, certs
        self.bad = []

    def point_ok(self, si, c, y):
        D = self.D
        depth = len(c[0])
        if any(len(x) != depth for x in c) or depth > 5:
            return False
        used = set(MS) | set(LOW[:depth])
        sv = self.SV[si]
        tot = 0; bal = 0; sums = [0, 0, 0, 0]
        seen = set()
        for g, w in y:
            if not (isinstance(g, int) and isinstance(w, int)) or w <= 0 or g in seen or not (0 <= g < D.n):
                return False
            seen.add(g)
            mm = int(D.m[g])
            if mm not in used:
                return False
            tot += w; sg = int(D.sgn[g]); bal += sg * w
            li = D.local[g]
            for ti, T in enumerate(TYPES):
                mask = sv[T][mm - 5] if mm >= 5 else c[ti][LOW.index(mm)]
                sums[ti] += sg * w * int(D.cutvec(T, mm, mask)[li])
        return tot > 0 and bal == 0 and not any(sums)

    def replay(self, ext, layouts, indices):
        """returns (nodes, covered, failures)"""
        D = self.D
        nodes = covered = fail = 0
        used_keys = set()
        for si in indices:
            sv = self.SV[si]
            E = {}
            for T in TYPES:
                key = layouts[T].ms_key(sv[T])
                s = ext[T].get(key)
                if not s:
                    self.bad.append(("no extension of the signature of survivor %d, type %s" % (si, T)))
                    fail += 1
                    break
                E[T] = sorted({layouts[T].low_split(low) for low in s})
            else:
                stack = [(0, ((), (), (), ()))]
                while stack:
                    depth, choice = stack.pop()
                    nodes += 1
                    key = (si,) + choice
                    y = self.certs.get(key)
                    if y is not None:
                        used_keys.add(key)
                        if self.point_ok(si, choice, y):
                            covered += 1
                            continue
                        self.bad.append(("fooling point rejected at survivor %d depth %d" % (si, depth)))
                        fail += 1
                        continue
                    if depth == 5:
                        self.bad.append(("uncovered leaf at survivor %d" % si))
                        fail += 1
                        continue
                    opts = [sorted({e[depth] for e in E[T] if e[:depth] == choice[ti]}) for ti, T in enumerate(TYPES)]
                    for combo in itertools.product(*opts):
                        stack.append((depth + 1, tuple(choice[ti] + (combo[ti],) for ti in range(4))))
        return nodes, covered, fail, used_keys


def load_certs():
    certs = {}
    files = sorted(f for f in os.listdir(DATA) if f.startswith("stage4_") and f.endswith(".jsonl.gz"))
    for f in files:
        for ln in gzip.open(os.path.join(DATA, f), "rt"):
            r = json.loads(ln)
            key = (r["s"],) + tuple(tuple(x) for x in r["c"])
            if key in certs:
                raise ValueError("duplicate node " + str(key[:1]))
            certs[key] = [tuple(p) for p in r["y"]]
    return certs, files


def main():
    args = sys.argv[1:]
    quick = "--quick" in args
    t_start = time.time()
    man = json.load(open(os.path.join(DATA, "manifest.json")))
    D = Data()
    report(D.n == 12346 == man["classes"], "classes", "%d graph6 strings (the known number of graphs on 8 vertices is 12,346)" % D.n)
    clash, ng = iso_test(D.E)
    report(clash == 0, "classes-distinct", "no two of the %d classes are isomorphic (%d invariant groups, %d isomorphic pairs found)" % (D.n, ng, clash))
    report(int((D.sgn == 1).sum()) == man["odd_classes"], "parity", "%d classes with an odd number of isolated vertices (manifest: %d)" % (int((D.sgn == 1).sum()), man["odd_classes"]))
    SV = json.load(open(os.path.join(DATA, "survivors.json")))
    report(len(SV) == man["survivors"] == 808, "survivors", "%d survivors (MS-signatures of the four gates on slices 5..11)" % len(SV))
    certs, files = load_certs()
    sample_mode = quick or any(a.startswith("--only=") for a in args)
    if sample_mode:   # --quick / --only check a part of the records: the full count is not compared (it is in full mode)
        print("INFO points-loaded: %d fooling points in %d files (manifest: %d; not compared in --quick/--only mode)" % (len(certs), len(files), man["fooling_points"]))
    else:
        report(len(certs) == man["fooling_points"], "points-loaded", "%d fooling points in %d files (manifest: %d)" % (len(certs), len(files), man["fooling_points"]))
    ok, info = enum_selftest()
    report(ok, "enumerator-selftest", "generic counts %d = %d, lattice set %d dichotomies, %d sampled all found, %s" % (info[0], info[1], info[2], info[3],
           "every one realized by an LP" if info[4] else "LP realization test SKIPPED (scipy missing)"))
    only = [a for a in args if a.startswith("--only=")]
    indices = [int(x) for x in only[0][7:].split(",")] if only else (list(range(40)) if quick else list(range(len(SV))))
    quick = quick or bool(only)
    need = {T: {None} for T in TYPES}
    layouts = {T: Layout(D, T) for T in TYPES}
    need = {T: {layouts[T].ms_key(SV[i][T]) for i in indices} for T in TYPES}
    ext = {}; sigs = {}
    for T in TYPES:
        _, ext[T], sigs[T] = enumerate_extensions(D, T, need[T])
    report(all(ext[T][k] for T in TYPES for k in ext[T]), "extensions", "every signature has at least one extension; %s" %
           ", ".join("%s: %d signatures, %d extensions" % (T, len(ext[T]), sum(len(v) for v in ext[T].values())) for T in TYPES))
    if "--no-sample" not in args:
        for T in TYPES:
            r = sample_test(D, T, layouts[T], ext[T])
            if r is None:
                print("SKIP sampling test (scipy missing)"); break
            report(r[1] == 0, "sampling-" + T, "%d LP-sampled real halfspaces extending sampled signatures, %d with a low part missing from the enumeration" % r)
    ck = Checker(D, SV, certs)
    nodes, covered, fail, used = ck.replay(ext, layouts, indices)
    for msg in ck.bad[:5]:
        print("  " + msg)
    report(fail == 0, "tree", "%d nodes replayed, %d covered by a verified fooling point, %d failures" % (nodes, covered, fail))
    if not quick:
        report(nodes == man["nodes"] and covered == man["fooling_points"] == len(used), "counts",
               "nodes %d (manifest %d), fooling points used %d of %d (manifest %d)" % (nodes, man["nodes"], len(used), len(certs), man["fooling_points"]))
    if not quick and "--no-stages123" not in args:
        if os.path.exists(os.path.join(DATA, "stage1_pools.json.gz")):
            import check_small8_s123 as S123
            ctx123 = S123.run(D, layouts, sigs, DATA, report, D.cutvec)
        else:   # a full run must check all four stages
            report(False, "stages123", "data file stage1_pools.json.gz not present: stages 1-3 cannot be checked")
    print("%s in %.0f s" % ("ALL PASS" if PASSED else "FAILED", time.time() - t_start))
    if "--selftest" in args:
        mutation_tests(D, SV, certs, layouts, ext, indices)
        if not quick and "--no-stages123" not in args and os.path.exists(os.path.join(DATA, "stage1_pools.json.gz")):
            S123.mutation_tests(ctx123, D, report, D.cutvec)
    sys.exit(0 if PASSED else 1)


def mutation_tests(D, SV, certs, layouts, ext, indices):
    """each corrupted copy of a sample of the data must be rejected: some point fails, or the tree is uncovered."""
    global PASSED
    rng = random.Random(1)
    keys = sorted(certs)
    sample = [k for k in keys if k[0] in set(indices)]
    sample = rng.sample(sample, min(300, len(sample)))
    res = []

    def reject_point(si, c, y):
        return not Checker(D, SV, {}).point_ok(si, c, y)

    def mut_all(name, f):
        acc = 0; n = 0
        for k in sample:
            y = certs[k]; r = f(k, y)
            if r is None:
                continue
            n += 1
            si, c, y2 = r
            if not reject_point(si, c, y2):
                acc += 1
        res.append((name, n, acc))
    mut_all("one weight +1", lambda k, y: (k[0], k[1:], [(y[0][0], y[0][1] + 1)] + y[1:]))
    mut_all("a weight made 0", lambda k, y: (k[0], k[1:], [(y[0][0], 0)] + y[1:]))
    mut_all("a weight made negative", lambda k, y: (k[0], k[1:], [(y[0][0], -y[0][1])] + y[1:]))
    mut_all("one entry dropped", lambda k, y: (k[0], k[1:], y[1:]) if len(y) > 1 else None)
    def swap_sign(k, y):
        g0 = y[0][0]
        used = {a for a, _ in y}
        for g in D.cls[int(D.m[g0])]:
            if int(D.sgn[g]) != int(D.sgn[g0]) and int(g) not in used:
                return (k[0], k[1:], [(int(g), y[0][1])] + y[1:])
        return None
    mut_all("class replaced by one of the other sign (same slice)", swap_sign)
    def changing_points(T, mm, y):
        """profile points p of slice mm whose bit, flipped in the cut of T, changes the sum (T) by a nonzero amount: the net count
        sum over the classes of y on that slice, with their signs and weights, is not 0 (otherwise the corrupted cut is still fooled)."""
        out = []
        for p, col in enumerate(D.pts[T, mm]):
            delta = sum(int(D.sgn[g]) * w * int(D.L[T][g, col]) for g, w in y if int(D.m[g]) == mm)
            if delta != 0:
                out.append(p)
        return out

    def flip_bit(k, y):
        """flip the bit of one profile point that changes a sum (changing_points) in the cut of a type at the slice of the first
        low-slice class of y; n/a when there is none."""
        c = [list(x) for x in k[1:]]
        for g, _ in y:
            mm = int(D.m[g])
            if mm > 4:
                continue
            ti = rng.randrange(4)
            T = TYPES[ti]
            ps = changing_points(T, mm, y)
            if not ps:
                continue
            c[ti][LOW.index(mm)] ^= 1 << rng.choice(ps)
            return (k[0], tuple(tuple(x) for x in c), y)
        return None
    mut_all("one cut mask bit flipped (a profile point that changes a sum, low slice)", flip_bit)
    def flip_survivor(k, y):
        """flip the bit of one profile point that changes a sum in the survivor's cut on the slice of the first class of y on slices
        5..11; the corrupted survivor list is checked, not the node."""
        for g, _ in y:
            mm = int(D.m[g])
            if mm < 5:
                continue
            ti = rng.randrange(4)
            T = TYPES[ti]
            ps = changing_points(T, mm, y)
            if not ps:
                continue
            SV2 = {k[0]: {T2: list(v) for T2, v in SV[k[0]].items()}}
            SV2[k[0]][T][mm - 5] ^= 1 << rng.choice(ps)
            return (k[0], k[1:], y, SV2)
        return None
    acc = n = 0
    for k in sample:
        r = flip_survivor(k, certs[k])
        if r is None:
            continue
        n += 1
        si, c, y2, SV2 = r
        if Checker(D, SV2, {}).point_ok(si, c, y2):
            acc += 1
    res.append(("one cut mask bit of the SURVIVOR flipped (a profile point that changes a sum, slice 5..11)", n, acc))
    for name, n, acc in res:
        ok = acc == 0 and n > 0
        if n == 0:
            print("N/A  mutation %s (cannot act)" % name)
            continue
        if not ok:
            PASSED = False
        print(("PASS " if ok else "FAIL ") + "mutation %s: %d corrupted points tested, %d accepted" % (name, n, acc))
    # tree-level mutations: a missing point must be an uncovered leaf or force children that are uncovered
    for name, drop in (("a depth-5 fooling point removed", lambda k: len(k[1]) == 5), ("any fooling point removed", lambda k: True)):
        cand = [k for k in keys if k[0] in set(indices) and drop(k)]
        if not cand:
            print("N/A  mutation %s" % name); continue
        k = cand[0]
        c2 = dict(certs); del c2[k]
        _, _, fail, _ = Checker(D, SV, c2).replay(ext, layouts, [k[0]])
        ok = fail > 0
        if not ok:
            PASSED = False
        print(("PASS " if ok else "FAIL ") + "mutation %s: replay of survivor %d gives %d failures" % (name, k[0], fail))
    print("MUTATIONS ALL REJECTED" if PASSED else "MUTATION TESTS FAILED")


if __name__ == "__main__":
    main()
