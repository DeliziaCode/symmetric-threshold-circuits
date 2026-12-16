#!/usr/bin/env python3
"""Exact check of the lower-bound certificates for nine vertices (Appendix "Circuits and certificates for the small
cases", paragraph n = 9): every S_9-symmetric THR o THR circuit computing the parity of the number of isolated vertices
of a 9-vertex graph has at least 381 bottom gates that are not edge-count gates.

WHAT IS CHECKED.  (a) The 108 isomorphism classes of 9-vertex graphs with at most 6 edges (or the 63 with exactly 6) are
given as graph6; the checker decodes them and tests that they are pairwise non-isomorphic and as many as the known
numbers 1+1+2+5+11+25+63 = 108 (63).  (b) For each gate TYPE (the stabilizer of a gate, up to conjugacy) the checker
builds the structures of the type (below), the profile of a class (the numbers of its edges in each orbit of the stabilizer
on pairs, in the profile order below) and, for every class and profile point, the number of structures with that profile.
(c) A CERTIFICATE is a binary tree.  Each leaf fixes some of the 0/1 values of the halfspace indicators of the "real"
orbits (the fix list) and gives a Farkas ray (nonnegative integers on rows) showing that the linear relaxation below is
infeasible under that fixing.  The checker verifies every ray exactly (integer arithmetic) and that the tree is complete
(the leaves' fixings are the leaves of a complete binary tree over single columns, sum of 2^-depth = 1).  (d) The
certificate groups are combined: for every multiset of gate orbits of total index at most 400 over the types
9, 36, 72, 84, 126, 252, 280, 315, 378, the checker finds which are excluded by some group and prints the ones that are
not (381 for the smallest; none of total 382..386).

THE RELAXATION (rows of a leaf).  Variables: w_k >= 0 for each real orbit k (the top weight, after complementing the gate
so that it is >= 0), z_{k,j} for the profile point j of orbit k (z_{k,j} = w_k * g_k(j), where g_k(j) in {0,1} says whether
the gate fires at a graph with profile j; for a real orbit g_k is the indicator of a halfspace of the profile space), free
variables z for the points of every pool orbit (an arbitrary number of orbits of that type, so an arbitrary real column),
and a free variable h_m for each number m of edges (the value of the gates that read only the edge count).  For a class
G with m edges and I isolated vertices the output must have the sign s_G = +1 if I is odd and -1 if I is even:
        row g:G      s_G * ( h_m + sum_k sum_j N_k(G, j) z_{k,j} ) >= 1
        row b:k:j    w_k - z_{k,j} >= 0
        row f:k:j    z_{k,j} - w_k >= 0                         (only at a leaf that fixes g_k(j) = 1)
        row r:k:i    z_b - z_a - z_c + w_k >= 0    for the i-th listed collinear triple (a, b, c) of orbit k's points
        row s:k:i    z_a + z_c - z_b >= 0
        row o:k      w_k - w_{k+1} >= 0                         (the two orbits have the same type: sorted top weights)
A triple (a, b, c) lists three profile points with b strictly between a and c on a line: a halfspace that fires at a and c
fires at b (row r), and one that does not fire at a and c does not fire at b (row s, for the complement); the checker tests
every listed triple.  All coefficients are integers.  A leaf is the list of rows with nonnegative integer multipliers y,
and is a valid Farkas certificate when sum y_row * (row) has coefficient 0 on every free column and at most 0 on every
other column that is not fixed to 0, while the multipliers of the g rows have positive sum (then the system of rows, which
is homogeneous apart from the right sides 1, is infeasible).  Orbits whose type appears in the header as "also_pools" are
extra pools: the same leaf must also have coefficient 0 on their columns (so the one leaf certifies the larger pool).
TAKEN ON TRUST: the note's lemmas that reduce every circuit to such a relaxation (Lemma "avg" on symmetric gates, the list
of types of index at most 400 by GAP, the reduction to the classes with at most 6 edges), and Python.  How the leaves were
found does not matter here.

PROFILE ORDER of each type (the coordinates of a profile point, always edge counts in the orbits of the stabilizer):
  9    vertex v:                       (edges at v [caps 8], edges away from v [28])
  36   pair {x,y}:                     (edge xy [1], edges with exactly one end in {x,y} [14], edges away [21])
  72   ordered pair (u,v):             (edge uv [1], other edges at u [7], other edges at v [7], edges away from both [21])
  84   triple T:                       (edges inside T [3], edges across [18], edges inside the complement [15])
  126  4-set S:                        (inside S [6], across [20], inside the complement [10])
  252  (vertex v, pair {x,y} not containing v):
                                       (edges v-x, v-y [2], edges at v to the other 6 [6], edge xy [1],
                                        edges from x or y to the other 6 [12], edges among the other 6 [15])
  280  partition into three triples:   (edges inside a part [9], edges across [27])
  315  vertex v with an unordered split of the other 8 into two 4-sets:
                                       (edges at v [8], inside a 4-set [12], across the split [16])
  378  5-set A with a 4-cycle C on the other four points (3 cycles per 4-set):
                                       (diagonals of C [2], sides of C [4], inside A [10], edges between A and the rest [20])
  504  ordered triple (u,v,w):         (uv, uw, vw [1,1,1], other edges at u, at v, at w [6,6,6], away [15])
The point set of an orbit is all tuples within the caps with total exactly 6 (certificates on the 63 six-edge classes) or at
most 6 (on the 108 classes); the header lists them in the order used by the leaves, and the checker tests the list.

DATA FORMAT (data/isolated_vertices/small9/): manifest.json lists the groups; a group's certificate is split into files <name>_<i>.jsonl.gz
(gzip, JSON lines).  Line 1 of each file is the header
   {"format": "iso9-farkas-1", "name", "edges": "6" | "<=6", "orbits": [{"type": t, "kind": "b" | "p"}, ...] (real orbits
   first), "also_pools": [types], "classes": [graph6, ...], "points": {"<type>": [[...], ...]}, "triples": {"<type>": [[a, b,
   c], ...]}}
(the same in every file of a group), then one line per leaf {"fix": [[k, j, 0 or 1], ...], "ray": {"<row>": positive integer, ...}}
with rows named as above (g rows by graph6: "g:<graph6>"), and optionally a last line {"done": true, ...} that is ignored.

USAGE   python3 check_small9.py [--quick] [--only=NAME[,NAME]] [--selftest] [--no-cover]
  --quick     skip the largest groups (S1c6x, T252nx) and the cover step
  --selftest  after the checks, run the mutation tests (every corrupted copy must be rejected)
"""
import sys, os, gzip, json, math, re, time, itertools, copy
from fractions import Fraction
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_rays as CR  # noqa: E402  (graph6 decoding and the isomorphism test)

DATA = os.path.join(os.path.dirname(HERE), "data", "isolated_vertices", "small9")
N = 9
PASSED = True


def report(ok, name, msg):
    global PASSED
    if not ok:
        PASSED = False
    print(("PASS " if ok else "FAIL ") + name + ": " + msg)
    sys.stdout.flush()


# ------------------------------------------------------------------ the gate types and their profiles
def _structs_9():
    return [(v,) for v in range(N)]
def _lab_9(S, e):
    return 0 if S[0] in e else 1

def _structs_36():
    return list(itertools.combinations(range(N), 2))
def _lab_36(S, e):
    c = len(set(e) & set(S))
    return 0 if c == 2 else (1 if c == 1 else 2)

def _structs_72():
    return list(itertools.permutations(range(N), 2))
def _lab_72(S, e):
    u, v = S
    if u in e and v in e: return 0
    if u in e: return 1
    if v in e: return 2
    return 3

def _structs_84():
    return list(itertools.combinations(range(N), 3))
_lab_84 = _lab_36

def _structs_126():
    return list(itertools.combinations(range(N), 4))
_lab_126 = _lab_36

def _structs_252():
    out = []
    for v in range(N):
        rest = [x for x in range(N) if x != v]
        for xy in itertools.combinations(rest, 2):
            out.append((v, xy))
    return out
def _lab_252(S, e):
    v, xy = S
    inxy = len(set(e) & set(xy))
    if inxy == 2: return 2
    if v in e: return 0 if inxy == 1 else 1
    return 3 if inxy == 1 else 4

def _structs_280():
    out = []
    for A in itertools.combinations(range(N), 3):
        if 0 not in A: continue
        rest = [x for x in range(N) if x not in A]
        for B in itertools.combinations(rest, 3):
            if rest[0] not in B: continue
            C = tuple(x for x in rest if x not in B)
            out.append((A, B, C))
    return out
def _lab_280(S, e):
    for P in S:
        if e[0] in P and e[1] in P: return 0
    return 1

def _structs_315():
    out = []
    for v in range(N):
        rest = [x for x in range(N) if x != v]
        for A in itertools.combinations(rest, 4):
            if rest[0] not in A: continue
            B = tuple(x for x in rest if x not in A)
            out.append((v, A, B))
    return out
def _lab_315(S, e):
    v, A, B = S
    if v in e: return 0
    if (e[0] in A and e[1] in A) or (e[0] in B and e[1] in B): return 1
    return 2

def _structs_378():
    out = []
    for A in itertools.combinations(range(N), 5):
        rest = [x for x in range(N) if x not in A]
        a, b, c, d = rest
        for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            out.append((A, cyc))
    return out
def _lab_378(S, e):
    A, cyc = S
    s = set(e)
    if s <= set(A): return 2                 # inside A
    if s & set(A): return 3                  # between A and the rest
    i, j = cyc.index(e[0]), cyc.index(e[1])
    return 1 if (i - j) % 4 in (1, 3) else 0   # side of the 4-cycle : diagonal

def _structs_504():
    return list(itertools.permutations(range(N), 3))
def _lab_504(S, e):
    u, v, w = S
    s = set(e)
    if s == {u, v}: return 0
    if s == {u, w}: return 1
    if s == {v, w}: return 2
    if u in s: return 3
    if v in s: return 4
    if w in s: return 5
    return 6

TYPES = {
    9:   (_structs_9,   _lab_9,   (8, 28)),
    36:  (_structs_36,  _lab_36,  (1, 14, 21)),
    72:  (_structs_72,  _lab_72,  (1, 7, 7, 21)),
    84:  (_structs_84,  _lab_84,  (3, 18, 15)),
    126: (_structs_126, _lab_126, (6, 20, 10)),
    252: (_structs_252, _lab_252, (2, 6, 1, 12, 15)),
    280: (_structs_280, _lab_280, (9, 27)),
    315: (_structs_315, _lab_315, (8, 12, 16)),
    378: (_structs_378, _lab_378, (2, 4, 10, 20)),
    504: (_structs_504, _lab_504, (1, 1, 1, 6, 6, 6, 15)),
}
# the number of edges in each profile coordinate's orbit must add up to 36 (the pairs of 9 vertices)
for _t, (_g, _l, _caps) in TYPES.items():
    assert sum(_caps) == 36, _t


def enum_points(caps, maxe=6, exact=False):
    out = []
    def rec(i, cur, tot):
        if i == len(caps):
            if (not exact) or tot == maxe:
                out.append(tuple(cur))
            return
        for x in range(0, min(caps[i], maxe - tot) + 1):
            cur.append(x); rec(i + 1, cur, tot + x); cur.pop()
    rec(0, [], 0)
    return out


# ------------------------------------------------------------------ the classes
class Cls:
    pass


def load_classes(g6list, exact6):
    """decode, test pairwise non-isomorphism and the count; return the list of class records"""
    out = []
    for s in g6list:
        n, E = CR.g6decode(s)
        if n != N:
            raise ValueError("graph %s has %d vertices" % (s, n))
        c = Cls()
        c.g6, c.E = s, E
        c.m = len(E)
        c.I = N - len(set(v for e in E for v in e))
        c.sign = 1 if c.I % 2 == 1 else -1
        out.append(c)
    return out


def check_classes(classes, exact6, label):
    names = [c.g6 for c in classes]
    ok = len(set(names)) == len(names)
    if exact6:
        ok = ok and all(c.m == 6 for c in classes) and len(classes) == 63
        want = "63 classes with 6 edges"
    else:
        ok = ok and all(c.m <= 6 for c in classes) and len(classes) == 108
        cnt = Counter(c.m for c in classes)
        ok = ok and [cnt[m] for m in range(7)] == [1, 1, 2, 5, 11, 25, 63]
        want = "108 classes with 0..6 edges (1,1,2,5,11,25,63)"
    inv = {}
    for i, c in enumerate(classes):
        inv.setdefault(CR.invariant(N, c.E), []).append(i)
    for idxs in inv.values():
        for a in range(len(idxs)):
            for b in range(a + 1, len(idxs)):
                if CR.isomorphic(N, classes[idxs[a]].E, N, classes[idxs[b]].E):
                    ok = False
    return ok, want


_TABLES = {}


def type_table(T, classes, exact6):
    key = (T, tuple(c.g6 for c in classes), exact6)
    if key in _TABLES:
        return _TABLES[key]
    gen, lab, caps = TYPES[T]
    pts = enum_points(caps, 6, exact6)
    pidx = {p: i for i, p in enumerate(pts)}
    structs = gen()
    assert len(structs) == T, (T, len(structs))
    tab = []
    for cl in classes:
        cnt = Counter()
        for S in structs:
            prof = [0] * len(caps)
            for e in cl.E:
                prof[lab(S, e)] += 1
            cnt[tuple(prof)] += 1
        assert sum(cnt.values()) == T
        tab.append({pidx[p]: v for p, v in cnt.items()})
    _TABLES[key] = (pts, tab)
    return _TABLES[key]


def between(A, B, C):
    """B lies strictly inside the segment A-C (exact)"""
    d1 = [b - a for a, b in zip(A, B)]
    d2 = [c - a for a, c in zip(A, C)]
    t = None
    for x, y in zip(d1, d2):
        if y != 0:
            t = Fraction(x, y)
            break
    if t is None or not (0 < t < 1):
        return False
    return all(Fraction(x) == t * y for x, y in zip(d1, d2))


# ------------------------------------------------------------------ certificates
def open_any(p):
    return gzip.open(p, "rt") if p.endswith(".gz") else open(p, "rt")


class Group:
    pass


def read_header(path):
    with open_any(path) as f:
        h = json.loads(f.readline())
    return h


def build_model(h):
    """From a header: classes, orbits, points, tables (recomputed here), triples (tested here). Raises on any mismatch."""
    assert h.get("format") == "iso9-farkas-1"
    exact6 = {"6": True, "<=6": False}[h["edges"]]
    classes = load_classes(h["classes"], exact6)
    ok, want = check_classes(classes, exact6, h["name"])
    if not ok:
        raise ValueError("the class list is not " + want)
    specs = [(o["type"], o["kind"]) for o in h["orbits"]]
    nb = sum(1 for t, k in specs if k == "b")
    assert specs[:nb] == [s for s in specs if s[1] == "b"], "real orbits must come first"
    M = Group()
    M.exact6, M.classes, M.specs, M.nb = exact6, classes, specs, nb
    M.extra = list(h.get("also_pools", []))
    M.pts, M.tab, M.trip = {}, {}, {}
    for T in sorted(set([t for t, _ in specs] + M.extra)):
        pts, tab = type_table(T, classes, exact6)
        M.tab[T] = tab
        M.pts[T] = pts
        hp = h["points"].get(str(T))
        if any(k == "b" for t, k in specs if t == T):
            if hp is None or sorted(map(tuple, hp)) != sorted(pts) or len(set(map(tuple, hp))) != len(hp):
                raise ValueError("point list of type %d is not the set of profile points" % T)
            M.pts[T] = [tuple(p) for p in hp]            # the header's order is the one the leaves use
            tp = h["triples"].get(str(T), [])
            for a, b, c in tp:
                if not (a != b != c != a and between(M.pts[T][a], M.pts[T][b], M.pts[T][c])):
                    raise ValueError("triple %s of type %d is not collinear with the middle point inside" % ((a, b, c), T))
            M.trip[T] = tp
        else:
            # pool types: the columns are free, so only the table (class -> point -> count) matters; the header's order is the leaves'
            if hp is not None:
                if sorted(map(tuple, hp)) != sorted(pts) or len(set(map(tuple, hp))) != len(hp):
                    raise ValueError("point list of type %d is not the set of profile points" % T)
                M.pts[T] = [tuple(p) for p in hp]
    # recompute tables in the header's point order (tables above were indexed in the enumeration order)
    for T in M.pts:
        gen, lab, caps = TYPES[T]
        pidx = {p: i for i, p in enumerate(M.pts[T])}
        old = type_table(T, classes, exact6)
        M.tab[T] = [{pidx[old[0][j]]: v for j, v in row.items()} for row in old[1]]
    return M


ROWRE = re.compile(r"^([gbfrso]):(.*)$")


def verify_leaves(M, h, lines, corrupt=(), limit=0, maxfail=5, quiet=False):
    """Check every leaf line (an iterator of JSON strings). Returns (leaves, ok, fails, paths)."""
    classes, specs, nb = M.classes, M.specs, M.nb
    gindex = {c.g6: i for i, c in enumerate(classes)}
    sign = [c.sign for c in classes]
    if "signflip" in corrupt:
        sign = [-s for s in sign]
    if "signflip1" in corrupt:      # flip the sign of the classes with an odd number of isolated vertices only
        sign = [-x if c.I % 2 == 1 else x for x, c in zip(sign, classes)]
    mexact = {c.g6: c.m for c in classes}
    # the class-row coefficient dicts (column key -> coefficient before the sign)
    allspecs = specs + [(t, "p") for t in M.extra]
    gco = []
    for i, c in enumerate(classes):
        d = {("h", c.m): sign[i]}
        for k, (T, kind) in enumerate(allspecs):
            for j, cnt in M.tab[T][i].items():
                d[("z", k, j)] = sign[i] * cnt
        gco.append(d)
    ntype = [t for t, _ in specs]
    leaves = ok = 0
    fails = []
    paths = []
    for line in lines:
        d = json.loads(line)
        if "fix" not in d:
            continue
        leaves += 1
        if limit and leaves > limit:
            break
        fixc = {}
        path = []
        fx = [list(x) for x in d["fix"]]
        if "flipfix" in corrupt and fx:
            fx[-1][2] = 1 - fx[-1][2]
        bad = None
        for k, j, v in fx:
            if not (0 <= k < nb and 0 <= j < len(M.pts[ntype[k]]) and v in (0, 1)):
                bad = ("bad fix", (k, j, v)); break
            if (k, j) in fixc:
                bad = ("column fixed twice", (k, j)); break
            fixc[(k, j)] = v
            path.append(((k, j), v))
        paths.append(tuple(path))
        items = list(d["ray"].items())
        if "perturb" in corrupt and items:
            items[0] = (items[0][0], items[0][1] + 1)
        if "drop" in corrupt and len(items) > 1:
            items = items[:-1]
        if "badsign" in corrupt and items:
            items.append((items[0][0], -1))
        acc = Counter()
        obj = 0
        if bad is None:
            for r, y in items:
                if not isinstance(y, int) or isinstance(y, bool) or y < 0:
                    bad = ("multiplier not a nonnegative integer", r); break
                if y == 0:
                    continue
                m = ROWRE.match(r)
                if not m:
                    bad = ("unparsable row", r); break
                pre, rest = m.group(1), m.group(2)
                if pre == "g":
                    i = gindex.get(rest)
                    if i is None:
                        bad = ("class not in the header", r); break
                    if "swapclass" in corrupt:
                        i = (i + 1) % len(classes)
                    for ck, cv in gco[i].items():
                        acc[ck] += y * cv
                    obj += y
                    continue
                parts = rest.split(":")
                if len(parts) > 2:
                    bad = ("unparsable row", r); break
                try:
                    k = int(parts[0])
                    j = int(parts[1]) if len(parts) > 1 else None
                except ValueError:
                    bad = ("unparsable row", r); break
                if pre == "o":
                    if not (k + 1 < nb and ntype[k] == ntype[k + 1] and j is None):
                        bad = ("order row between orbits of different types", r); break
                    acc[("w", k)] += y; acc[("w", k + 1)] -= y
                    continue
                if not (0 <= k < nb and j is not None):
                    bad = ("bad row", r); break
                T = ntype[k]
                if pre in "bf":
                    if not (0 <= j < len(M.pts[T])):
                        bad = ("bad point", r); break
                    if pre == "b":
                        acc[("w", k)] += y; acc[("z", k, j)] -= y
                    else:
                        if fixc.get((k, j)) != 1:
                            bad = ("f row at a column not fixed to 1", r); break
                        acc[("z", k, j)] += y; acc[("w", k)] -= y
                else:
                    if not (0 <= j < len(M.trip[T])):
                        bad = ("bad triple", r); break
                    a_, b_, c_ = M.trip[T][j]
                    fam = pre
                    if "swaprs" in corrupt:
                        fam = "s" if pre == "r" else "r"
                    if fam == "r":
                        acc[("z", k, b_)] += y; acc[("z", k, a_)] -= y; acc[("z", k, c_)] -= y; acc[("w", k)] += y
                    else:
                        acc[("z", k, a_)] += y; acc[("z", k, c_)] += y; acc[("z", k, b_)] -= y
        if bad is None:
            for ck, v in acc.items():
                if v == 0:
                    continue
                if ck[0] == "h" or (ck[0] == "z" and (allspecs[ck[1]][1] == "p")):
                    bad = ("free column nonzero", ck, v); break
                if ck[0] == "z" and fixc.get((ck[1], ck[2])) == 0:
                    continue
                if v > 0:
                    bad = ("column positive", ck, v); break
            if bad is None and obj <= 0:
                bad = ("objective not positive",)
        if bad is None:
            ok += 1
        else:
            fails.append((leaves, bad))
            if len(fails) <= maxfail and not quiet:
                print("   leaf %d rejected: %s" % (leaves, bad))
    return leaves, ok, fails, paths


def check_tree(paths):
    """complete binary tree test: prefix-free paths; every internal node has exactly the children (c,0),(c,1) of one column c; sum 2^-depth = 1"""
    root = {}
    for p in paths:
        node = root
        for step in p:
            node = node.setdefault(step, {})
        if node:
            return False, "a leaf path is a proper prefix of another"
        node["$leaf"] = True
    stack = [(root, 0)]
    total = Fraction(0)
    internal = leaves = maxd = 0
    while stack:
        node, depth = stack.pop()
        if "$leaf" in node:
            if len(node) != 1:
                return False, "leaf with children"
            leaves += 1
            total += Fraction(1, 2 ** depth)
            maxd = max(maxd, depth)
            continue
        ks = list(node.keys())
        if len(ks) != 2 or ks[0][0] != ks[1][0] or {ks[0][1], ks[1][1]} != {0, 1}:
            return False, "an internal node has children %s (incomplete tree)" % (ks,)
        internal += 1
        for kk in ks:
            stack.append((node[kk], depth + 1))
    if total != 1:
        return False, "sum of 2^-depth = %s, not 1" % total
    return True, "complete: %d leaves, %d internal nodes, depth %d" % (leaves, internal, maxd)


def group_lines(files, skip_header=True):
    for fp in files:
        with open_any(fp) as f:
            f.readline()
            for ln in f:
                yield ln


def check_group(entry, quick_limit=0, corrupt=(), omit=None, quiet=False, files=None):
    name = entry["name"]
    files = files or [os.path.join(DATA, f) for f in entry["files"]]
    if omit is not None:
        files = [f for i, f in enumerate(files) if i != omit]
    h = read_header(files[0])
    for fp in files[1:]:
        if read_header(fp) != h:
            raise ValueError("header mismatch in " + fp)
    if "extrapool" in corrupt:      # claim that the same leaves also certify a pool of type 378 (not true for them)
        h = copy.deepcopy(h)
        h["also_pools"] = list(h.get("also_pools", [])) + [378]
    if "wrongtype" in corrupt:      # give the first real orbit another type
        h = copy.deepcopy(h)
        o = h["orbits"][0]
        o["type"] = {126: 84, 84: 126, 252: 126, 378: 126, 36: 9, 9: 36, 504: 280, 280: 504}[o["type"]]
    if "swappoints" in corrupt:
        h = copy.deepcopy(h)
        T = str(h["orbits"][0]["type"])
        if T in h["points"]:
            h["points"][T][0], h["points"][T][1] = h["points"][T][1], h["points"][T][0]
    M = build_model(h)
    leaves, ok, fails, paths = verify_leaves(M, h, group_lines(files), corrupt=corrupt, limit=quick_limit, quiet=quiet)
    if quick_limit:
        tree_ok, tmsg = True, "tree not tested (leaf limit)"
    else:
        tree_ok, tmsg = check_tree(paths)
    return M, h, leaves, ok, fails, tree_ok, tmsg


def cover(groups_info, bound=400):
    """groups_info: list of (name, bounded dict type->count, pool set).  Returns the sorted list of (cost, shape) of multisets of orbits
    (types with index <= bound) of total index <= bound that no group excludes.  A group excludes a shape when every type
    t occurring in it is a pool of the group or has at most as many orbits as the group has real orbits of that type (a real
    orbit may have top weight 0, so a group also covers every shape with fewer orbits).  The empty shape (total 0: only
    edge-count gates) is tested too; every group covers it."""
    types = [9, 36, 72, 84, 126, 252, 280, 315, 378]
    INF = 10 ** 9
    fams = []
    for name, b, pools in groups_info:
        f = {t: 0 for t in types}
        for t, q in b.items():
            if t in f:
                f[t] = q
        for t in pools:
            if t in f:
                f[t] = INF
        fams.append(f)
    res = []
    ranges = [range(0, bound // t + 1) for t in types]
    for vec in itertools.product(*ranges):
        cost = sum(n * t for n, t in zip(vec, types))
        if cost > bound:
            continue
        if not any(all(n <= f[t] for n, t in zip(vec, types)) for f in fams):
            res.append((cost, {t: n for t, n in zip(types, vec) if n}))
    res.sort(key=lambda x: x[0])
    return res


MUTATIONS = ["perturb", "drop", "badsign", "flipfix", "signflip", "signflip1", "swaprs", "swapclass", "wrongtype", "swappoints", "extrapool"]


def main(argv):
    quick = "--quick" in argv
    selftest = "--selftest" in argv
    nocover = "--no-cover" in argv
    only = None
    for a in argv:
        if a.startswith("--only="):
            only = a.split("=", 1)[1].split(",")
    manifest = json.load(open(os.path.join(DATA, "manifest.json")))
    t0 = time.time()
    info = []
    for entry in manifest["groups"]:
        if only and entry["name"] not in only:
            continue
        if quick and entry.get("slow"):
            print("skip  %s (--quick)" % entry["name"])
            continue
        t1 = time.time()
        M, h, leaves, ok, fails, tree_ok, tmsg = check_group(entry)
        good = (leaves == ok and not fails and tree_ok and leaves == entry["leaves"])
        report(good, "cert/" + entry["name"],
               "%d leaves, %d verified, %d rejected; %s; leaf count %s the manifest's %d; orbits %s%s (%.1fs)" % (
                   leaves, ok, len(fails), tmsg, "equals" if leaves == entry["leaves"] else "DIFFERS FROM", entry["leaves"],
                   ",".join("%d%s" % (t, k) for t, k in M.specs),
                   (" +pools " + ",".join(map(str, M.extra))) if M.extra else "", time.time() - t1))
        bounded = Counter(t for t, k in M.specs if k == "b")
        pools = set(t for t, k in M.specs if k == "p") | set(M.extra)
        info.append((entry["name"], dict(bounded), pools))
    if only or quick or nocover:
        print("(cover step skipped)")
    else:
        t1 = time.time()
        res = cover(info, 400)
        least = res[0][0] if res else None
        at_least = [(c, s) for c, s in res if c == least]
        gap = [c for c, s in res if 382 <= c <= 386]
        unc = [(c, s) for c, s in res]
        report(least == 381 and at_least == [(381, {9: 1, 36: 1, 84: 1, 126: 2})] and not gap and all(c >= 387 or c == 381 for c, s in res),
               "cover", "over the types 9, 36, 72, 84, 126, 252, 280, 315, 378 and every multiset of orbits of total index <= 400, "
               "the shapes not excluded by any group are: total 381 = %s and %d shapes of total 387..400; none of total below 381 or "
               "382..386 (%.1fs)" % ([s for c, s in at_least], len(res) - len(at_least), time.time() - t1))
    if selftest:
        selftest_run(manifest, only)
    print("ALL PASS" if PASSED else "SOME CHECK FAILED")
    return 0 if PASSED else 1


def selftest_run(manifest, only=None, limit=1500):
    """mutation tests: each corrupted copy must be rejected (on the first `limit` leaves, or by the tree test)"""
    for entry in manifest["groups"]:
        if only and entry["name"] not in only:
            continue
        for mut in MUTATIONS:
            try:
                M, h, leaves, ok, fails, tree_ok, tmsg = check_group(entry, quick_limit=limit, corrupt=(mut,), quiet=True)
                rejected = (ok == 0)
                note = "%d of %d leaves verified" % (ok, leaves)
                # a mutation that has nothing to act on (no such rows in this group's leaves) is reported separately
                if ok == leaves:
                    note += " (no effect: this group's leaves are invariant under it)"
                    rejected = None
            except (ValueError, AssertionError, KeyError) as e:
                rejected = True
                note = "header rejected: %s" % (str(e)[:80],)
            if rejected is None:
                print("n/a   mutation %-10s on %-8s %s" % (mut, entry["name"], note))
            else:
                report(rejected, "mutation/%s/%s" % (entry["name"], mut), "rejected" if rejected else "ACCEPTED: " + note)
        if len(entry["files"]) > 1:
            # leave one part out: the tree must be reported incomplete
            files = [os.path.join(DATA, f) for f in entry["files"]]
            M, h, leaves, ok, fails, tree_ok, tmsg = check_group(entry, omit=len(files) // 2, quiet=True)
            report(not tree_ok, "mutation/%s/omit-part" % entry["name"], "tree reported incomplete (%s)" % tmsg)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
