#!/usr/bin/env python3
"""Exact check of the nine signed measures sigma9, sigma10, sigma11, eta11, eta13,
zeta12, zeta13, zeta14, zeta15 of the accompanying note.

STATEMENT CHECKED (for each measure rho, on n-vertex graphs with m edges)
  (a) the listed graphs are valid graph6 strings on n vertices with m edges, pairwise
      non-isomorphic, and the number of graphs equals the claimed N;
  (b) every weight is a positive rational; the sign of a graph is +1 if its number I(G) of
      isolated vertices is odd and -1 if it is even; rho(G) = sign * weight; the positive part
      and the negative part each have total mass exactly 1;
  (c) fooling pair at level c: for every c' <= c and every profile P of a c'-set, the sum over
      graphs G of rho(G) * p_{c'}(G)[P] is 0.  The profile of a c'-set U in G is the isomorphism
      type of G[U] with each vertex labeled by its degree in the whole graph G, and p_{c'}(G)
      counts the c'-subsets U of each profile;
  (d) zero at level q: for a q-set U let tau_G(U) = (edges inside U, edges between U and its
      complement, edges inside the complement) and let L_q(G) count the q-sets U for each
      triple.  The checker verifies that sum_G rho(G) L_q(G) = 0 as a vector for every level q
      in the claimed set Z, and prints the full set of levels q in 0..n at which rho is zero.

DATA FORMAT
  data/isolated_vertices/measures/CLAIMS.json: a list of objects {name, n, m, N, c, Z}.
  data/isolated_vertices/measures/<name>.json: {"name", "n", "m", "graphs": [["graph6", "p/q"], ...]}.
  The sign and I(G) are recomputed here and are not stored.

RE-DERIVED HERE (own code, standard library, exact integers and fractions.Fraction only)
  graph6 decoding, edge count, isolated vertices, isomorphism (color refinement plus exact
  backtracking), all subset counts for L_q (all 2^n subsets for every graph), all profiles for
  c' <= c (canonical form by trying every ordering of the c' vertices), the mass of each part.
TAKEN ON TRUST: nothing beyond the data files and Python itself.

USAGE
  python3 check_measures.py                    check all nine measures
  python3 check_measures.py --only eta13 ...   check the named measures only
  python3 check_measures.py --data DIR         read CLAIMS.json and the measure files from DIR
  python3 check_measures.py --claims FILE      read the claims from FILE instead
RUNTIME on the development machine: about 1 to 2 minutes for all nine (CPython 3.9+).
"""
import sys
import os
import json
import itertools
import time
from fractions import Fraction
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_DATA = os.path.join(HERE, "..", "data", "isolated_vertices", "measures")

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
    # prefer vertices adjacent to already placed ones: simple static order is enough here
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


# ---------------------------------------------------------------- counting

def level_counts(n, edges, pc):
    """Return {(q, inside, across): count} over all 2^n subsets U of the vertices (q = |U|),
    where inside = edges inside U, across = edges between U and its complement."""
    adj = adjacency(n, edges)
    deg = [bin(a).count("1") for a in adj]
    size = 1 << n
    ins = [0] * size
    dsum = [0] * size
    out = defaultdict(int)
    out[(0, 0, 0)] = 1
    for U in range(1, size):
        low = U & -U
        v = low.bit_length() - 1
        rest = U ^ low
        i = ins[rest] + pc[adj[v] & rest]
        ins[U] = i
        d = dsum[rest] + deg[v]
        dsum[U] = d
        out[(pc[U], i, d - 2 * i)] += 1
    return out


def profile_counts(n, edges, c):
    """Return {profile: count} over all c-subsets U.  The profile is the canonical form (least
    over all orderings of U) of the pair (degrees in G in that order, adjacency bits in G[U])."""
    adj = adjacency(n, edges)
    deg = [bin(a).count("1") for a in adj]
    out = defaultdict(int)
    perms = list(itertools.permutations(range(c)))
    pairs = [(i, j) for i in range(c) for j in range(i + 1, c)]
    for U in itertools.combinations(range(n), c):
        best = None
        for p in perms:
            w = [U[p[i]] for i in range(c)]
            key = (tuple(deg[x] for x in w),
                   tuple((adj[w[i]] >> w[j]) & 1 for i, j in pairs))
            if best is None or key < best:
                best = key
        out[best] += 1
    return out


def popcount_table(n):
    pc = [0] * (1 << n)
    for i in range(1, 1 << n):
        pc[i] = pc[i >> 1] + (i & 1)
    return pc


# ---------------------------------------------------------------- one measure

def analyze(items, L, P, n, cmax):
    """items: list of (index, signed Fraction).  Returns (zero levels list, nonzero profile
    levels list) where a level c' is listed in the second list if some coordinate of
    sum rho p_{c'} is nonzero."""
    Lsum = defaultdict(Fraction)
    for idx, w in items:
        for key, cnt in L[idx].items():
            Lsum[key] += w * cnt
    nonzero_levels = set(k[0] for k, v in Lsum.items() if v != 0)
    zero_levels = [q for q in range(n + 1) if q not in nonzero_levels]
    Psum = defaultdict(Fraction)
    for idx, w in items:
        for key, cnt in P[idx].items():
            Psum[key] += w * cnt
    bad_profile = sorted(set(k[0] for k, v in Psum.items() if v != 0))
    return zero_levels, bad_profile


def load_measure(path):
    with open(path) as fh:
        return json.load(fh)


def prepare(d):
    """Parse a measure file.  Returns (problems, graphs) with graphs = [(g6, n, edges, I, w)]."""
    problems = []
    graphs = []
    for row in d["graphs"]:
        g6, w = row
        try:
            n, edges = g6decode(g6)
        except ValueError as e:
            problems.append("%s: %s" % (g6, e))
            continue
        try:
            wf = Fraction(w)
        except (ValueError, ZeroDivisionError):
            problems.append("%s: unreadable weight %r" % (g6, w))
            continue
        deg = [0] * n
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        I = sum(1 for x in deg if x == 0)
        graphs.append((g6, n, edges, I, wf))
    return problems, graphs


def check_measure(claim, d):
    name, n, m, N, c, Z = (claim["name"], claim["n"], claim["m"], claim["N"], claim["c"],
                           sorted(claim["Z"]))
    t0 = time.time()
    problems, graphs = prepare(d)
    if problems:
        report(False, name + "/format", "; ".join(problems[:3]))
        return
    if d.get("n") != n or d.get("m") != m:
        report(False, name + "/format", "file says n=%r m=%r, claim says n=%d m=%d"
               % (d.get("n"), d.get("m"), n, m))
        return
    # (a) shape
    wrong = [g[0] for g in graphs if g[1] != n or len(g[2]) != m]
    report(not wrong and len(graphs) == N, name + "/shape",
           "%d graphs (claimed %d), all with n=%d vertices and m=%d edges" % (len(graphs), N, n, m)
           if not wrong and len(graphs) == N else
           "count %d (claimed %d); graphs with wrong n or m: %s" % (len(graphs), N, wrong[:3]))
    # pairwise non-isomorphic
    buckets = defaultdict(list)
    for i, g in enumerate(graphs):
        buckets[invariant(g[1], g[2])].append(i)
    clash = None
    npairs = 0
    for idxs in buckets.values():
        for a in range(len(idxs)):
            for b in range(a + 1, len(idxs)):
                npairs += 1
                i, j = idxs[a], idxs[b]
                if isomorphic(graphs[i][1], graphs[i][2], graphs[j][1], graphs[j][2]):
                    clash = (graphs[i][0], graphs[j][0])
    report(clash is None, name + "/noniso",
           "pairwise non-isomorphic (%d invariant classes, %d same-invariant pairs tested exactly)"
           % (len(buckets), npairs) if clash is None else "isomorphic pair %s %s" % clash)
    # (b) signs and masses
    nonpos = [g[0] for g in graphs if g[4] <= 0]
    mass = {1: Fraction(0), 0: Fraction(0)}
    for g in graphs:
        mass[g[3] % 2] += g[4]
    odd = sum(1 for g in graphs if g[3] % 2 == 1)
    report(not nonpos and mass[1] == 1 and mass[0] == 1, name + "/mass",
           "all weights positive; positive part (I odd, %d graphs) mass %s, negative part (I even, "
           "%d graphs) mass %s; I ranges over %s"
           % (odd, mass[1], len(graphs) - odd, mass[0], sorted(set(g[3] for g in graphs)))
           if not nonpos and mass[1] == 1 and mass[0] == 1 else
           "nonpositive weights %s; masses odd %s even %s" % (nonpos[:3], mass[1], mass[0]))
    # (c), (d) counting
    pc = popcount_table(n)
    L = [level_counts(g[1], g[2], pc) for g in graphs]
    P = [defaultdict(int) for _ in graphs]
    for cc in range(c + 1):
        for i, g in enumerate(graphs):
            for key, cnt in profile_counts(g[1], g[2], cc).items():
                P[i][(cc,) + key] = cnt
    items = [(i, (1 if g[3] % 2 == 1 else -1) * g[4]) for i, g in enumerate(graphs)]
    zero_levels, bad_profile = analyze(items, L, P, n, c)
    report(not bad_profile, name + "/fooling",
           "fooling pair at level %d: sum rho(G) p_c'(G) = 0 for every profile, every c' in 0..%d"
           % (c, c) if not bad_profile else
           "profile sums nonzero at c' = %s" % bad_profile)
    missing = [q for q in Z if q not in zero_levels]
    report(not missing, name + "/zero-levels",
           "zero at every claimed level %s; full set of levels in 0..%d at which the measure is "
           "zero: %s" % (Z, n, zero_levels) if not missing else
           "claimed zero levels %s are not zero (full zero set %s)" % (missing, zero_levels))
    print("     %s: %.1f s" % (name, time.time() - t0))
    sys.stdout.flush()


def main(argv):
    data = DEFAULT_DATA
    claims_path = None
    only = []
    args = argv[1:]
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--data":
            data = args[i + 1]
            i += 1
        elif a == "--claims":
            claims_path = args[i + 1]
            i += 1
        elif a == "--only":
            i += 1
            while i < len(args) and not args[i].startswith("--"):
                only.append(args[i])
                i += 1
            continue
        else:
            print("unknown argument", a)
            return 2
        i += 1
    if claims_path is None:
        claims_path = os.path.join(data, "CLAIMS.json")
    with open(claims_path) as fh:
        claims = json.load(fh)
    for claim in claims:
        if only and claim["name"] not in only:
            continue
        path = os.path.join(data, claim["name"] + ".json")
        try:
            d = load_measure(path)
        except (OSError, ValueError) as e:
            report(False, claim["name"] + "/file", "cannot read %s: %s" % (path, e))
            continue
        check_measure(claim, d)
    print("ALL PASS" if PASSED else "FAILED")
    return 0 if PASSED else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
