#!/usr/bin/env python3
"""Independent re-check of the computed data behind the paper, in exact arithmetic.

Python standard library only (fractions, itertools, json). Run:  python3 verify.py

Items checked (each prints PASS or FAIL; exit code 1 if any fails):
  1. TRI base certificates, p = 4..12 (data/tri_base_certificates.txt): the exact fooling
     certificates at level p-4 behind the least-support bound for parity of triangles.
  2. COMP fooling pair, n = 7, 8, 10, 11 (built here from the closed formula of the
     proof of the least-support theorem for components): level n-4 is fooled, level n-3 is not.
  3. The 15-gate symmetric circuit for parity-of-isolated-vertices on 5 vertices,
     checked on all 2^10 labelled graphs (data/circuit_n5.json).
  4. The 31-gate symmetric circuit for the same function on 6 vertices, checked on all
     2^15 labelled graphs, with exact integer weights (data/circuit_n6.json).
Further items (unless --quick skips them): the lower-bound certificates of the n = 5 and n = 6 exact values (see README).
"""
import itertools
import json
import os
import sys
from collections import defaultdict
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- graphs
def decode_graph6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits += [(v >> i) & 1 for i in (5, 4, 3, 2, 1, 0)]
    edges, k = set(), 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.add((i, j))
            k += 1
    return n, edges


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def triangles(n, adj):
    return sum(1 for a, b, c in itertools.combinations(range(n), 3)
               if b in adj[a] and c in adj[a] and c in adj[b])


def components(n, adj):
    seen, k = set(), 0
    for s in range(n):
        if s in seen:
            continue
        k += 1
        stack = [s]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            stack.extend(adj[v] - seen)
    return k


# ---------------------------------------------------------------- profiles
_canon_cache = {}


def canon(labels, nb):
    """Complete isomorphism invariant of a vertex-labelled graph on indices 0..c-1:
    colour refinement, then the least adjacency code over all orderings that respect
    the refined colour classes."""
    key = (labels, nb)
    if key in _canon_cache:
        return _canon_cache[key]
    c = len(labels)
    col = list(labels)
    while True:
        sig = [(col[i], tuple(sorted(col[j] for j in nb[i]))) for i in range(c)]
        rank = {s: r for r, s in enumerate(sorted(set(sig)))}
        new = [rank[s] for s in sig]
        if len(set(new)) == len(set(col)):
            col = new
            break
        col = new
    classes = defaultdict(list)
    for i in range(c):
        classes[col[i]].append(i)
    groups = [classes[k] for k in sorted(classes)]
    best = None
    for perm in itertools.product(*[itertools.permutations(g) for g in groups]):
        order = [v for g in perm for v in g]
        pos = {v: i for i, v in enumerate(order)}
        code = tuple(sorted((min(pos[a], pos[b]), max(pos[a], pos[b])) for a in range(c) for b in nb[a] if a < b))
        if best is None or code < best:
            best = code
    result = (tuple(sorted(col[v] for v in range(c))), tuple(labels[v] for v in sorted(range(c), key=lambda v: col[v])), best)
    _canon_cache[key] = result
    return result


def profile_counts(n, adj, c):
    """Number of c-subsets U of the vertices per profile type: G[U] with every vertex
    labelled by its degree in G, up to isomorphism."""
    deg = [len(a) for a in adj]
    cnt = defaultdict(int)
    for U in itertools.combinations(range(n), c):
        idx = {u: i for i, u in enumerate(U)}
        labels = tuple(deg[u] for u in U)
        nb = tuple(frozenset(idx[w] for w in adj[u] if w in idx) for u in U)
        cnt[canon(labels, nb)] += 1
    return cnt


def check_fooling(graphs_weights, stat_parity, n, c):
    """graphs_weights: list of (n, edges, Fraction weight). Returns (ok, message)."""
    mass = Fraction(0)
    edge_counts = set()
    acc = defaultdict(Fraction)
    for gn, edges, w in graphs_weights:
        if gn != n:
            return False, "wrong vertex count"
        adj = adjacency(gn, edges)
        if (stat_parity(gn, adj) % 2 == 1) != (w > 0):
            return False, "sign of a weight does not match the parity"
        edge_counts.add(len(edges))
        mass += w
        for k, v in profile_counts(gn, adj, c).items():
            acc[k] += w * v
    if mass != 0:
        return False, "weights do not sum to 0"
    if len(edge_counts) != 1:
        return False, "graphs lie in different slices"
    if any(v != 0 for v in acc.values()):
        return False, "profile sums are not all 0"
    return True, "%d graphs, slice m=%d, all %d profile sums are 0" % (len(graphs_weights), edge_counts.pop(), len(acc))


# ---------------------------------------------------------------- 1. TRI
def read_tri_certificates(path):
    certs, cur = [], None
    for line in open(path):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if parts[0] == "CERT":
            cur = {"p": int(parts[1]), "c": int(parts[2]), "m": int(parts[3]), "g": []}
            certs.append(cur)
        else:
            n, edges = decode_graph6(parts[0])
            cur["g"].append((n, edges, Fraction(parts[1])))
    return certs


def verify_tri(results):
    for cert in read_tri_certificates(os.path.join(HERE, "data", "tri_base_certificates.txt")):
        p, c = cert["p"], cert["c"]
        ok, msg = check_fooling(cert["g"], lambda n, adj: triangles(n, adj), p, c)
        ok = ok and c == p - 4 and all(len(e) == cert["m"] for _, e, _ in cert["g"])
        # level c+1 should not be killed (informative only; not part of the claim)
        results.append(("TRI base certificate p=%d level %d" % (p, c), ok, msg))


# ---------------------------------------------------------------- 2. COMP
def partitions(total, maxpart=None):
    maxpart = total if maxpart is None else maxpart
    if total == 0:
        yield ()
        return
    for k in range(min(total, maxpart), 0, -1):
        for rest in partitions(total - k, k):
            yield (k,) + rest


def comp_pair(n):
    """rho_n = sum over L>=1, 3 | n-L, partitions lam of (n-L)/3 of c_lam [P_L + C_{3 lam_1} + ...],
    c_lam = prod_j (-1/j)^{m_j} / m_j!  (P_L = path on L vertices, C_k = cycle on k vertices)."""
    out = []
    for L in range(1, n + 1):
        if (n - L) % 3:
            continue
        for lam in partitions((n - L) // 3):
            coeff = Fraction(1)
            for j in set(lam):
                m = lam.count(j)
                f = 1
                for t in range(2, m + 1):
                    f *= t
                coeff *= Fraction(-1, j) ** m / f
            edges, off = {(i, i + 1) for i in range(L - 1)}, L
            for part in lam:
                k = 3 * part
                edges |= {(off + i, off + (i + 1) % k) if off + i < off + (i + 1) % k else (off + (i + 1) % k, off + i)
                          for i in range(k)}
                off += k
            assert off == n
            out.append((n, edges, coeff))
    return out


def verify_comp(results):
    for n in (7, 8, 10, 11):
        pair = comp_pair(n)
        # normalise the positive part to mass 1 (the pair of the paper); a common factor changes nothing
        ok, msg = check_fooling(pair, lambda gn, adj: components(gn, adj), n, n - 4)
        killed_next, _ = check_fooling(pair, lambda gn, adj: components(gn, adj), n, n - 3)
        ok = ok and not killed_next and all(len(e) == n - 1 for _, e, _ in pair)
        results.append(("COMP fooling pair n=%d, level %d fooled, level %d not fooled" % (n, n - 4, n - 3), ok, msg))


# ---------------------------------------------------------------- 3, 4. circuits
def all_graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [pairs[i] for i in range(len(pairs)) if mask >> i & 1]


def isolated_parity(n, edges):
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    return sum(1 for d in deg if d == 0) % 2, deg


def verify_circuit5(results):
    spec = json.load(open(os.path.join(HERE, "data", "circuit_n5.json")))
    assert spec["n"] == 5
    n, bad = 5, 0
    for edges in all_graphs(n):
        target, deg = isolated_parity(n, edges)
        m, es = len(edges), set(edges)
        L = 0
        for v in range(n):
            L += 4 * (m - 4 * deg[v] >= 4)
        for u, v in itertools.combinations(range(n), 2):
            x = 1 if (u, v) in es else 0
            L += -2 * (4 * (deg[u] + deg[v]) - 5 * x - m >= 2)
        if (L >= -16) != bool(target):
            bad += 1
    results.append(("circuit n=5: 15 bottom gates compute parity-ISO_5 on all 1024 graphs", bad == 0, "%d mismatches" % bad))


def verify_circuit6(results):
    spec = json.load(open(os.path.join(HERE, "data", "circuit_n6.json")))
    n = 6
    (ka, kb, kc), tp, wp = spec["pair_gate"]["coeffs_a_b_c"], spec["pair_gate"]["threshold"], spec["pair_gate"]["top_weight"]
    (kx, ky), tb, wb = spec["bisection_gate"]["coeffs_x_y"], spec["bisection_gate"]["threshold"], spec["bisection_gate"]["top_weight"]
    wv, out = spec["vertex_gate"]["top_weight"], spec["output_threshold"]
    pairs = list(itertools.combinations(range(n), 2))
    bisections = [A for A in itertools.combinations(range(n), 3) if 0 in A]
    assert len(pairs) == spec["pair_gate"]["count"] and len(bisections) == spec["bisection_gate"]["count"] == 10
    bad, gates = 0, spec["pair_gate"]["count"] + 10 + spec["vertex_gate"]["count"]
    for edges in all_graphs(n):
        target, deg = isolated_parity(n, edges)
        m, es, L = len(edges), set(edges), 0
        for u, v in pairs:
            b = 1 if (u, v) in es else 0
            a = deg[u] + deg[v] - 2 * b
            c = m - a - b
            L += wp * (ka * a + kb * b + kc * c >= tp)
        for A in bisections:
            x = sum(1 for p, q in edges if (p in A) != (q in A))
            L += wb * (kx * x + ky * (m - x) >= tb)
        for v in range(n):
            L += wv * (m - 10 ** 6 * deg[v] >= 2)
        if (L >= out) != bool(target):
            bad += 1
    results.append(("circuit n=6: %d bottom gates compute parity-ISO_6 on all 32768 graphs" % gates, bad == 0, "%d mismatches" % bad))


# ---------------------------------------------------------------- 5, 6. lower-bound certificates
# Model (README, "Lower-bound certificates"): an S_n-symmetric weighted THR-of-THR circuit for the
# parity of isolated vertices.  A bottom gate orbit has a closed type (a partition of the pairs into
# blocks); an orbit sum is N_z(G) = sum_{q in z} cnt[G][q], z a halfspace dichotomy of the block-count
# grid; orbit-1 gates and the constant are relaxed to arbitrary functions of the edge count m ("layers").
# A fooling vector y >= 0 (integers on graph classes) with sum_G y_G s_G f(G) = 0 for every column f
# of the orbits and for every layer [m = k] shows that no such circuit exists (Farkas, easy direction).
import gzip
import time
from itertools import permutations, product

POP = [bin(i).count("1") for i in range(1 << 15)]


class Small(object):
    """Graphs on n labelled vertices: pairs, relabellings, the isomorphism classes, block-count tables."""

    def __init__(self, n):
        self.n = n
        self.pairs = list(itertools.combinations(range(n), 2))
        self.pid = {p: i for i, p in enumerate(self.pairs)}
        self.E = len(self.pairs)
        self.perms = list(permutations(range(n)))
        self.eps = [[self.pid[tuple(sorted((p[a], p[b])))] for (a, b) in self.pairs] for p in self.perms]
        self.nch = (self.E + 4) // 5
        self.tabs = []
        for ep in self.eps:
            t = []
            for k in range(self.nch):
                row = [0] * 32
                for v in range(32):
                    img = 0
                    for b in range(5):
                        e = 5 * k + b
                        if v >> b & 1 and e < self.E:
                            img |= 1 << ep[e]
                    row[v] = img
                t.append(row)
            self.tabs.append(t)
        gens = [self.perms.index(tuple([1, 0] + list(range(2, n)))), self.perms.index(tuple(list(range(1, n)) + [0]))]
        seen, self.rep_of = set(), {}
        for x in range(1 << self.E):
            if x in seen:
                continue
            orb, stack = {x}, [x]
            while stack:
                y = stack.pop()
                for g in gens:
                    z = self.img(g, y)
                    if z not in orb:
                        orb.add(z)
                        stack.append(z)
            r = min(orb)
            for y in orb:
                self.rep_of[y] = r
            seen |= orb
        self.reps = sorted(set(self.rep_of.values()))
        self.cid = {r: i for i, r in enumerate(self.reps)}
        self.m = [POP[r] for r in self.reps]
        self.s = []
        for r in self.reps:
            deg = [0] * n
            for e, (a, b) in enumerate(self.pairs):
                if r >> e & 1:
                    deg[a] += 1
                    deg[b] += 1
            self.s.append(1 if sum(1 for d in deg if d == 0) % 2 else -1)
        self.pg = [[self.img(p, r) for p in range(len(self.perms))] for r in self.reps]

    def img(self, p, x):
        t = self.tabs[p]
        out = 0
        for k in range(self.nch):
            out |= t[k][(x >> (5 * k)) & 31]
        return out

    def type_tables(self, labels):
        """Block-count table of a closed type: cnt[class][grid index] = #{pi : block counts of pi.G = q} / |K|."""
        E, nb = self.E, max(labels) + 1
        sizes = [labels.count(b) for b in range(nb)]
        bm = [sum(1 << e for e in range(E) if labels[e] == b) for b in range(nb)]
        K = [ep for ep in self.eps if all(labels[ep[e]] == labels[e] for e in range(E))]
        closed = True
        for b in range(nb):                       # the blocks must be the orbits of K on the pairs
            e0 = labels.index(b)
            if {ep[e0] for ep in K} != {e for e in range(E) if labels[e] == b}:
                closed = False
        grid = list(product(*[range(z + 1) for z in sizes]))
        gidx = {q: i for i, q in enumerate(grid)}
        cnt = []
        for pgs in self.pg:
            d = {}
            for x in pgs:
                q = gidx[tuple(POP[x & mb] for mb in bm)]
                d[q] = d.get(q, 0) + 1
            assert all(v % len(K) == 0 for v in d.values())
            cnt.append({q: v // len(K) for q, v in d.items()})
        return dict(sizes=sizes, grid=grid, cnt=cnt, H=len(K), index=len(self.perms) // len(K), closed=closed)

    def wvec(self, tab, y):
        """w(q) = sum_G y_G s_G cnt[G][q]  (y: dict class index -> int)."""
        w = {}
        for g, yv in y.items():
            sg = self.s[g] * yv
            for q, c in tab["cnt"][g].items():
                w[q] = w.get(q, 0) + sg * c
        return {q: v for q, v in w.items() if v}

    def layers_ok(self, y):
        tot = defaultdict(int)
        for g, yv in y.items():
            tot[self.m[g]] += self.s[g] * yv
        return all(v == 0 for v in tot.values())

    def vec(self, pairs):
        y = {}
        for r, w in pairs:
            assert isinstance(w, int) and w > 0 and r in self.cid
            y[self.cid[r]] = y.get(self.cid[r], 0) + w
        return y


class Dich(object):
    """The halfspace dichotomies {q : c.q >= t} of a grid, one per row (c..., t); columns up to complement,
    packed 16 bits per column into one big integer so that all l_z(y) = sum_{q in z} w(q) are computed at once."""

    def __init__(self, grid, rows):
        d = len(grid[0])
        masks = [0] * len(rows)
        for qi, q in enumerate(grid):
            if d == 2:
                q0, q1 = q
                f = [r[0] * q0 + r[1] * q1 >= r[2] for r in rows]
            elif d == 3:
                q0, q1, q2 = q
                f = [r[0] * q0 + r[1] * q1 + r[2] * q2 >= r[3] for r in rows]
            else:
                raise ValueError("grid dimension %d" % d)
            bit = 1 << qi
            masks = [mk | bit if b else mk for mk, b in zip(masks, f)]
        self.n_distinct = len(set(masks))
        full = (1 << len(grid)) - 1
        kept, seen = [], set()
        for mk in masks:
            c = min(mk, full ^ mk)
            if c not in seen:
                seen.add(c)
                kept.append(c)
        self.kept = kept
        Z = len(kept)
        self.Z = Z
        self.Iq = []
        for qi in range(len(grid)):
            ba = bytearray(2 * Z)
            ba[0::2] = bytes([(mk >> qi) & 1 for mk in kept])
            self.Iq.append(int.from_bytes(bytes(ba), "little"))
        self.ONES = int.from_bytes(b"\x01\x00" * Z, "little")
        self.OFF = (1 << 12) * self.ONES
        self.C = ((1 << 12) - 1) * self.ONES

    def signs(self, w):
        """(pos, neg, zero) bit sets, one bit per column: l_z(w) > 0, < 0, = 0."""
        assert sum(abs(v) for v in w.values()) < (1 << 11)
        plus = minus = 0
        for q, v in w.items():
            if v > 0:
                plus += v * self.Iq[q]
            else:
                minus += (-v) * self.Iq[q]
        packed = self.OFF + plus - minus
        pos = ((packed + self.C) >> 13) & self.ONES
        neg = ((packed >> 12) & self.ONES) ^ self.ONES
        return pos, neg, self.ONES ^ pos ^ neg


def read_rows(lines):
    return [tuple(int(x) for x in ln.split()) for ln in lines if ln.strip() and not ln.startswith("#")]


def multisets(costs, limit):
    """All multisets of the given type names with total cost <= limit, as dicts name -> count."""
    names = sorted(costs)
    out = []

    def rec(i, rem, cur):
        if i == len(names):
            out.append(dict(cur))
            return
        c = costs[names[i]]
        k = 0
        while k * c <= rem:
            cur2 = dict(cur)
            if k:
                cur2[names[i]] = k
            rec(i + 1, rem - k * c, cur2)
            k += 1
    rec(0, limit, {})
    return out


def perm_closure(gens, mul, ident):
    grp, stack = {ident}, [ident]
    while stack:
        a = stack.pop()
        for g in gens:
            b = mul[a][g]
            if b not in grp:
                grp.add(b)
                stack.append(b)
    return frozenset(grp)


def canon_labels(S, lab):
    best = None
    for ep in S.eps:
        new = [0] * S.E
        for e in range(S.E):
            new[ep[e]] = lab[e]
        mp = {}
        r = tuple(mp.setdefault(v, len(mp)) for v in new)
        if best is None or r < best:
            best = r
    return best


# ---- n = 5 : s_sym(parity of isolated vertices) >= 15
def verify_lower5(results):
    t0 = time.time()
    spec = json.load(open(os.path.join(HERE, "data", "lower_n5.json")))
    S = Small(5)
    ok_all, msgs = True, []
    # (a) the types: closed, orbit sizes, and the complete list of closed types of orbit size <= 14,
    #     re-derived from all 156 subgroups of S_5
    tabs, costs = {}, {}
    for t in spec["types"]:
        tab = S.type_tables(t["labels"])
        tabs[t["name"]] = tab
        costs[t["name"]] = t["orbit"]
        ok_all &= tab["closed"] and tab["index"] == t["orbit"] and tab["sizes"] == t["block_sizes"]
        for G in range(len(S.reps)):
            ok_all &= sum(tab["cnt"][G].values()) == len(S.perms) // tab["H"]
    perms = S.perms
    pidx = {p: i for i, p in enumerate(perms)}
    mul = [[pidx[tuple(a[b[i]] for i in range(5))] for b in perms] for a in perms]
    ident = pidx[tuple(range(5))]
    subs = set()
    for g in range(len(perms)):
        for h in range(g, len(perms)):
            subs.add(perm_closure((g, h), mul, ident))
    n_sub = len(subs)
    found = set()
    for K in subs:
        lab, nb = [-1] * S.E, 0
        for e0 in range(S.E):
            if lab[e0] < 0:
                for g in K:
                    lab[S.eps[g][e0]] = nb
                nb += 1
        Kp = sum(1 for ep in S.eps if all(lab[ep[e]] == lab[e] for e in range(S.E)))
        if Kp == len(K) and len(perms) // len(K) <= 14:
            found.add(canon_labels(S, lab))
    listed = {canon_labels(S, t["labels"]) for t in spec["types"]}
    ok_types = (n_sub == 156) and found == listed and len(listed) == 4
    results.append(("n=5 lower bound: the 4 closed types of orbit size <= 14 (constant 1, vertex 5, 1|3|6 10, 5|5 12; from all %d subgroups of S_5; 156 is the known count)" % n_sub,
                    ok_types and ok_all, "orbit sizes %s" % sorted(costs.values())))
    # (b) fooling vectors orthogonal to every grid point (so to every orbit-sum column of the types)
    one = S.vec(spec["orbit_one_vector"])
    ok1 = S.layers_ok(one) and sum(one.values()) > 0
    fools = []
    okg, desc = True, []
    for f in spec["grid_fooling"]:
        y = S.vec(f["vector"])
        good = S.layers_ok(y) and all(not S.wvec(tabs[T], y) for T in f["types"])
        okg &= good
        fools.append((set(f["types"]), y))
        desc.append("%s: support %d" % ("+".join(f["types"]), len(y)))
    results.append(("n=5 lower bound: orbit-1-only vector and %d grid-orthogonal fooling vectors (exact integers)" % len(fools),
                    ok1 and okg, "; ".join(desc)))
    # (c) type D (blocks 1|3|6): one certificate per halfspace dichotomy
    D = spec["type_D"]
    tabD = tabs["D"]
    rows = [tuple(r[:4]) for r in D["dichotomies_c_t_cert"]]
    dich = Dich(tabD["grid"], rows)
    certs = []
    for cv in D["certificates"]:
        y = S.vec(cv)
        certs.append((y, S.wvec(tabD, y), S.layers_ok(y)))
    okD = all(c[2] for c in certs) and dich.n_distinct == spec["sage_region_count_D"] == len(rows)
    bad = 0
    for r in D["dichotomies_c_t_cert"]:
        w = certs[r[4]][1]
        l = sum(v for q, v in w.items() if sum(a * b for a, b in zip(r[:3], tabD["grid"][q])) >= r[3])
        bad += (l != 0)
    okD &= bad == 0
    results.append(("n=5 lower bound: type 1|3|6, each of its %d halfspace dichotomies has a fooling certificate (%d distinct)" % (len(rows), len(certs)),
                    okD, "%d failures; distinct dichotomies %d = Sage region count %d (completeness of the list rests on Sage)" % (bad, dich.n_distinct, spec["sage_region_count_D"])))
    # (d) every multiset of orbits of total size <= 14 is refuted
    unref = []
    for ms in multisets({k: v for k, v in costs.items() if v > 1}, 14):
        if not ms:
            continue
        ts = set(ms)
        if any(ts <= fs for fs, _ in fools):
            continue
        if ms == {"D": 1}:
            continue
        unref.append(ms)
    results.append(("n=5 lower bound: every circuit with at most 14 bottom gates is refuted, so s_sym(parity-ISO_5) >= 15 (with the circuit above, = 15)",
                    ok1 and okg and okD and ok_types and ok_all and not unref,
                    "%d unrefuted shapes; %.0fs" % (len(unref), time.time() - t0)))


# ---- n = 6 : s_sym(parity of isolated vertices) >= 31
def check_shape(S, tabs, spec, key, dichs, results, t0):
    sh = spec["shapes"][key]
    A, B = sh["first"], sh["second"]
    pool = [S.vec(v) for v in spec["vertices"]]
    okv = all(S.layers_ok(y) for y in pool)
    dA, dB = dichs[A], dichs[B]
    # root: orthogonal to every grid point of the second type, so every second-type column is fooled
    okroot = True
    kill_any, pos_any, neg_any = 0, 0, 0
    for vi in sh["root"]:
        y = pool[vi]
        okroot &= not S.wvec(tabs[B], y)
        pos, neg, zero = dA.signs(S.wvec(tabs[A], y))
        kill_any |= zero
        pos_any |= pos
        neg_any |= neg
    killed = kill_any | (pos_any & neg_any)
    alive = dA.ONES ^ killed
    n_alive = bin(alive).count("1")
    covered = 0
    bad_nodes = 0
    cacheA = {}
    for node in sh["nodes"]:
        nz = dA.ONES
        for vi in node:
            if vi not in cacheA:
                cacheA[vi] = dA.signs(S.wvec(tabs[A], pool[vi]))[2]
            nz &= cacheA[vi]
        covered |= nz
        ap, an = dB.ONES, dB.ONES
        for vi in node:
            pos, neg, _ = dB.signs(S.wvec(tabs[B], pool[vi]))
            ap &= pos
            an &= neg
            if not ap and not an:
                break
        if ap or an:
            bad_nodes += 1
    unc = bin(alive & ~covered).count("1")
    ok = okv and okroot and bad_nodes == 0 and unc == 0
    results.append(("n=6 lower bound: no circuit with one %s orbit, one %s orbit and any number of orbit-1 gates" % (A, B),
                    ok, "%d of %d %s columns killed at the root, %d alive and each covered by one of %d nodes; every node kills all %d %s columns; %.0fs"
                    % (bin(killed).count("1"), dA.Z, A, n_alive, len(sh["nodes"]), dB.Z, B, time.time() - t0)))
    return ok


def verify_lower6(results):
    t0 = time.time()
    spec = json.load(open(os.path.join(HERE, "data", "lower_n6.json")))
    S = Small(6)
    tabs, costs = {}, {}
    ok_types = True
    for t in spec["types"]:
        tab = S.type_tables(t["labels"])
        tabs[t["name"]] = tab
        costs[t["name"]] = t["index"]
        ok_types &= tab["closed"] and tab["index"] == t["index"] and tab["sizes"] == t["block_sizes"]
        ok_types &= all(sum(tab["cnt"][G].values()) == len(S.perms) // tab["H"] for G in range(len(S.reps)))
    ok_types &= sorted(costs.values()) == [1, 6, 10, 15, 15, 20, 30] and len(S.reps) == 156
    results.append(("n=6 lower bound: 156 graph classes; the 7 closed types of index <= 30 are closed with the stated indices (the list itself is GAP's)",
                    ok_types, "indices %s; completeness of the list rests on GAP (data/lower_n6_types_gap.txt)" % sorted(costs.values())))
    # dichotomy lists
    with gzip.open(os.path.join(HERE, "data", "lower_n6_dichotomies_P.txt.gz"), "rt") as fh:
        rowsP = read_rows(fh)
    rows = {"B": [tuple(r) for r in spec["dichotomies"]["B"]], "M": [tuple(r) for r in spec["dichotomies"]["M"]], "P": rowsP}
    dichs, okd, desc = {}, True, []
    for T in "BMP":
        dichs[T] = Dich(tabs[T]["grid"], rows[T])
        want = spec["sage_region_counts"][T]
        okd &= dichs[T].n_distinct == want == len(rows[T])
        desc.append("%s %d" % (T, dichs[T].n_distinct))
    results.append(("n=6 lower bound: every listed (c,t) re-evaluated with >=; distinct halfspace dichotomies of the grids B, M, P",
                    okd, "%s = Sage region counts (completeness of the lists rests on Sage); %.0fs" % (", ".join(desc), time.time() - t0)))
    # two maximal fooled families
    fams, okf, desc = [], True, []
    for f in spec["fooling_families"]:
        y = S.vec(f["vector"])
        good = S.layers_ok(y) and all(not S.wvec(tabs[T], y) for T in f["types"])
        okf &= good
        fams.append(set(f["types"]))
        desc.append("{%s} support %d" % (",".join(f["types"]), len(y)))
    results.append(("n=6 lower bound: exact integer fooling vectors for the two maximal families", okf, "; ".join(desc)))
    # case analysis
    nontriv = {k: v for k, v in costs.items() if v > 1}
    left = []
    for ms in multisets(nontriv, 30):
        if not any(set(ms) <= fs for fs in fams):
            left.append(ms)
    shapes_ok = sorted(sorted(m.items()) for m in left) == [[("B", 1), ("P", 1)], [("M", 1), ("P", 1)]]
    results.append(("n=6 lower bound: of all multisets of non-trivial orbits of total index <= 30, exactly B+P and M+P are not inside a fooled family",
                    okf and shapes_ok, "left over: %s" % "; ".join("+".join(k for k, c in sorted(m.items())) for m in left)))
    ok_shapes = True
    for key in ("B+P", "M+P"):
        ok_shapes &= check_shape(S, tabs, spec, key, dichs, results, time.time())
    results.append(("n=6 lower bound: every circuit with at most 30 bottom gates is refuted, so s_sym(parity-ISO_6) >= 31 (with the circuit above, = 31)",
                    ok_types and okd and okf and shapes_ok and ok_shapes, "total %.0fs" % (time.time() - t0)))


def main():
    results = []
    steps = [verify_tri, verify_comp, verify_circuit5, verify_circuit6, verify_lower5]
    if "--quick" not in sys.argv:
        steps.append(verify_lower6)
    for step in steps:
        step(results)
    failed = 0
    for name, ok, msg in results:
        print("%s  %s  [%s]" % ("PASS" if ok else "FAIL", name, msg))
        failed += not ok
    print("%d of %d items PASS" % (len(results) - failed, len(results)))
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
