#!/usr/bin/env python3
"""Exact check of the n = 11 relaxation certificates of the accompanying note (Proposition on
s_sym(parity of isolated vertices) >= 1,419 at n = 11): the two-orbit relaxation on the slice with
9 edges (967 rays) and the all-free relaxation on the slice with 8 edges (one ray).

STATEMENT.  n = 11 vertices, k = 5.  For a graph G on n vertices with m edges and a 5-set U let
tau_G(U) = (edges inside U, edges between U and its complement, edges inside the complement), a point of
Delta_m = {tau in Z>=0^3 : sum tau = m}; L_5(G) counts the 5-sets of each triple.  A *gate type* is given by
generators of a subgroup K of S_11; the orbits of K on the 55 pairs of vertices color the pairs, and the
*gates of the type* are the distinct images of this coloring under S_11 (their number is the index [S_11:K],
which the file states and the checker recounts).  A gate sees the vector of the numbers of edges of a graph G in
each of its colors (its profile).  For a graph G, a pool and a profile vector p let N(G; pool, p) be the number
of gates of the pool whose profile on G equals p.
A ray is a set of pairwise non-isomorphic graphs (graph6), all with n vertices and m edges, with positive
integer weights y(G); its signed form is rho(G) = +y(G) if the number I(G) of isolated vertices of G is odd and
-y(G) if I(G) is even.  A ray must satisfy
  (1) every graph has n vertices and m edges, graphs pairwise non-isomorphic, weights positive integers;
  (2) sum_G rho(G) = 0;
  (3) for every pool of the file and every profile vector p:  sum_G rho(G) N(G; pool, p) = 0.
For the file with two real orbits (name "R2x") the check also covers the caps: a cap of the point set
P = Delta_m is {tau in P : u.tau >= theta}; the caps are enumerated exactly (one integer direction strictly
inside each arc between consecutive critical directions, every prefix of the sorted points, the empty set and P).
A ray rho *covers* a cap S when sum_{tau in S} L_5(rho)(tau) <= 0, where L_5(rho) = sum_G rho(G) L_5(G); it
covers a PAIR of caps (S_1, S_2) when it covers both.  Claim: P = Delta_9 has 1,880 caps and every one of the
1,880 * 1,881 / 2 = 1,768,140 unordered pairs of caps (repetition allowed) is covered by one of the 967 rays.
By the lemmas of the note, the existence of these rays shows that no circuit with two real 5|6 gate orbits and
gates of the pool types only computes the parity of the number of isolated vertices on the slice
(taken on trust here).  For the file with no real orbit (name "all-free") the claim is that the single ray
satisfies (1)-(3).

RE-DERIVED HERE: graph6 decoding, edge counts, isolated vertices, pairwise non-isomorphism, the pair orbits of
each pool group from its generators, the orbit of its coloring under S_11 (and its length against the stated
index), all profile counts, the sums (1)-(3), L_5 of every graph (all 5-sets), the cap enumeration and every
covering sum.  Python integers only (no floating point).  The graph code (graph6, isomorphism test, L_k, cap
directions) is that of check_rays.py in the same folder, which must be next to this file.
TAKEN ON TRUST: the lemmas of the note that turn a covering family of rays into a statement about circuits,
and Python itself.  That the listed pool groups are the stabilizers of the note's types of the given index is
checked by isolated_vertices/check_types.py, not here.

USAGE   python3 check_relax.py [--data DIR] [--only R2x|free]
"""
import sys, os, json, time
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_rays as CR  # noqa: E402

PASSED = True


def report(ok, name, msg):
    global PASSED
    if not ok:
        PASSED = False
    print(("PASS " if ok else "FAIL ") + name + ": " + msg)
    sys.stdout.flush()


# ------------------------------------------------------------ pools

def pair_list(n):
    return [(i, j) for j in range(1, n) for i in range(j)]


def pool_colorings(n, pool, limit):
    """(orbit of colorings, pair-orbit sizes).  A coloring is a tuple of length C(n,2) of colors."""
    pairs = pair_list(n)
    pidx = {p: t for t, p in enumerate(pairs)}
    parent = list(range(len(pairs)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for g in pool['gens']:
        if sorted(g) != list(range(n)):
            raise ValueError('generator is not a permutation')
        for t, (i, j) in enumerate(pairs):
            a, b = g[i], g[j]
            u = pidx[(a, b) if a < b else (b, a)]
            ru, rt = find(u), find(t)
            if ru != rt:
                parent[max(ru, rt)] = min(ru, rt)
    roots = sorted(set(find(t) for t in range(len(pairs))))
    col = {r: c for c, r in enumerate(roots)}
    c0 = tuple(col[find(t)] for t in range(len(pairs)))
    sizes = sorted(c0.count(c) for c in range(len(roots)))
    # orbit of c0 under S_n: coloring c, permutation s: (s c)(pair {s i, s j}) = c(pair {i, j})
    gens = []
    for a in range(n - 1):
        s = list(range(n))
        s[a], s[a + 1] = a + 1, a
        gens.append([pidx[(min(s[i], s[j]), max(s[i], s[j]))] for (i, j) in pairs])
    seen = {c0}
    frontier = [c0]
    while frontier and len(seen) <= limit:
        nxt = []
        for c in frontier:
            for img in gens:
                d = [0] * len(c)
                for t in range(len(c)):
                    d[img[t]] = c[t]
                d = tuple(d)
                if d not in seen:
                    seen.add(d)
                    nxt.append(d)
        frontier = nxt
    return sorted(seen), sizes, len(roots)


class PoolSet(object):
    def __init__(self, n, pools):
        self.n = n
        self.pairs = pair_list(n)
        self.pidx = {p: t for t, p in enumerate(self.pairs)}
        self.pools = []
        self.ok = True
        for pool in pools:
            orb, sizes, ncol = pool_colorings(n, pool, pool['index'])
            ok = (len(orb) == pool['index'])
            report(ok, 'pool ' + pool['name'], 'pair orbits of sizes %s, %d colors, S_%d-orbit of its coloring has %s '
                   'gates (the file says index %d)' % (sizes, ncol, n, ('%d' % len(orb)) if ok else 'more or fewer than the stated',
                                                       pool['index']))
            self.pools.append((pool['name'], orb, ncol))
            self.ok = getattr(self, 'ok', True) and ok
        self._cache = {}

    def counts(self, gi):
        """dict {(pool name, profile vector): number of gates} for graph info gi (cached)."""
        r = self._cache.get(gi.g6)
        if r is None:
            eidx = [self.pidx[e] for e in gi.edges]
            r = defaultdict(int)
            for name, orb, ncol in self.pools:
                for c in orb:
                    v = [0] * ncol
                    for t in eidx:
                        v[c[t]] += 1
                    r[(name, tuple(v))] += 1
            self._cache[gi.g6] = r
        return r


# ------------------------------------------------------------ rays

def check_ray(n, m, k, ray, ps):
    """(ok, message, L_k(rho) as dict or None).  Checks (1), (2), (3)."""
    ys = ray['y']
    infos = []
    for g6, w in ys.items():
        try:
            gi = CR.graph_info(g6, k)
        except ValueError as e:
            return False, '(1) graph %s: %s' % (g6, e), None
        if gi.n != n or len(gi.edges) != m:
            return False, '(1) graph %s has n = %d, m = %d (expected %d, %d)' % (g6, gi.n, len(gi.edges), n, m), None
        if isinstance(w, bool) or not isinstance(w, int) or w <= 0:
            return False, '(1) weight of %s is not a positive integer: %r' % (g6, w), None
        infos.append((gi, w))
    buckets = defaultdict(list)
    for i, (gi, w) in enumerate(infos):
        buckets[CR.invariant(gi.n, gi.edges)].append(i)
    for idxs in buckets.values():
        for a in range(len(idxs)):
            for b in range(a + 1, len(idxs)):
                ga, gb = infos[idxs[a]][0], infos[idxs[b]][0]
                if CR.isomorphic(ga.n, ga.edges, gb.n, gb.edges):
                    return False, '(1) graphs %s and %s are isomorphic' % (ga.g6, gb.g6), None
    rho = [(1 if gi.I % 2 == 1 else -1) * w for gi, w in infos]
    if sum(rho) != 0:
        return False, '(2) sum of rho is %d, not 0' % sum(rho), None
    tot = defaultdict(int)
    for (gi, w), r in zip(infos, rho):
        for key, cnt in ps.counts(gi).items():
            tot[key] += r * cnt
    bad = [key for key, v in tot.items() if v != 0]
    if bad:
        return False, '(3) %d of %d (pool, profile) sums are nonzero, e.g. pool %s' % (len(bad), len(tot), bad[0][0]), None
    L = defaultdict(int)
    for (gi, w), r in zip(infos, rho):
        for key, cnt in CR.graph_L(gi, k).items():
            L[key] += r * cnt
    return True, '%d graphs, sum rho = 0, all %d (pool, profile) sums vanish' % (len(infos), len(tot)), dict(L)


def run_file(path, label, only_caps):
    d = json.load(open(path))
    n, m, k = d['n'], d['m'], d['k']
    ps = PoolSet(n, d['pools'])
    if not ps.ok:
        report(False, label, 'a pool does not have the stated index; the rays are not checked')
        return
    Ls = []
    t0 = time.time()
    allok = True
    for ray in d['rays']:
        ok, msg, L = check_ray(n, m, k, ray, ps)
        if not ok:
            report(False, '%s/ray%d' % (label, ray['id']), msg)
            allok = False
        Ls.append(L)
    if allok:
        sizes = [len(r['y']) for r in d['rays']]
        report(True, label + '/rays', '%d rays satisfy (1)-(3); graphs per ray: least %d, greatest %d, mean %.1f '
               '(%.0f s)' % (len(sizes), min(sizes), max(sizes), sum(sizes) / float(len(sizes)), time.time() - t0))
    if not only_caps:
        return
    # caps of Delta_m and pair coverage
    points = CR.tri_points(m)
    N = len(points)
    dirs = CR.directions_from_diffs(CR.diffs_bruteforce(points))
    caps = sorted(CR.cap_family(points, dirs))
    nc = len(caps)
    report(nc == 1880, label + '/caps', 'P = Delta_%d has %d points, %d distinct caps (the note says 1,880)' % (m, N, nc))
    capidx = [CR.mask_indices(c) for c in caps]
    nr = len(Ls)
    vals = [CR.values_on(points, L, m) if L is not None else None for L in Ls]
    cov = [0] * nc          # cov[i]: bitmask of the rays that cover cap i
    for r, V in enumerate(vals):
        if V is None:
            continue
        bit = 1 << r
        for i, idxs in enumerate(capidx):
            if sum(V[j] for j in idxs) <= 0:
                cov[i] |= bit
    nocover = sum(1 for c in cov if c == 0)
    unc = 0
    first = None
    for i in range(nc):
        ci = cov[i]
        for j in range(i, nc):
            if not (ci & cov[j]):
                unc += 1
                if first is None:
                    first = (i, j)
    total = nc * (nc + 1) // 2
    report(unc == 0, label + '/pairs', '%d of %d unordered pairs of caps (repetition allowed; %d caps are covered by '
           'no ray) are covered by no single ray%s' % (unc, total, nocover,
                                                      '' if first is None else '; first: caps %d and %d' % first))
    # which rays are ever needed: greedy count of rays that are the first covering ray of some pair
    firstray = set()
    for i in range(nc):
        ci = cov[i]
        for j in range(i, nc):
            x = ci & cov[j]
            if x:
                firstray.add((x & -x).bit_length() - 1)
    report(True, label + '/usage', '%d of the %d rays are the lowest-numbered covering ray of at least one pair of caps'
           % (len(firstray), nr))


def main(argv):
    data = os.path.join(HERE, '..', 'data', 'isolated_vertices', 'relax')
    only = None
    i = 1
    while i < len(argv):
        if argv[i] == '--data':
            data = argv[i + 1]
            i += 2
        elif argv[i] == '--only':
            only = argv[i + 1]
            i += 2
        else:
            print(__doc__)
            return 2
    if only in (None, 'free'):
        run_file(os.path.join(data, 'relax_n11_free_m8.json'), 'n11-free', False)
    if only in (None, 'R2x'):
        run_file(os.path.join(data, 'relax_n11_R2x_m9.json'), 'n11-R2x', True)
    print('ALL PASS' if PASSED else 'FAILED')
    return 0 if PASSED else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
