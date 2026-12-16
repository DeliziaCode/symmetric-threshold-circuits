#!/usr/bin/env python3
"""Exact check of the n = 15 lift of the accompanying note (Proposition "the computations", part (b); Appendix
"Computations for the two-middle-orbit bound", part (b)): for every halfspace of R^3 some base slice
m0 in {6,7,8,9} has a ray of R^+(9,{m0}) whose lift (kernel t = 3) covers the trace of the halfspace on the slice m0 + 3.

DEFINITIONS (n0 = 9, k0 = 4, t = 3).  For a graph G on 9 vertices with m0 edges and a 4-set U let
tau_G(U) = (edges inside U, edges between U and V\\U, edges inside V\\U), a point of Delta_{m0}; L_4(G) counts the 4-sets
of each triple.  P_{m0} is the set of all triples that occur (over ALL isomorphism classes of 9-vertex graphs with m0
edges).  V_3 = Delta_3 and the vector q_3 on V_3 is q_3(i,j,l) = (-1)^3 3!/(i! j! l!) (-2)^j.  The Minkowski set is
M = P_{m0} + V_3, a subset of Delta_{m0+3}.  A cap of M is a set {tau in M : u.tau >= theta} for a direction u in the plane
(coordinates (tau_1, tau_2)); the caps are enumerated exactly (one integer direction strictly inside each arc between
consecutive critical directions, every prefix of the sorted points, the empty set and M).
A ray of R^+(9,{m0}) is a set of pairwise non-isomorphic 9-vertex graphs with m0 edges with positive integer weights y(G);
rho(G) = +y(G) if the number of isolated vertices of G is odd and -y(G) if even; it satisfies (2) sum rho = 0 and
(3) for every profile of a 3-set (the isomorphism type of G[T] with every vertex labeled by its degree in G)
sum_G rho(G) #{T : |T| = 3, profile(T) = tau} = 0.  Its image is lambda(p) = sum_G rho(G) L_4(G)(p) on P_{m0}.
THE LIFT OF A RAY covers the cap S of M when sum_{tau in S} (lambda * q_3)(tau) <= 0, with (lambda * q_3)(tau) =
sum_{p + v = tau} lambda(p) q_3(v).
THE STATEMENT checked in four parts:
  A. for each m0 the file lists every isomorphism class of 9-vertex graphs with m0 edges (the numbers are the known 63,
     148, 345, 771; the classes are pairwise non-isomorphic) and its rays satisfy (1)-(3);
  B. the caps of M are enumerated and those covered by no ray of the slice (the "uncovered" caps) are counted;
  C. a halfspace {alpha.x >= theta} of R^3 acts on slice m0 + 3 as a cap of M with direction u = (alpha_1 - alpha_3,
     alpha_2 - alpha_3) common to all slices and threshold theta - alpha_3 (m0 + 3), affine in the slice total.  For every
     choice of one uncovered cap on each of the four slices the file gives exact Farkas multipliers showing that the system
        u.(x, y) + g (m0 + 3) - th >= 1  on the points in the cap,  <= -1 on the other points of M,
     in the unknowns (u_1, u_2, g, th) has no solution; tuples whose caps have no common generic direction are not listed
     and are excluded by the checker itself (every cap that occurs at some direction occurs at a generic one);
  D. consequently every halfspace of R^3 has, on some slice, a trace covered by a ray.
TAKEN ON TRUST: the lifting lemma of the note (a ray whose lift covers the trace gives a ray of R^+(15, {m0 + 3}) covering the
halfspace) and the reduction theorem that uses the covers; Python itself.  How the rays and multipliers were found does
not matter here.  RE-DERIVED HERE: graph6, non-isomorphism, L_4 and 3-set profiles of every graph, the points P, the sets M,
all caps, all covering sums, the common-direction test, and every Farkas identity (exact integers).

USAGE   python3 check_lift15.py [--data FILE]
"""
import sys, os, json, time, itertools, operator
from math import factorial
from collections import defaultdict
from itertools import accumulate

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_rays as CR  # noqa: E402

PASSED = True
KNOWN = {6: 63, 7: 148, 8: 345, 9: 771}   # numbers of 9-vertex graphs with m0 edges up to isomorphism


def report(ok, name, msg):
    global PASSED
    if not ok:
        PASSED = False
    print(("PASS " if ok else "FAIL ") + name + ": " + msg)
    sys.stdout.flush()


def q_vec(t):
    out = {}
    for i in range(t + 1):
        for j in range(t + 1 - i):
            l = t - i - j
            out[(i, j, l)] = (-1) ** t * factorial(t) // (factorial(i) * factorial(j) * factorial(l)) * (-2) ** j
    return out


def analyse_slice(sl, n0, k0, t, label):
    """Returns dict with M (sorted list of 2-D points), T, uncovered (list of cap bitmasks), caps count, or None."""
    m0 = sl['m0']
    infos = []
    for g6 in sl['classes']:
        gi = CR.graph_info(g6, k0)
        if gi.n != n0 or len(gi.edges) != m0:
            report(False, label + '/classes', 'graph %s has n = %d, m = %d' % (g6, gi.n, len(gi.edges)))
            return None
        infos.append(gi)
    inv = defaultdict(list)
    for i, gi in enumerate(infos):
        inv[CR.invariant(gi.n, gi.edges)].append(i)
    for idxs in inv.values():
        for a in range(len(idxs)):
            for b in range(a + 1, len(idxs)):
                if CR.isomorphic(infos[idxs[a]].n, infos[idxs[a]].edges, infos[idxs[b]].n, infos[idxs[b]].edges):
                    report(False, label + '/classes', 'graphs %s and %s are isomorphic' % (infos[idxs[a]].g6, infos[idxs[b]].g6))
                    return None
    ok = (len(infos) == KNOWN[m0])
    report(ok, label + '/classes', '%d pairwise non-isomorphic 9-vertex graphs with %d edges (known number: %d)'
           % (len(infos), m0, KNOWN[m0]))
    P = set()
    for gi in infos:
        P.update(CR.graph_L(gi, k0).keys())
    q = q_vec(t)
    M = sorted(set((p[0] + v[0], p[1] + v[1]) for p in P for v in q))
    Tm = m0 + t
    Midx = {pt: i for i, pt in enumerate(M)}
    # rays
    mus = []
    allok = True
    for ray in sl['rays']:
        okr, msg, L = CR.check_ray('m0=%d ray %d' % (m0, ray['id']), n0, m0, ray, k0)
        if not okr:
            report(False, label + '/ray%d' % ray['id'], msg)
            allok = False
            continue
        mu = [0] * len(M)
        for p, lam in L.items():
            if lam == 0:
                continue
            for v, qv in q.items():
                mu[Midx[(p[0] + v[0], p[1] + v[1])]] += lam * qv
        mus.append(mu)
    if allok:
        report(True, label + '/rays', '%d rays of R^+(9,{%d}) satisfy (1)-(3)' % (len(sl['rays']), m0))
    # caps
    dirs = CR.directions_from_diffs(CR.diffs_bruteforce(M))
    caps = sorted(CR.cap_family(M, dirs))
    unc = []
    for c in caps:
        idxs = CR.mask_indices(c)
        if not any(sum(mu[i] for i in idxs) <= 0 for mu in mus):
            unc.append(c)
    report(allok, label + '/caps', 'M has %d points (P has %d), %d distinct caps; %d are covered by no ray'
           % (len(M), len(P), len(caps), len(unc)))
    return {'m0': m0, 'M': M, 'T': Tm, 'unc': unc, 'ok': allok}


def prefix_masks(M, d):
    keys = [d[0] * x + d[1] * y for x, y in M]
    if len(set(keys)) != len(M):
        raise ValueError('tie')
    order = sorted(range(len(M)), key=keys.__getitem__)
    bit = [1 << i for i in range(len(M))]
    return list(accumulate(map(bit.__getitem__, order), operator.or_, initial=0))


def survivors(slices):
    """Tuples (one uncovered cap per slice) that have a common generic direction; returns list of tuples of masks."""
    diffs = set()
    for s in slices:
        diffs |= CR.diffs_bruteforce(s['M'])
    dirs = CR.directions_from_diffs(diffs)
    dirmask = []
    for s in slices:
        dm = defaultdict(int)
        for di, d in enumerate(dirs):
            for pm in prefix_masks(s['M'], d):
                dm[pm] |= 1 << di
        dirmask.append(dm)
    cand = [((), (1 << len(dirs)) - 1)]
    for si, s in enumerate(slices):
        nxt = []
        for tup, cm in cand:
            for c in s['unc']:
                x = cm & dirmask[si].get(c, 0)
                if x:
                    nxt.append((tup + (c,), x))
        cand = nxt
    return [t for t, _ in cand], len(dirs)


def mask_points(M, mask):
    return [M[i] for i in CR.mask_indices(mask)]


def rows_for(slices, tup):
    """Canonical rows: for slice s and point (x,y) of M_s in sorted order: sign * (x, y, T, -1), sign = +1 in the cap."""
    rows = []
    for si, (s, c) in enumerate(zip(slices, tup)):
        inc = set(CR.mask_indices(c))
        for i, (x, y) in enumerate(s['M']):
            sg = 1 if i in inc else -1
            rows.append((si, (x, y), (sg * x, sg * y, sg * s['T'], -sg)))
    return rows


def verify_cert(slices, tup, cert):
    rows = rows_for(slices, tup)
    lookup = {(si, pt): r for si, pt, r in rows}
    tot = [0, 0, 0, 0]
    lam_sum = 0
    for si, pt, lam in cert['lambda']:
        pt = tuple(pt)
        if (si, pt) not in lookup:
            return False, 'multiplier on a point (%d, %s) that is not a point of M' % (si, pt)
        if isinstance(lam, bool) or not isinstance(lam, int) or lam <= 0:
            return False, 'multiplier is not a positive integer'
        r = lookup[(si, pt)]
        for j in range(4):
            tot[j] += lam * r[j]
        lam_sum += lam
    if any(tot):
        return False, 'sum lambda_i row_i = %s, not 0' % (tot,)
    if lam_sum <= 0:
        return False, 'sum of multipliers is not positive'
    return True, '%d multipliers, sum %d' % (len(cert['lambda']), lam_sum)


def cap_key(slices, tup):
    return tuple(tuple(mask_points(s['M'], c)) for s, c in zip(slices, tup))


def main(argv):
    path = os.path.join(HERE, '..', 'data', 'isolated_vertices', 'lift15', 'lift15_base.json')
    i = 1
    while i < len(argv):
        if argv[i] == '--data':
            path = argv[i + 1]
            i += 2
        else:
            print(__doc__)
            return 2
    d = json.load(open(path))
    n0, k0, t = d['n0'], d['k0'], d['t']
    t0 = time.time()
    slices = []
    for sl in d['slices']:
        r = analyse_slice(sl, n0, k0, t, 'm0=%d' % sl['m0'])
        if r is None:
            print('FAILED')
            return 1
        slices.append(r)
    tups, ndirs = survivors(slices)
    report(True, 'join/tuples', 'the uncovered caps number %s; %d generic directions of the union arrangement; %d tuples of '
           'four uncovered caps have a common direction' % ('/'.join(str(len(s['unc'])) for s in slices), ndirs, len(tups)))
    certs = {}
    for c in d['join']:
        key = tuple(tuple(tuple(p) for p in cap) for cap in c['caps'])
        certs[key] = c
    bad = 0
    used = 0
    for tup in tups:
        key = cap_key(slices, tup)
        c = certs.get(key)
        if c is None:
            bad += 1
            print('  tuple without a certificate: ' + '; '.join('slice %d: %d points' % (si, len(k)) for si, k in enumerate(key)))
            continue
        ok, msg = verify_cert(slices, tup, c)
        if not ok:
            bad += 1
            print('  bad certificate: ' + msg)
        else:
            used += 1
    report(bad == 0, 'join/farkas', '%d tuples with a common direction, each excluded by an exact Farkas certificate '
           '(%d certificates checked, %d failures, %d certificates in the file)' % (len(tups), used, bad, len(certs)))
    report(all(s['ok'] for s in slices) and bad == 0, 'lift15', 'every halfspace of R^3 has, on at least one of the slices '
           'm0 + 3 = 9, 10, 11, 12 (m0 = 6, 7, 8, 9), a trace covered by the lift of a ray [%.0f s]' % (time.time() - t0))
    print('ALL PASS' if PASSED else 'FAILED')
    return 0 if PASSED else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
