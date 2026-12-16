#!/usr/bin/env python3
"""Exact check of the lower-bound certificates of the small cases n = 5 and n = 6 of the note on symmetric
depth-two threshold circuits for the parity of the number of isolated vertices (Appendix D).  Needs numpy.

STATEMENT.  Let n = 5 or 6 and B = 15 or 31.  The claim is: no S_n-symmetric weighted THR o THR circuit with at most
B - 1 bottom gates computes the parity of the number of isolated vertices of an n-vertex graph (the upper bound,
the circuit with B gates, is checked by check_circuits.py).  The note reduces this (Lemma 2.1 and the lemmas of
Appendix D, taken on trust here) to a finite statement: a circuit with at most B - 1 gates is a union of orbits of
gates of CLOSED TYPES (see small_lib.py for the definitions of type, gate, ray, node) of total index at most B - 1,
plus gates that read only the number of edges.  This program checks, for the data file data/isolated_vertices/small567/small_n<n>.json:
  (a) the list of isomorphism classes of n-vertex graphs: graph6 decoding, pairwise non-isomorphism, and the
      number of classes against Burnside's count;
  (b) the types: for n = 5 the closed types of index <= 14 are re-derived by listing all 115,975 partitions of the
      ten pairs and compared with the file; for n = 6 (Bell(15) = 1.4e9 partitions are too many to list) the file's
      types are checked for their index and for being closed (the group K that fixes every block has exactly the
      blocks as orbits on pairs); that the list is complete is taken on trust (GAP, files of the types item);
  (c) the case analysis: every multiset of orbits of non-constant types with total index <= B - 1 is covered by a
      claim of the file: a `free` claim (a node that has a ray for a set of free types: no circuit with orbits of
      those types only) or a `tree` claim (exactly the listed orbits, one real gate each, plus orbits of the extra
      free types);
  (d) every node: its integer vectors satisfy R1-R3 exactly, and every halfspace dichotomy of its slot grid is
      killed by them or matched by a child (the complete list of dichotomies is enumerated here by the cells of the
      arrangement of critical directions; the number of cells found is compared with the number computed from the
      arrangement, and the number of dichotomies is printed);
  (e) the tree structure of each tree claim (fixed gates along a path have the claimed types in order, the free
      types of a node are the claimed later orbits plus the extra free types, every alive dichotomy has a child).
Everything that decides a statement is computed here from the graphs; the weights of the vectors and the lists of
children are data.  Prints PASS/FAIL lines, ends with ALL PASS or FAILED (exit status 1).
USAGE   python3 check_small567.py [--data DIR] [--only 5|6|7]
"""
import sys, os, json, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import small_lib as L

PASSED = True


def report(ok, name, msg):
    global PASSED
    if not ok:
        PASSED = False
    print(('PASS ' if ok else 'FAIL ') + name + ': ' + msg)
    sys.stdout.flush()


def multisets(idx, bound):
    """all count vectors over the types (dict name -> index) with total index <= bound"""
    names = sorted(idx)
    out = []

    def rec(i, left, cur):
        if i == len(names):
            out.append(dict(cur))
            return
        c = 0
        while c * idx[names[i]] <= left:
            cur[names[i]] = c
            rec(i + 1, left - c * idx[names[i]], cur)
            c += 1
        cur[names[i]] = 0
    rec(0, bound, {})
    return out


def covered(ms, claims, nodes, idx=None, bound=None):
    """the claim of the file that covers the multiset ms of orbits of non-constant types, or None.  A claim may
    limit the number of edge-count gates it handles (`edge_limit`; absent means any number); the circuits in
    question have at most bound - cost(ms) edge-count gates."""
    allowed = None if idx is None else bound - sum(idx[t] * c for t, c in ms.items())
    for cl in claims:
        lim = cl.get('edge_limit')
        if lim is not None and (allowed is None or allowed > lim):
            continue
        if 'types' in cl:                              # free claim
            if all(k in cl['types'] for k, c in ms.items() if c > 0):
                return cl
        else:                                          # tree claim
            need = dict()
            for t in cl['orbits']:
                need[t] = need.get(t, 0) + 1
            ok = all(ms.get(t, 0) >= c for t, c in need.items())
            rest = {t: ms.get(t, 0) - need.get(t, 0) for t in ms}
            ok = ok and all(c == 0 or t in cl.get('extra', []) for t, c in rest.items() if c > 0)
            if ok:
                return cl
    return None


def check_claim(ctx, n, nodes, cl):
    """verify one claim of the file (a free ray or a tree); prints one PASS or FAIL line"""
    if 'types' in cl:
        nd = nodes[cl['node']]
        try:
            assert nd['fixed'] == [] and sorted(nd['free']) == sorted(cl['types']) and nd['vertices'], 'bad free node'
            for y in nd['vertices']:
                v = ctx.ray_vec(y)
                why = ctx.rows_ok(v, [], nd['free'])
                assert why is None, why
            report(True, 'n%d free %s' % (n, '+'.join(cl['types']) or '(edge counts only)'), 'a ray with R1-R3 for the free types: no circuit of orbits of these types and edge-count gates')
        except AssertionError as e:
            report(False, 'n%d free %s' % (n, cl['types']), str(e))
    else:
        ords = cl['orbits']
        extra = cl.get('extra', [])
        try:
            nn = {k: v for k, v in nodes.items()}
            # structure
            def walk(i, depth):
                nd = nn[i]
                if nd.get('kind') == 'runs':
                    assert [f[0] for f in nd['fixed']] == ords[:depth], 'fixed gate types along the path (runs)'
                    assert depth == len(ords), 'runs node at the wrong depth'
                    return
                if nd.get('kind') == 'ray':
                    assert [f[0] for f in nd['fixed']] == ords[:depth], 'fixed gate types along the path (ray)'
                    assert depth == len(ords) and set(nd.get('free', [])) >= set(extra), 'ray node at the wrong depth or without the free types'
                    return
                if cl.get('children') == 'rays' and depth == 1:
                    assert [f[0] for f in nd['fixed']] == ords[:1], 'fixed gate types of a ray child'
                    return
                assert [f[0] for f in nd['fixed']] == ords[:depth], 'fixed gate types along the path'
                assert nd['slot'] == ords[depth], 'slot type'
                assert set(nd['free']) >= set(ords[depth + 1:]) | set(extra), 'free types'
                for kid in nd.get('children', []):
                    walk(kid, depth + 1)
                if depth == len(ords) - 1 and not cl.get('runs'):
                    assert not nd.get('children'), 'children below the last slot'
            walk(cl['root'], 0)
            ex0 = L.STATS['exact_matches']
            nnodes, nch = L.check_tree(ctx, nn, cl['root'], ray_children=cl.get('children') == 'rays', free_needed_children=tuple(extra))
            dcount = {}
            for tn in set(ords):
                gt = ctx.types[tn]
                dcount[tn] = L.count_dichotomies(ctx.cells(tn, None)[1])
            ex = L.STATS['exact_matches'] - ex0
            report(True, 'n%d tree %s' % (n, '+'.join(ords)), '%d nodes; every halfspace dichotomy of the slot grids is killed or matched by a child (%d alive dichotomies matched%s); dichotomy counts %s' % (nnodes, nch, ', %d of them on paths to runs nodes, each by its own column' % ex if ex else '', dcount))
        except AssertionError as e:
            report(False, 'n%d tree %s' % (n, ords), str(e))


def run(n, datadir, skip_trees=False):
    path = os.path.join(datadir, 'small_n%d.json' % n)
    D = json.load(open(path))
    assert D['n'] == n
    B = D['bound']
    t0 = time.time()
    ctx = L.Ctx(n, D['classes'], D['types'])
    uni = ctx.uni
    report(True, 'n%d classes' % n, '%d pairwise non-isomorphic graphs = the Burnside count; %d with an odd number of isolated vertices' % (uni.num, int((uni.s == 1).sum())))
    idx = {nm: gt.index for nm, gt in ctx.types.items()}
    # (b) types
    if n == 5:
        ct = L.closed_types(5, B - 1)
        mine = {}
        for nm, gt in ctx.types.items():
            best = min(tuple(c) for c in [tuple(img) for img in gt.images])
            mine[nm] = best
        derived = {k: v for k, v in ct.items() if v > 1}
        ok = sorted(derived.values()) == sorted(idx.values())
        # each listed type is, up to relabeling, a derived one
        norm = {}
        for nm, gt in ctx.types.items():
            lab = list(gt.coloring)
            mp = {}
            r = []
            for x in lab:
                mp.setdefault(x, len(mp))
                r.append(mp[x])
            cand = []
            for img in gt.images:
                mp = {}
                rr = []
                for x in img:
                    mp.setdefault(x, len(mp))
                    rr.append(mp[x])
                cand.append(tuple(rr))
            norm[nm] = min(cand)
        ok = ok and all(norm[nm] in derived and derived[norm[nm]] == idx[nm] for nm in idx)
        report(ok, 'n5 types', 'the closed types of index <= 14 (re-derived from all 115,975 partitions): %s' % ', '.join('%s index %d blocks %s' % (nm, idx[nm], ctx.types[nm].sizes) for nm in sorted(idx)))
    else:
        perms, pm = L.perm_tables(n)
        PM = np.array(pm, dtype=np.int64)
        ok = True
        for nm, gt in ctx.types.items():
            la = np.array(gt.coloring)
            K = np.nonzero((la[PM] == la[None, :]).all(axis=1))[0]
            par = list(range(len(la)))

            def find(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x
            for p in K:
                for e in range(len(la)):
                    a, b = find(e), find(int(PM[p, e]))
                    if a != b:
                        par[a] = b
            closed = all((find(e) == find(f)) == (la[e] == la[f]) for e in range(len(la)) for f in range(len(la)))
            ok = ok and closed and len(perms) // len(K) == gt.index
        report(ok, 'n%d types' % n, 'the file\'s types are closed with indices %s (completeness of the list: on trust)' % ', '.join('%s %d' % (nm, idx[nm]) for nm in sorted(idx)))
    # (d) nodes
    nodes = D['nodes']
    done = {}
    for cl in ([] if skip_trees else D['claims']):
        check_claim(ctx, n, nodes, cl)
    # (c) coverage
    bad = []
    nm_ms = multisets(idx, B - 1)
    for ms in nm_ms:
        if covered(ms, D['claims'], nodes, idx, B - 1) is None:
            bad.append(ms)
    report(not bad, 'n%d shapes' % n, '%d multisets of orbits of non-constant types with total index <= %d, all covered by a claim%s' % (len(nm_ms), B - 1, '' if not bad else '; uncovered: %s' % bad[:5]))
    print('(n = %d done in %.0f s)' % (n, time.time() - t0))


def main():
    datadir = os.path.join(HERE, '..', 'data', 'isolated_vertices', 'small567')
    only = None
    a = sys.argv[1:]
    while a:
        x = a.pop(0)
        if x == '--data':
            datadir = a.pop(0)
        elif x == '--only':
            only = int(a.pop(0))
    for n in ([only] if only else [5, 6, 7]):
        if os.path.exists(os.path.join(datadir, 'small_n%d.json' % n)):
            run(n, datadir)
        else:   # a requested case whose file is missing is a failure, not a skip
            report(False, 'n%d data' % n, 'file small_n%d.json not found in %s' % (n, datadir))
    print('ALL PASS' if PASSED else 'FAILED')
    sys.exit(0 if PASSED else 1)


if __name__ == '__main__':
    main()
