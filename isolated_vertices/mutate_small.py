#!/usr/bin/env python3
"""Mutation test of check_small567.py and small_lib.py.  Every mutation of a data file (a changed weight, a dropped
vector, a dropped child, a shifted threshold, a dropped ray of a `runs` node, a dropped class, a changed type, a
claim removed or limited) must make the checker FAIL (or crash: a crash is also a refusal).  Every mutated claim is
re-checked in full; the unmutated claim must pass first.  Needs numpy (like the checker).
usage: python3 mutate_small.py 5|6|7 [--quick]      (--quick: only the mutations that do not recompute a root node)"""
import sys, os, json, copy, io, contextlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import small_lib as L
import check_small567 as CS


def quiet(f, *a, **k):
    CS.PASSED = True
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            f(*a, **k)
    except Exception as e:                       # a crash is also a refusal
        return False, 'exception ' + type(e).__name__
    return CS.PASSED, ''


def bump(vec):
    k = next(iter(vec))
    vec[k] += 1


def tree_nodes(nodes, root):
    """nodes of a tree claim by depth (breadth first); a node may be listed once only"""
    levels, seen, cur = [], {root}, [root]
    while cur:
        levels.append(cur)
        nxt = []
        for i in cur:
            for k in nodes[i].get('children', []):
                if k not in seen:
                    seen.add(k)
                    nxt.append(k)
        cur = nxt
    return levels


def runs_mutations(ctx, nodes, record):
    """direct mutations of the `runs` and `ray` leaf nodes (each is verified on its own by check_runs / check_ray_node)"""
    def refused(f, *a):
        try:
            f(*a)
        except Exception as e:
            return True, type(e).__name__
        return False, ''
    done = {'runs': 0, 'ray': 0}
    for i, nd in nodes.items():
        kind = nd.get('kind')
        if kind == 'runs' and done['runs'] < 2:
            done['runs'] += 1
            ok, _ = refused(L.check_runs, ctx, nd)
            assert not ok, 'unmutated runs node %s refused' % i
            for name, fn in [('a ray dropped', lambda x: x['rays'].pop(sorted(x['rays'])[-1])),
                             ('the ray for none: one weight +1', lambda x: bump(x['rays']['none'])),
                             ('the ray for step 1: one weight +1', lambda x: bump(x['rays']['1'])),
                             ('a fixed gate threshold +1', lambda x: x['fixed'][-1].__setitem__(2, x['fixed'][-1][2] + 1)),
                             ('the ray for none replaced by an empty vector', lambda x: x['rays'].__setitem__('none', {}))]:
                m = copy.deepcopy(nd); fn(m)
                r, why = refused(L.check_runs, ctx, m)
                record('runs node %s: %s' % (i, name), r, why)
        if kind == 'ray' and nd.get('fixed') and done['ray'] < 2:
            done['ray'] += 1
            for name, fn in [('one weight +1', lambda x: bump(x['vertices'][0])),
                             ('a fixed gate threshold +1', lambda x: x['fixed'][-1].__setitem__(2, x['fixed'][-1][2] + 1))]:
                m = copy.deepcopy(nd); fn(m)
                r, why = refused(L.check_ray_node, ctx, m)
                record('ray node %s: %s' % (i, name), r, why)


def main():
    n = int(sys.argv[1])
    quick = '--quick' in sys.argv
    D = json.load(open(os.path.join(HERE, '..', 'data', 'isolated_vertices', 'small567', 'small_n%d.json' % n)))
    ctx = L.Ctx(n, D['classes'], D['types'])
    nodes = D['nodes']
    results = []

    def record(name, detected, why=''):
        results.append(detected)
        print('%-78s %s' % (name, ('checker FAILED as it must' + (' (%s)' % why if why else '')) if detected else 'NOT DETECTED'))
        sys.stdout.flush()

    # --- file-level mutations (types, classes, claims): the whole file with the tree checks skipped
    def file_run(E, name):
        tmp = os.path.join(HERE, '_mut_tmp')
        os.makedirs(tmp, exist_ok=True)
        json.dump(E, open(os.path.join(tmp, 'small_n%d.json' % n), 'w'))
        ok, why = quiet(CS.run, n, tmp, True)
        record(name, not ok, why)
    E = copy.copy(D)
    ok, _ = quiet(CS.run, n, os.path.join(HERE, '..', 'data', 'isolated_vertices', 'small567'), True)
    print('unmutated file, tree checks skipped:', 'PASS' if ok else 'FAIL (unexpected)')
    assert ok
    E = copy.copy(D); E['classes'] = D['classes'][1:]
    file_run(E, 'class list: one graph removed')
    E = copy.copy(D); E['classes'] = [D['classes'][1]] + D['classes'][1:]
    file_run(E, 'class list: one graph repeated, one removed')
    tn = sorted(D['types'])[0]
    E = copy.copy(D); E['types'] = copy.deepcopy(D['types']); E['types'][tn][0] = 0 if E['types'][tn][0] != 0 else 1
    file_run(E, 'type %s: one pair put in another block' % tn)
    for ci, cl in enumerate(D['claims']):
        E = copy.copy(D); E['claims'] = D['claims'][:ci] + D['claims'][ci + 1:]
        label = '+'.join(cl['types'] if 'types' in cl else cl['orbits']) or '(edges only)'
        if 'types' in cl and not cl['types']:
            print('claim (edges only): redundant (the empty multiset is covered by any free claim: a ray for more free types is a ray for fewer); not mutated')
        else:
            file_run(E, 'claim %s removed' % label)
        if 'edge_limit' in cl:
            E = copy.copy(D); E['claims'] = copy.deepcopy(D['claims']); E['claims'][ci]['edge_limit'] = 0
            file_run(E, 'claim %s: edge_limit 1 -> 0' % label)
        if cl.get('extra'):
            E = copy.copy(D); E['claims'] = copy.deepcopy(D['claims']); E['claims'][ci]['extra'] = []
            file_run(E, 'claim %s: the extra types removed' % label)

    runs_mutations(ctx, nodes, record)
    if '--runs-only' in sys.argv:
        print('%d mutations, ALL DETECTED' % len(results) if not results.count(False) else 'MUTATIONS NOT DETECTED')
        sys.exit(0 if not results.count(False) else 1)
    # --- claim-level mutations
    def claim_run(E_nodes, cl, name):
        ok, why = quiet(CS.check_claim, ctx, n, E_nodes, cl)
        record(name, not ok, why)

    for cl in D['claims']:
        label = '+'.join(cl['types'] if 'types' in cl else cl['orbits']) or '(edges only)'
        ok, _ = quiet(CS.check_claim, ctx, n, nodes, cl)
        print('unmutated claim %s: %s' % (label, 'PASS' if ok else 'FAIL (unexpected)'))
        assert ok
        if 'types' in cl:
            N = dict(nodes); nd = copy.deepcopy(nodes[cl['node']]); bump(nd['vertices'][0]); N[cl['node']] = nd
            claim_run(N, cl, '%s: ray, one weight +1' % label)
            N = dict(nodes); nd = copy.deepcopy(nodes[cl['node']]); nd['vertices'] = []; N[cl['node']] = nd
            claim_run(N, cl, '%s: ray dropped' % label)
            if nodes[cl['node']]['free']:
                N = dict(nodes); nd = copy.deepcopy(nodes[cl['node']]); nd['free'] = nd['free'][:-1]; N[cl['node']] = nd
                claim_run(N, cl, '%s: one free type forgotten' % label)
            continue
        root = cl['root']
        levels = tree_nodes(nodes, root)

        def mut(node_id, name, fn, cl=cl, label=label):
            N = dict(nodes); nd = copy.deepcopy(nodes[node_id]); fn(nd); N[node_id] = nd
            claim_run(N, cl, '%s: %s' % (label, name))
        if not quick or len(nodes[root].get('vertices', [])) < 100:
            mut(root, 'root: one weight +1', lambda nd: bump(nd['vertices'][0]))
            if len(nodes[root]['vertices']) > 1 and not quick:
                mut(root, 'root: only its first vector kept', lambda nd: nd.__setitem__('vertices', nd['vertices'][:1]))
        kids = nodes[root].get('children', [])
        if kids:
            mut(root, 'root: last child dropped', lambda nd: nd['children'].pop())
            mut(root, 'root: first child dropped', lambda nd: nd['children'].pop(0))
            k0 = kids[0]
            mut(k0, 'child 0: threshold of its fixed gate +1', lambda nd: nd['fixed'][-1].__setitem__(2, nd['fixed'][-1][2] + 1))
            if nodes[k0].get('vertices'):
                mut(k0, 'child 0: one weight +1', lambda nd: bump(nd['vertices'][0]))
                if len(nodes[k0]['vertices']) > 1:
                    mut(k0, 'child 0: only its first vector kept', lambda nd: nd.__setitem__('vertices', nd['vertices'][:1]))
                mut(k0, 'child 0: all vectors dropped', lambda nd: nd.__setitem__('vertices', []))
            if nodes[k0].get('slice') is not None:
                mut(k0, 'child 0: slice number changed', lambda nd: nd.__setitem__('slice', nd['slice'] + 1))
            if len(kids) > 1:
                mut(root, 'root: child 0 and child 1 exchanged for child 1 twice', lambda nd: nd['children'].__setitem__(0, nd['children'][1]))
        # a node deeper in the tree, and a runs node
        for lv in levels[2:]:
            for i in lv:
                nd = nodes[i]
                if nd.get('kind') == 'runs':
                    t = sorted(nd['rays'])[-1]
                    mut(i, 'runs node: the ray for %s dropped' % t, lambda x, t=t: x['rays'].pop(t))
                    mut(i, 'runs node: a ray weight +1', lambda x: bump(x['rays']['none']))
                    break
                if nd.get('kind') == 'ray':
                    mut(i, 'ray node: one weight +1', lambda x: bump(x['vertices'][0]))
                    break
                if nd.get('children'):
                    mut(i, 'node of depth %d: last child dropped' % levels.index(lv), lambda x: x['children'].pop())
                    break
            else:
                continue
            break
        if cl.get('runs'):
            # two children with the same column up to a function of m on a path to runs nodes: each must stay
            memo = {}
            for i in [x for lv in levels for x in lv]:
                kk = {}
                for k in nodes[i].get('children', []):
                    if L._leads_to_runs(nodes, k, memo):
                        tn, c, t = nodes[k]['fixed'][-1]
                        kk.setdefault(L.column_key(ctx.gate_column(tn, tuple(c), t), ctx.uni), []).append(k)
                dup = [v for v in kk.values() if len(v) > 1]
                if dup:
                    drop = dup[0][-1]
                    mut(i, 'child %s (own column, path to a runs node) dropped' % drop, lambda x, d=drop: x['children'].remove(d))
                    break
        for lv in levels[2:]:
            i = lv[0]
            if nodes[i].get('vertices') and nodes[i].get('kind') not in ('runs',):
                mut(i, 'node of depth %d: one weight +1' % levels.index(lv), lambda x: bump(x['vertices'][0]))
                break
    bad = results.count(False)
    print('%d mutations, ALL DETECTED' % len(results) if bad == 0 else '%d of %d MUTATIONS NOT DETECTED' % (bad, len(results)))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
