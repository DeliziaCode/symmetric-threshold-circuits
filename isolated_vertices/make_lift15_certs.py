#!/usr/bin/env python3
"""Generator (not needed to check anything) of the 'join' part of data/isolated_vertices/lift15/lift15_base.json: for each tuple of
four uncovered caps with a common direction it finds exact Farkas multipliers.  The system is
    rows (sign*x, sign*y, sign*T, -sign) . (u1, u2, g, th) >= 1  for every point of M_s (sign = +1 on the cap, -1 off it);
multipliers lambda >= 0 with sum lambda_i row_i = 0 and sum lambda_i > 0 show it has no solution.  A vertex of
{lambda >= 0, A^T lambda = 0, sum lambda = 1} is found by a floating-point simplex (needs numpy and scipy) and
made exact by solving its basis system in rationals; the checker then re-verifies the identity in integers.
usage: make_lift15_certs.py [DATAFILE]  (rewrites the file)"""
import sys, os, json
from fractions import Fraction
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_lift15 as C   # noqa: E402
import numpy as np         # noqa: E402
from scipy.optimize import linprog   # noqa: E402


def exact_solve(cols, rhs):
    """Solve sum_j x_j cols[j] = rhs exactly (cols: list of integer 5-vectors); return Fractions or None.
    Gauss-Jordan on the 5 x len(cols) system; returns a solution with free variables 0."""
    m, n = len(rhs), len(cols)
    A = [[Fraction(cols[j][i]) for j in range(n)] + [Fraction(rhs[i])] for i in range(m)]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == m:
            break
    for i in range(r, m):
        if A[i][n] != 0:
            return None
    x = [Fraction(0)] * n
    for i, c in enumerate(piv):
        x[c] = A[i][n]
    return x


def certificate(slices, tup):
    rows = C.rows_for(slices, tup)
    R = np.array([r[2] for r in rows], dtype=float)          # N x 4
    N = len(rows)
    # variables lambda (N): R^T lambda = 0, sum lambda = 1
    Aeq = np.vstack([R.T, np.ones((1, N))])
    beq = np.array([0, 0, 0, 0, 1.0])
    res = linprog(np.zeros(N), A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * N, method='highs-ds')
    if res.status != 0:
        return None
    supp = [i for i in range(N) if res.x[i] > 1e-9]
    cols = [list(rows[i][2]) + [1] for i in supp]
    x = exact_solve(cols, [0, 0, 0, 0, 1])
    if x is None or any(v < 0 for v in x):
        return None
    # scale to integers
    den = 1
    for v in x:
        den = den * v.denominator // gcd(den, v.denominator)
    lam = [(rows[i][0], list(rows[i][1]), int(v * den)) for i, v in zip(supp, x) if v != 0]
    return {'lambda': lam}


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'data', 'isolated_vertices', 'lift15', 'lift15_base.json')
    d = json.load(open(path))
    slices = []
    for sl in d['slices']:
        slices.append(C.analyse_slice(sl, d['n0'], d['k0'], d['t'], 'm0=%d' % sl['m0']))
    tups, nd = C.survivors(slices)
    out = []
    for tup in tups:
        cert = certificate(slices, tup)
        if cert is None:
            print('NO CERTIFICATE for a tuple: the halfspace system is feasible (or numerics failed)')
            sys.exit(1)
        ok, msg = C.verify_cert(slices, tup, cert)
        assert ok, msg
        key = C.cap_key(slices, tup)
        out.append({'caps': [[list(p) for p in cap] for cap in key], 'lambda': cert['lambda']})
    d['join'] = out
    json.dump(d, open(path + '.tmp', 'w'), separators=(',', ':'))
    os.replace(path + '.tmp', path)
    print('wrote %d certificates' % len(out))


if __name__ == '__main__':
    main()
