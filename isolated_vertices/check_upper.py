#!/usr/bin/env python3
"""Checker for the upper-bound construction (Theorem "upper bound" and the appendix "Proof of the upper bound").

STATEMENT CHECKED.  For every n with 10 <= n <= 200 the circuit below is a symmetric THR-of-THR circuit on n-vertex
graphs that computes oplus-ISO_n (output 1 iff the number I(G) of isolated vertices is odd).  Its bottom gates are
  * for every level q = 1,...,n-4 and every q-set W of vertices, the gate
        R_W(s_a,s_b) = [ M*alpha + (M+s_a-s_b)*beta + gamma <= M + s_a ],   M = C(n,2) + 9,
    where alpha, beta, gamma are the numbers of edges inside W, between W and its complement, and inside the
    complement, and (s_a,s_b) = (s_a(q), s_b(q)) depends only on q (values in {-1,0,1,2});  all gates of level q
    carry the same top weight beta_q;
  * at most four edge-count gates [m >= j], j in {1,2,3,4}, m = number of edges, with top weights w_j;
and the output is [ L > 0 ] with L = top_constant + sum_q beta_q * (number of level-q gates that fire) + sum_j w_j [m >= j].
The number of gates is sum_{q=1}^{n-4} C(n,q) + (number of edge-count gates) <= 2^n - C(n,3) - C(n,2) - n + 2.
Correctness reduces (appendix, "Reduction to seven graphs") to
  (a) (-1)^(I+1) P(I) > 0 for I = 0,...,n-4, where P(I) = beta_0 + sum_q beta_q C(I,q) is the value of L on every graph
      with at least 4 edges and I isolated vertices (all such graphs have I <= n-4), beta_0 = top_constant + sum_j w_j, and
  (b) the graphs with at most 3 edges (up to isolated vertices) are computed correctly: the empty graph, K2, P3, 2K2, K3,
      P4, K_{1,3}, P3+K2, 3K2.  (Seven of these nine are constrained; for the empty graph and K2 one value of the
      edge-count part is free, and the data file gives a concrete choice, which is checked too.)

WHAT IS RE-EVALUATED, AND HOW.  For each n the checker takes every number from data/isolated_vertices/upper/parameters.json
(exact Fraction strings: p, eps, b, s_a(q), s_b(q), the top weights beta_q, the top constant, the edge-count gates).
  1. Gates are evaluated from their DEFINITION (the linear form above), not from the closed sums of the appendix.
     Symmetry used: take a graph G whose non-isolated vertex set U has v elements (v <= 12 here), I = n - v.  A q-set W is
     W = T + (a (q-|T|)-subset of the I isolated vertices) with T a subset of U; permuting the isolated vertices is an
     automorphism of G that fixes T, so all C(I, q-|T|) gates with the same T take the same value.  Hence the number
     of gates of level q that fire on G is  sum over T subset of U of C(I,q-|T|) * [gate(alpha_T,beta_T,gamma_T)],
     where (alpha_T,beta_T,gamma_T) is computed for T from the edges of G.  Every one of the C(n,q) gates of the level is
     covered exactly once (checked: sum_T C(I,q-|T|) = C(n,q)).  The gate families have up to 2^n gates, but only
     2^v distinct T are evaluated.
  2. The nine graphs with at most 3 edges are evaluated this way for every n; all graph classes with 4 or 5 edges (37 graph
     classes, v <= 10) are evaluated this way for every n too, and must give L = P(I) (this is the claim "the clauses are
     off when m >= 4" tested by evaluation).  Conditions (a), (b) are then tested with exact integers (all data scaled by a
     common denominator).
  3. Second checks (closed forms of the appendix, used only as a cross-check): the level counts equal
     C(I,q) + [m-1<=s_a(q)] K C(I,q-2) + [m-1<=s_b(q)] Lambda C(I,q-1) (K = number of K2 components, Lambda = number of
     vertices of degree 1); beta_q = (-1)^(q+1) sum_t C(q,t) u_t and beta_0 = -u_0 for the u_t of the stated rule
     (u_t = 1 for t <= p, eps for p < t <= n-5, u_{n-4} = b; explicit list at n = 10); P(t) = (-1)^(t+1) u_t; the parameter rules
     (p, eps, s_a, s_b) of the appendix; for n >= 45 also steps 1 and 5 of the construction at eps = 0 (p <= (n-3)/3,
     3X > S, b = (3X-S)/(2(n-3)) lies in the interval of the five m=3 conditions and of the m=2 condition).
  4. The open interval of b: the constrained value b = u_{n-4} enters beta_{n-4} only, so each top sum on a graph with at
     most 3 edges is affine in b, and for m = 2 and m = 3 the existence of a free edge-count value is a set of strict
     affine inequalities in b.  The checker solves them exactly, prints the interval (lo, hi) in decimal notation (display
     only), and verifies that the stored b lies strictly inside, and that conditions (a), (b) hold (by evaluation) at
     the stored b and at two further rational points inside the interval.
  5. Gate count: the number of set gates sum_{q=1}^{n-4} C(n,q) (all beta_q are nonzero) plus the number of edge-count
     gates (nonzero w_j, at most 4) is compared with 2^n - C(n,3) - C(n,2) - n + 2.
  6. Spot check of the whole circuit (n = 10..16), by literal evaluation of EVERY gate (edge weights M, M+s_a-s_b, 1 on a
     bitmask of the labeled graph) and the edge-count gates: n = 10 and 11 on one copy of every isomorphism class of graphs
     with at most 6 edges (generated here, counts 1,1,2,5,11,26,68 of the classes without isolated vertices are
     asserted), on the complements of these graphs, and on 20,000 random labeled graphs with a fixed seed; n = 12..14 on the
     same classes and on 300 random graphs, n = 15, 16 on the classes with at most 4 edges, their complements and 300 random graphs.  THIS IS A SPOT CHECK, NOT A PROOF (the isomorphism classes of 10- and
     11-vertex graphs are not enumerated).

TRUSTED: Python's integer and Fraction arithmetic; the reduction itself (that the circuit is correct iff (a) and (b) hold,
which is the argument of the appendix: for m >= 4 the clauses are off and I <= n-4; the checker tests the clause-off claim
only on the classes with 4 and 5 edges and by the exhaustive gate-lemma below, and tests the whole circuit only in the
spot check of item 6).  Also trusted: that every graph with at least 4 edges has I <= n-4 (4 edges need 4 non-isolated
vertices, since 3 vertices carry at most 3 edges) and that every graph with at most 3 edges is one of the nine above plus
isolated vertices.  The checker verifies the arithmetic lemma that, for every n and (s_a,s_b), a gate with alpha+beta >= 2
never fires and with alpha+beta = 1 fires exactly on the clause (exhaustive over alpha, beta, gamma in 0..6, and
2(M-3) > M+2 for all n).

DATA FORMAT.  data/isolated_vertices/upper/parameters.json (or parameters.json.gz): {"format":..., "n": {"10": {...}, ..., "200": {...}}}.
Per n: "p" (int or null), "eps" (Fraction string or null), "b" (Fraction string or null), "u_rule" ({"last_head": p,
"eps": ..., "last": b} or {"u_list": [...]} at n = 10), "s_a", "s_b" (lists indexed by level q = 1..n-4), "beta" (list of
Fraction strings, level q = 1..n-4), "top_constant", "edge_gates" (list of {"threshold": j, "weight": w}).

USAGE.  python3 check_upper.py [--quick] [--data FILE] [--only n1,n2,...].  --quick skips the full-circuit spot check
(item 6) and the 4-5-edge graph classes for n > 60.  Runtime on the author's machine: see the README fragment.
Exit code 1 on any failure.
"""
import sys
import os
import json
import gzip
import time
import random
import itertools
from fractions import Fraction
from math import comb, gcd
from collections import Counter
from decimal import Decimal, getcontext

HERE = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(HERE, "..", "data", "isolated_vertices", "upper")

FAILS = []


def report(ok, name, text):
    print(("PASS " if ok else "FAIL ") + name + ": " + text)
    sys.stdout.flush()
    if not ok:
        FAILS.append(name)


getcontext().prec = 12


def sci(x):
    """Decimal display of a Fraction (display only, never decides anything)."""
    x = Fraction(x)
    if x == 0:
        return "0"
    sgn = "-" if x < 0 else ""
    x = abs(x)
    # exponent by integer arithmetic
    e = len(str(x.numerator)) - len(str(x.denominator))
    for ee in (e - 1, e, e + 1):
        m = x / (Fraction(10) ** ee)
        if 1 <= m < 10:
            e = ee
            break
    m = x / (Fraction(10) ** e)
    d = Decimal(m.numerator) / Decimal(m.denominator)
    return "%s%.6fe%+d" % (sgn, d, e)


# ---------------------------------------------------------------- data
def load_params(path=None):
    if path is None:
        for name in ("parameters.json", "parameters.json.gz"):
            cand = os.path.join(DATA_DIR, name)
            if os.path.exists(cand):
                path = cand
                break
    if path is None:
        print("FAIL data: parameters.json not found under " + DATA_DIR)
        sys.exit(1)
    op = gzip.open if path.endswith(".gz") else open
    with op(path, "rt") as f:
        return json.load(f)


def F(s):
    return Fraction(s)


# ---------------------------------------------------------------- gates by definition
def gate_fires(M, alpha, beta, gamma, sa, sb):
    return M * alpha + (M + sa - sb) * beta + gamma <= M + sa


_profile_cache = {}


def subset_profile(v, edges):
    """Counter of (|T|, alpha_T, beta_T, gamma_T) over all subsets T of the v non-isolated vertices 0..v-1."""
    key = (v, tuple(edges))
    r = _profile_cache.get(key)
    if r is not None:
        return r
    cnt = Counter()
    for T in range(1 << v):
        a = b = g = 0
        for (x, y) in edges:
            k = ((T >> x) & 1) + ((T >> y) & 1)
            if k == 2:
                a += 1
            elif k == 1:
                b += 1
            else:
                g += 1
        cnt[(bin(T).count("1"), a, b, g)] += 1
    _profile_cache[key] = cnt
    return cnt


def level_counts(n, v, edges, sa, sb):
    """For q = 1..n-4: number of fired gates of level q on the graph (v non-isolated vertices, n-v isolated), from the
    definition of the gate, one evaluation per subset type T and multiplicity C(I,q-|T|)."""
    M = comb(n, 2) + 9
    I = n - v
    prof = subset_profile(v, edges)
    out = []
    for q in range(1, n - 3):
        s1 = sa[q - 1]
        s2 = sb[q - 1]
        tot = 0
        for (j, a, b, g), c in prof.items():
            r = q - j
            if r < 0 or r > I:
                continue
            if gate_fires(M, a, b, g, s1, s2):
                tot += c * comb(I, r)
        out.append(tot)
    return out


def total_gates_of_level(n, v, edges):
    prof = subset_profile(v, edges)
    I = n - v
    res = []
    for q in range(1, n - 3):
        res.append(sum(c * comb(I, q - j) for (j, a, b, g), c in prof.items() if 0 <= q - j <= I))
    return res


# ---------------------------------------------------------------- the small graphs
def K_and_Lambda(v, edges):
    deg = [0] * v
    for (x, y) in edges:
        deg[x] += 1
        deg[y] += 1
    lam = sum(1 for d in deg if d == 1)
    # K2 components: edge whose both ends have degree 1
    K = sum(1 for (x, y) in edges if deg[x] == 1 and deg[y] == 1)
    return K, lam


NINE = [
    ("empty", 0, []),
    ("K2", 2, [(0, 1)]),
    ("P3", 3, [(0, 1), (1, 2)]),
    ("2K2", 4, [(0, 1), (2, 3)]),
    ("K3", 3, [(0, 1), (1, 2), (0, 2)]),
    ("P4", 4, [(0, 1), (1, 2), (2, 3)]),
    ("K13", 4, [(0, 1), (0, 2), (0, 3)]),
    ("P3+K2", 5, [(0, 1), (1, 2), (3, 4)]),
    ("3K2", 6, [(0, 1), (2, 3), (4, 5)]),
]


# ---------------------------------------------------------------- unlabeled graphs with few edges
def _canon_component(vs, edges):
    vs = sorted(vs)
    adj = {x: set() for x in vs}
    for (x, y) in edges:
        adj[x].add(y)
        adj[y].add(x)
    col = {x: len(adj[x]) for x in vs}
    for _ in range(4):
        sig = {x: (col[x], tuple(sorted(col[y] for y in adj[x]))) for x in vs}
        ranks = {s: i for i, s in enumerate(sorted(set(sig.values())))}
        col = {x: ranks[sig[x]] for x in vs}
    groups = {}
    for x in vs:
        groups.setdefault(col[x], []).append(x)
    keys = sorted(groups)
    best = None
    for combo in itertools.product(*[itertools.permutations(groups[k]) for k in keys]):
        order = [x for part in combo for x in part]
        pos = {x: i for i, x in enumerate(order)}
        cert = tuple(sorted((min(pos[x], pos[y]), max(pos[x], pos[y])) for (x, y) in edges))
        if best is None or cert < best:
            best = cert
    return (len(vs), best)


def canon_graph(edges):
    adj = {}
    for (x, y) in edges:
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)
    seen = set()
    comps = []
    for s in sorted(adj):
        if s in seen:
            continue
        stack = [s]
        comp = {s}
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in comp:
                    comp.add(y)
                    stack.append(y)
        seen |= comp
        ce = [(x, y) for (x, y) in edges if x in comp]
        comps.append(_canon_component(comp, ce))
    return tuple(sorted(comps))


def small_graph_classes(maxe):
    """Representatives (v, edges) of all graphs with 0..maxe edges and no isolated vertex, vertices 0..v-1."""
    levels = [{(): (0, [])}]
    for m in range(1, maxe + 1):
        nxt = {}
        for (v, edges) in levels[-1].values():
            es = set(edges)
            cands = []
            for x in range(v):
                for y in range(x + 1, v):
                    if (x, y) not in es:
                        cands.append((v, edges + [(x, y)]))
                cands.append((v + 1, edges + [(x, v)]))
            cands.append((v + 2, edges + [(v, v + 1)]))
            if v == 0:
                cands = [(2, [(0, 1)])]
            for (nv, ne) in cands:
                c = canon_graph(ne)
                if c not in nxt:
                    nxt[c] = (nv, sorted(ne))
        levels.append(nxt)
    res = []
    for m, lv in enumerate(levels):
        res.append([lv[k] for k in sorted(lv)])
    return res


# ---------------------------------------------------------------- scaled integer data of one n
class Circuit:
    def __init__(self, n, d):
        self.n = n
        self.d = d
        self.sa = list(d["s_a"])
        self.sb = list(d["s_b"])
        beta = [F(x) for x in d["beta"]]
        const = F(d["top_constant"])
        gates = [(int(g["threshold"]), F(g["weight"])) for g in d["edge_gates"]]
        den = 1
        for x in beta + [const] + [w for (_, w) in gates]:
            den = den * x.denominator // gcd(den, x.denominator)
        self.den = den
        self.beta = [int(x * den) for x in beta]       # level q = 1..n-4 at index q-1
        self.const = int(const * den)
        self.gates = [(j, int(w * den)) for (j, w) in gates]
        self.beta_fr = beta
        self.const_fr = const
        self.gates_fr = gates
        self.beta0 = self.const + sum(w for (_, w) in self.gates)    # scaled: value of L on m >= 4 with I = 0 part

    def edge_part(self, m):
        return sum(w for (j, w) in self.gates if m >= j)

    def L_graph(self, v, edges):
        """Scaled L (integer, true value times self.den) on the graph with v non-isolated vertices."""
        cnt = level_counts(self.n, v, edges, self.sa, self.sb)
        top = sum(b * c for b, c in zip(self.beta, cnt))
        return self.const + top + self.edge_part(len(edges)), cnt

    def P_scaled(self, I):
        return self.beta0 + sum(self.beta[q - 1] * comb(I, q) for q in range(1, self.n - 3))


# ---------------------------------------------------------------- per-n checks
P_TABLE = {}
for _n in range(11, 45):
    if _n == 11:
        P_TABLE[_n] = 3
    elif _n == 43:
        P_TABLE[_n] = 7
    elif _n % 2 == 1:
        P_TABLE[_n] = 5          # odd 13 <= n <= 41
    elif _n <= 22:
        P_TABLE[_n] = 4
    else:
        P_TABLE[_n] = 6


def p_rule(n):
    if n <= 44:
        return P_TABLE[n]
    p = 0
    while (1 << p) < n * n:
        p += 1
    if (n + p) % 2:
        p += 1
    return p


def expected_eps(n):
    if 11 <= n <= 44:
        return Fraction(1, 10 ** 9)
    if n >= 45:
        return Fraction(1, 4 ** n)
    return None


def u_list_of(n, d):
    r = d["u_rule"]
    if "u_list" in r:
        return [F(x) for x in r["u_list"]]
    p = int(r["last_head"])
    eps = F(r["eps"])
    b = F(r["last"])
    u = []
    for t in range(0, n - 3):
        if t <= p:
            u.append(Fraction(1))
        elif t <= n - 5:
            u.append(eps)
        else:
            u.append(b)
    return u


def gate_lemma_check():
    """For every n in 10..200 and every (s_a,s_b) in {-1,0,1,2}^2: with M = C(n,2)+9, a gate with alpha+beta >= 2 does not
    fire, with (alpha,beta) = (1,0) fires iff gamma <= s_a, with (0,1) iff gamma <= s_b, with (0,0) always.  Exhaustive over
    alpha,beta,gamma in 0..6 (alpha+beta>=2 beyond that follows from 2(M-3) > M+2, also checked)."""
    ok = True
    for n in range(10, 201):
        M = comb(n, 2) + 9
        if not (2 * (M - 3) > M + 2):
            ok = False
        for sa in (-1, 0, 1, 2):
            for sb in (-1, 0, 1, 2):
                for a in range(7):
                    for b in range(7):
                        for g in range(7):
                            f = gate_fires(M, a, b, g, sa, sb)
                            if a + b >= 2:
                                want = False
                            elif (a, b) == (1, 0):
                                want = g <= sa
                            elif (a, b) == (0, 1):
                                want = g <= sb
                            else:
                                want = True
                            if f != want:
                                ok = False
    report(ok, "gate-lemma", "gate R_W(s_a,s_b) fires exactly on (alpha,beta)=(0,0), or (1,0) with gamma<=s_a, or (0,1) with gamma<=s_b, "
           "for all n in 10..200, all s_a,s_b in {-1,..,2}, alpha,beta,gamma in 0..6")


def solve_b_interval(n, circ, d, graphs_by_m):
    """Open interval (lo, hi) of b > 0 (hi None = infinity) for which free edge-count values exist for m=2 and m=3.
    Top sums (without the free part) are affine in b: Tfull_G(b) = Tfull_G(b0) + sign*(b-b0)*Fcount_{n-4}(G), sign=(-1)^(n-3)."""
    u = u_list_of(n, d)
    b0 = u[n - 4]
    sign = -1 if (n - 3) % 2 else 1
    lo = Fraction(0)
    hi = None
    strict_lo = True
    for m in (2, 3):
        gl = graphs_by_m[m]
        odd = []
        even = []
        for (name, v, edges) in gl:
            cnt = level_counts(n, v, edges, circ.sa, circ.sb)
            T0 = sum(bb * c for bb, c in zip(circ.beta_fr, cnt))       # Fraction
            slope = sign * cnt[n - 5]                                  # level n-4 is index n-5
            c0 = T0 - slope * b0                                       # T(b) = c0 + slope*b
            (odd if (n - v) % 2 else even).append((c0, slope))
        for (o0, o1) in odd:
            for (e0, e1) in even:
                k0 = o0 - e0
                k1 = o1 - e1                                           # need k0 + k1 b > 0
                if k1 == 0:
                    if not k0 > 0:
                        return (Fraction(1), Fraction(0))              # empty
                elif k1 > 0:
                    bd = -k0 / k1
                    if bd > lo:
                        lo = bd
                else:
                    bd = -k0 / k1
                    if hi is None or bd < hi:
                        hi = bd
    return (lo, hi)


def window_ok_at_b(n, circ, d, bp):
    """Conditions (a) and the m=2, m=3 windows (a free edge-count value exists) with u_{n-4} replaced by bp (beta_{n-4} only
    changes); the other parameters as stored; every gate evaluated by definition."""
    u = u_list_of(n, d)
    b0 = u[n - 4]
    sign = -1 if (n - 3) % 2 else 1
    newbeta = list(circ.beta_fr)
    newbeta[n - 5] = circ.beta_fr[n - 5] + sign * (bp - b0)
    den = 1
    for x in newbeta + [Fraction(circ.beta0, circ.den)]:
        den = den * x.denominator // gcd(den, x.denominator)
    ib = [int(x * den) for x in newbeta]
    ib0 = int(Fraction(circ.beta0, circ.den) * den)
    for I in range(0, n - 3):
        P = ib0 + sum(ib[q - 1] * comb(I, q) for q in range(1, n - 3))
        if ((-1) ** (I + 1)) * P <= 0:
            return False
    for m in (2, 3):
        lo_h = None
        hi_h = None
        for (name, v, edges) in [g for g in NINE if len(g[2]) == m]:
            cnt = level_counts(n, v, edges, circ.sa, circ.sb)
            T = sum(x * c for x, c in zip(ib, cnt))
            if (n - v) % 2:
                if lo_h is None or -T > lo_h:
                    lo_h = -T
            else:
                if hi_h is None or -T < hi_h:
                    hi_h = -T
        if not lo_h < hi_h:
            return False
    return True


def check_n(n, d, quick, classes45):
    t0 = time.time()
    ok_all = True
    circ = Circuit(n, d)
    nm = "n=%d" % n

    # ---- parameter shapes and rules
    shape_ok = (len(circ.sa) == n - 4 and len(circ.sb) == n - 4 and len(circ.beta) == n - 4
                and all(s in (-1, 0, 1, 2) for s in circ.sa + circ.sb)
                and len(circ.gates) <= 4 and len({j for (j, _) in circ.gates}) == len(circ.gates)
                and all(j in (1, 2, 3, 4) for (j, _) in circ.gates))
    nz = all(x != 0 for x in circ.beta) and all(w != 0 for (_, w) in circ.gates)
    report(shape_ok and nz, nm + " shape", "levels 1..%d, s in {-1..2}, %d edge-count gates with thresholds %s, all top weights nonzero"
           % (n - 4, len(circ.gates), [j for (j, _) in circ.gates]))
    if not (shape_ok and nz):
        return False

    u = u_list_of(n, d)
    if n == 10:
        rule_ok = (circ.sa == [-1, -1, -1, 2, -1, 1] and circ.sb == [-1, -1, -1, 2, 2, 2]
                   and u == [Fraction(1, 10 ** 9)] * 3 + [Fraction(46, 45), Fraction(1), Fraction(1), Fraction(1)])
        rtxt = "n=10 levels 1..6 (s_a,s_b)=(-1,-1),(-1,-1),(-1,-1),(2,2),(-1,2),(1,2), u=(1e-9,1e-9,1e-9,46/45,1,1,1)"
    else:
        p = p_rule(n)
        eps = expected_eps(n)
        r = d["u_rule"]
        want_sa = [2 if q == p else 1 for q in range(1, n - 3)]
        rule_ok = (circ.sb == [2] * (n - 4) and circ.sa == want_sa and int(d["p"]) == p and F(d["eps"]) == eps
                   and int(r["last_head"]) == p and F(r["eps"]) == eps and F(r["last"]) == F(d["b"]) and (n + p) % 2 == 0
                   and p <= n - 5 and u[0] == 1)
        rtxt = "p=%d (n+p even), eps=%s, s_b=2, s_a=1 except s_a(p)=2, u_t=1 (t<=p), eps (p<t<=n-5), u_{n-4}=b" % (
            p, "10^-9" if n <= 44 else "4^-%d" % n)
    report(rule_ok, nm + " parameter rule", rtxt)
    ok_all &= rule_ok

    # ---- gate count
    nsets = sum(comb(n, q) for q in range(1, n - 3))
    ne = len(circ.gates)
    target = 2 ** n - comb(n, 3) - comb(n, 2) - n + 2
    gc_ok = (nsets + ne <= target) and (nsets + 4 == target)
    # the evaluator covers every gate exactly once at the nine graphs and at a 6-vertex graph
    cover_ok = True
    for (name, v, edges) in NINE:
        if total_gates_of_level(n, v, edges) != [comb(n, q) for q in range(1, n - 3)]:
            cover_ok = False
    report(gc_ok and cover_ok, nm + " gate count", "%d set gates + %d edge-count gates = %d <= 2^n-C(n,3)-C(n,2)-n+2 = %d (sum_{q=1}^{n-4}C(n,q)+4 = target: %s); "
           "symmetry classes cover all C(n,q) gates of every level: %s" % (nsets, ne, nsets + ne, target, nsets + 4 == target, cover_ok))
    ok_all &= gc_ok and cover_ok

    # ---- weights vs u (second check)
    w_ok = True
    for q in range(1, n - 3):
        want = (-1) ** (q + 1) * sum(comb(q, t) * u[t] for t in range(q + 1))
        if circ.beta_fr[q - 1] != want:
            w_ok = False
    beta0_fr = Fraction(circ.beta0, circ.den)
    if beta0_fr != -u[0]:
        w_ok = False
    # ---- (a)
    amin = None
    a_ok = True
    for I in range(0, n - 3):
        P = circ.P_scaled(I)
        if ((-1) ** (I + 1)) * P <= 0:
            a_ok = False
        if P != Fraction(0) and (-1) ** (I + 1) * Fraction(P, circ.den) != u[I]:
            w_ok = False
        marg = abs(Fraction(P, circ.den))
        if amin is None or marg < amin:
            amin = marg
    report(w_ok, nm + " weights", "beta_q = (-1)^(q+1) sum_t C(q,t) u_t for q=1..%d, beta_0 = -u_0 = %s, P(I) = (-1)^(I+1) u_I for I=0..%d" % (n - 4, beta0_fr, n - 4))
    report(a_ok, nm + " (a)", "(-1)^(I+1) P(I) > 0 for I = 0..%d, least |P(I)| = %s" % (n - 4, sci(amin)))
    ok_all &= w_ok and a_ok

    # ---- (b): the nine graphs, by definition, with closed-form cross-check
    lines = []
    b_ok = True
    minmarg = None
    Ls = {}
    for (name, v, edges) in NINE:
        Lsc, cnt = circ.L_graph(v, edges)
        I = n - v
        want_pos = (I % 2 == 1)
        good = (Lsc > 0) == want_pos and Lsc != 0
        if not good:
            b_ok = False
        marg = abs(Fraction(Lsc, circ.den))
        if minmarg is None or marg < minmarg:
            minmarg = marg
        Ls[name] = Fraction(Lsc, circ.den)
        # closed form of equation (Rsum)
        m = len(edges)
        K, lam = K_and_Lambda(v, edges)
        for q in range(1, n - 3):
            cf = comb(I, q)
            if m >= 1:
                if m - 1 <= circ.sa[q - 1]:
                    cf += K * comb(I, q - 2) if q >= 2 else 0
                if m - 1 <= circ.sb[q - 1]:
                    cf += lam * comb(I, q - 1)
            if cf != cnt[q - 1]:
                b_ok = False
                print("FAIL %s closed form differs for %s at level %d: %d vs %d" % (nm, name, q, cf, cnt[q - 1]))
        lines.append("%s:%s%s" % (name, "+" if Lsc > 0 else "-", ""))
    report(b_ok, nm + " (b)", "L>0 iff I odd on empty,K2,P3,2K2,K3,P4,K13,P3+K2,3K2 (signs of L: %s), least |L| = %s; level counts agree with closed form (Rsum)"
           % (" ".join(lines), sci(minmarg)))
    ok_all &= b_ok

    # ---- graphs with 4 and 5 edges
    if classes45 is not None and not (quick and n > 60):
        g_ok = True
        cntg = 0
        for (v, edges) in classes45:
            if v > n:
                continue
            I = n - v
            Lsc, cnt = circ.L_graph(v, edges)
            cntg += 1
            if cnt != [comb(I, q) for q in range(1, n - 3)]:
                g_ok = False
            if Lsc != circ.P_scaled(I) or ((Lsc > 0) != (I % 2 == 1)):
                g_ok = False
        report(g_ok, nm + " (m>=4 graphs)", "%d graph classes with 4 or 5 edges evaluated gate by gate: level counts C(I,q) (clauses off), L = P(I), sign correct" % cntg)
        ok_all &= g_ok

    # ---- b interval and stored b
    gbm = {2: [g for g in NINE if len(g[2]) == 2], 3: [g for g in NINE if len(g[2]) == 3]}
    lo, hi = solve_b_interval(n, circ, d, gbm)
    b0 = u[n - 4]
    inside = (lo < b0) and (hi is None or b0 < hi) and b0 > 0
    if n == 10:
        rep = "u_6 = %s, interval of u_6 (m=2,3 conditions, u_0..u_5 fixed): (%s, %s)" % (b0, sci(lo), "inf" if hi is None else sci(hi))
        report(inside, nm + " b-interval", rep)
    else:
        # test (a) and the (b)-windows at two more rational points of the interval
        pts = [lo + 1, lo + 2] if hi is None else [lo + (hi - lo) / 4, lo + 3 * (hi - lo) / 4]
        extra_ok = all(window_ok_at_b(n, circ, d, bp) for bp in pts)
        rep = ("stored b = %s lies in the open interval (%s, %s) of b>0 for which free edge-count values exist at m=2 and m=3; "
               "(a),(b)-windows also hold at b = %s and %s" % (sci(b0), sci(lo), "inf" if hi is None else sci(hi), sci(pts[0]), sci(pts[1])))
        report(inside and extra_ok, nm + " b-interval", rep)
        ok_all &= inside and extra_ok
    if n == 10:
        ok_all &= inside

    # ---- n >= 45: closed-form steps 1 and 5 at eps = 0
    if n >= 45:
        p = int(d["p"])
        X = 2 ** p * comb(n - 6, p - 2)
        X1 = 2 ** p * comb(n - 5, p - 2)
        S = sum(comb(n - 3, t) for t in range(p + 1))
        bform = Fraction(3 * X - S, 2 * (n - 3))
        a = Fraction(S + (n - 3) * 0) + (n - 3) * bform
        st1 = (3 * p <= n - 3) and (3 * X > S)
        lowH = max(a, X1 + 4 * bform)
        highH = min(2 * a - bform, 3 * a - 2 * bform, Fraction(3 * X))
        st5 = bform > 0 and bform < a < 3 * X and lowH < highH and a > bform
        stored_b = F(d["b"])
        # stored b is the formula's b, and at eps=4^-n the stored b is within 4^-n * (something) of it: report the relation
        rel = (stored_b == bform)
        report(st1 and st5 and rel, nm + " steps 1,5", "p<=(n-3)/3 and 3X>S; at eps=0 b=(3X-S)/(2(n-3)) satisfies b<a<3X, max(a,X'+4b) < min(2a-b,3a-2b,3X); stored b equals this b: %s" % rel)
        ok_all &= st1 and st5 and rel
    sys.stdout.flush()
    return ok_all


# ---------------------------------------------------------------- full-circuit spot check
def popc(x):
    return bin(x).count("1")


def build_gate_masks(n, circ):
    pairs = {}
    k = 0
    for i in range(n):
        for j in range(i + 1, n):
            pairs[(i, j)] = 1 << k
            k += 1
    levels = []
    for q in range(1, n - 3):
        lv = []
        for W in itertools.combinations(range(n), q):
            ws = set(W)
            inm = 0
            crm = 0
            for (i, j), bit in pairs.items():
                a = i in ws
                b = j in ws
                if a and b:
                    inm |= bit
                elif a or b:
                    crm |= bit
            lv.append((inm, crm))
        levels.append(lv)
    return pairs, levels


def literal_L(n, circ, pairs, levels, g, M):
    m = popc(g)
    top = circ.const
    for q in range(1, n - 3):
        sa = circ.sa[q - 1]
        sb = circ.sb[q - 1]
        mid = M + sa - sb
        rhs = M + sa
        c = 0
        for (inm, crm) in levels[q - 1]:
            a = popc(g & inm)
            b = popc(g & crm)
            if M * a + mid * b + (m - a - b) <= rhs:
                c += 1
        top += circ.beta[q - 1] * c
    return top + circ.edge_part(m)


def spot_check(params, quick):
    classes = small_graph_classes(6)
    counts = [len(c) for c in classes]
    report(counts == [1, 1, 2, 5, 11, 26, 68], "spot classes", "graphs with m = 0..6 edges and no isolated vertex, unlabeled: counts %s" % counts)
    for n in range(10, 17):
        allc = [g for lv in (classes if n <= 14 else classes[:5]) for g in lv]    # n = 15, 16: classes with <= 4 edges only (time)
        t0 = time.time()
        d = params["n"][str(n)]
        circ = Circuit(n, d)
        pairs, levels = build_gate_masks(n, circ)
        M = comb(n, 2) + 9
        graphs = []
        for (v, edges) in allc:
            if v <= n:
                g = 0
                for (x, y) in edges:
                    g |= pairs[(x, y)]
                graphs.append(("sparse", g))
                graphs.append(("dense", g ^ ((1 << len(pairs)) - 1)))
        rng = random.Random(20240611 + n)
        nrand = (500 if quick else 20000) if n <= 11 else 300
        for _ in range(nrand):
            k = rng.randint(1, n)
            S = rng.sample(range(n), k)
            dens = rng.choice([0.08, 0.15, 0.3, 0.5, 0.7])
            g = 0
            for x in range(k):
                for y in range(x + 1, k):
                    if rng.random() < dens:
                        a, b = min(S[x], S[y]), max(S[x], S[y])
                        g |= pairs[(a, b)]
            graphs.append(("random", g))
        bad = 0
        kinds = Counter()
        for (kind, g) in graphs:
            deg = [0] * n
            for (i, j), bit in pairs.items():
                if g & bit:
                    deg[i] += 1
                    deg[j] += 1
            I = sum(1 for x in deg if x == 0)
            Lv = literal_L(n, circ, pairs, levels, g, M)
            kinds[kind] += 1
            if (Lv > 0) != (I % 2 == 1) or Lv == 0:
                bad += 1
        report(bad == 0, "spot n=%d" % n, "every gate evaluated literally on %d labeled graphs (%d sparse classes (<=6 edges; <=4 edges at n>=15), %d complements, %d random, seed fixed): "
               "%d wrong; %.1f s. Spot check, not a proof" % (len(graphs), kinds["sparse"], kinds["dense"], kinds["random"], bad, time.time() - t0))


# ---------------------------------------------------------------- main
def main(argv):
    quick = "--quick" in argv
    path = None
    only = None
    if "--data" in argv:
        path = argv[argv.index("--data") + 1]
    if "--only" in argv:
        only = [int(x) for x in argv[argv.index("--only") + 1].split(",")]
    t0 = time.time()
    params = load_params(path)
    gate_lemma_check()
    classes = small_graph_classes(5)
    classes45 = [g for g in classes[4] + classes[5]]
    ns = only if only else list(range(10, 201))
    for n in ns:
        if str(n) not in params["n"]:
            report(False, "n=%d" % n, "no parameters in data file")
            continue
        try:
            check_n(n, params["n"][str(n)], quick, classes45)
        except Exception as ex:  # a malformed data row is a failure, not a crash
            report(False, "n=%d" % n, "exception %r" % (ex,))
    if not only:
        spot_check(params, quick)
    print("elapsed %.1f s" % (time.time() - t0))
    if FAILS:
        print("FAILED (%d failing statements)" % len(FAILS))
        sys.exit(1)
    print("ALL PASS")


if __name__ == "__main__":
    main(sys.argv[1:])
