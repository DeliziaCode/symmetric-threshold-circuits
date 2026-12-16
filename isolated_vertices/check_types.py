#!/usr/bin/env python3
"""Checker for the lists of "types" (stabilizers of edge-weight vectors) of small index in S_n (Appendix "Computations").

STATEMENT CHECKED
  A bottom gate of a symmetric circuit on the C(n,2) vertex pairs of {1..n} has a stabilizer K that is the stabilizer
  in S_n of an edge-weight vector, a "type".  Such a K is 2-closed: K is the whole stabilizer in S_n of the partition
  of the pairs into K's own orbits.  The accompanying note lists, up to conjugacy in S_n, the types of index below a
  bound B(n) and uses these lists in the lower-bound proofs.  The data files give, for each of
      n = 6 (index <= 41), 7 (<= 99), 8 (<= 218), 9 (<= 400, plus the type of index 504 used by the note),
      11 (<= 1,847), 13 (<= 4,718), 15 (<= 17,874),
  one line per conjugacy class of 2-closed subgroups K of S_n of index at most the bound, with generators.
  The checker re-derives, from the generators alone and with its own code (no GAP, no other library):
    (a) |K| by its own Schreier-Sims algorithm;
    (b) index = n!/|K| equals the listed index and is at most the bound; the listed order, point-orbit sizes and
        pair-orbit sizes equal the recomputed ones;
    (c) the orbits of K on points and on 2-subsets;
    (d) that K is 2-closed: the order of the automorphism group of the complete graph whose edge colors are the pair
        orbits of K equals |K| (K is always contained in it).  The order is computed exactly by an own
        individualization-refinement search along a stabilizer chain: |Aut| = product over a base of the sizes of
        the orbits of the base points under the pointwise stabilizers of the earlier ones, each orbit being decided
        by exact isomorphism searches (color refinement plus backtracking, verified at the leaves);
    (e) that listed classes with equal (order, point-orbit sizes, pair-orbit sizes) are pairwise non-conjugate in S_n.
        For 2-closed groups K1, K2, they are conjugate in S_n iff some permutation maps the pair-orbit partition of K1
        onto that of K2, so conjugacy is an edge-colored-graph isomorphism question up to renaming of colors; the
        checker decides it exactly (all renamings that respect color-class invariants).  Classes with different
        signatures are non-conjugate trivially;
    (f) the data against data/isolated_vertices/types/claims.json: the sorted list of indices and the number of classes that the note
        states (null where the note states none; there "reference_indices" is a frozen copy of the indices of the data, so
        that a deleted or added class is noticed), and for n = 13 and 15 the statement
        of the lemma on odd n: every listed type other than Sym(Y) x Sym(V minus Y), |Y| = (n-1)/2, has a point orbit O
        with |O| >= (n-1)/2 + 2 on which it induces the full symmetric group Sym(O) (induced group order computed with
        the own Schreier-Sims).
  TRUSTED (not re-derived): that each list is COMPLETE, i.e. that no conjugacy class of 2-closed subgroups of the
  stated index range is missing.  This is the output of the group-theory system GAP (all conjugacy classes of
  subgroups of S_n for n <= 9; a recursion over maximal subgroups of S_n for n >= 11); the checker only shows that every
  listed group is a 2-closed subgroup of the stated index and that no two listed groups are conjugate.

DATA FORMAT (data/isolated_vertices/types/)
  types_n<n>.txt   lines starting with # are comments.  Every other line has five tab-separated fields
                     index  order  point-orbit-sizes  pair-orbit-sizes  generators
                   the orbit sizes are comma-separated and sorted ascending; the generators are permutations of 1..n in cycle
                   notation, e.g. (1,2,3)(4,5), separated by single spaces; "()" is the identity.
  claims.json      {"format": ..., "claims": [{"n", "bound" (largest index listed), "indices" (sorted list the note
                   states, or null), "classes" (number of classes the note states, or null), "mentioned" (indices the note
                   uses by name, each must occur), "line" (line of the note's source), "extra_bound", "extra_indices" ...}]}
  The *.g scripts and *.out files are the GAP scripts and raw outputs that produced the lists.

USAGE   python3 check_types.py [--quick] [--data DIR] [--only N,N,...]
  --quick skips the exact 2-closedness search (d) for n = 13 and 15 (the groups of those degrees are still checked
  for (a)-(c), (e), (f)); the default run checks everything.
RUNTIME see the README fragment (Python 3.9+, standard library only).
Exit code 1 on any failure.
"""
import json
import math
import os
import sys
import time
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_DATA = os.path.join(os.path.dirname(HERE), "data", "isolated_vertices", "types")

FAILED = False


def report(ok, name, text):
    global FAILED
    if not ok:
        FAILED = True
    print(("PASS " if ok else "FAIL ") + name + ": " + text, flush=True)


# ---------------------------------------------------------------- permutations (0-based tuples, p[i] = image of i)
def parse_perm(s, n):
    """Parse cycle notation with points 1..n into a 0-based tuple; raises ValueError on bad input."""
    p = list(range(n))
    seen = set()
    i = 0
    s = s.strip()
    if s == "()":
        return tuple(p)
    while i < len(s):
        if s[i] != "(":
            raise ValueError("bad permutation " + s)
        j = s.index(")", i)
        cyc = [int(x) - 1 for x in s[i + 1:j].split(",")]
        i = j + 1
        if len(cyc) < 1:
            raise ValueError("empty cycle")
        for x in cyc:
            if x < 0 or x >= n or x in seen:
                raise ValueError("point out of range or repeated in " + s)
            seen.add(x)
        for k in range(len(cyc)):
            p[cyc[k]] = cyc[(k + 1) % len(cyc)]
    return tuple(p)


def compose(p, q):
    """First p, then q."""
    return tuple(q[x] for x in p)


def inverse(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


# ---------------------------------------------------------------- Schreier-Sims
class StabChain:
    """Deterministic Schreier-Sims.  base[i], gens[i] = strong generators fixing base[0..i-1], trans[i] = transversal dict."""

    def __init__(self, n, gens):
        self.n = n
        self.ident = tuple(range(n))
        self.base = []
        self.gens = []
        self.trans = []
        self._build([g for g in gens if g != self.ident])

    def _orbit(self, i):
        b = self.base[i]
        tr = {b: self.ident}
        queue = [b]
        for p in queue:
            up = tr[p]
            for s in self.gens[i]:
                q = s[p]
                if q not in tr:
                    tr[q] = compose(up, s)
                    queue.append(q)
        self.trans[i] = tr

    def _sift(self, g, start):
        """Sift g through levels start..; returns (residue, level where it stopped)."""
        i = start
        while i < len(self.base):
            p = g[self.base[i]]
            tr = self.trans[i]
            if p not in tr:
                return g, i
            g = compose(g, inverse(tr[p]))
            i += 1
        return g, i

    def _add(self, g, level):
        """Add g as a strong generator at the levels level..k (k = first level whose base point g moves); level is 0
        unless g is known to fix no base point before it, since g belongs to every G^(j) with j <= k."""
        i = level
        while True:
            if i == len(self.base):
                moved = next(x for x in range(self.n) if g[x] != x)
                self.base.append(moved)
                self.gens.append([])
                self.trans.append({})
            self.gens[i].append(g)
            self._orbit(i)
            if g[self.base[i]] != self.base[i]:
                return i
            i += 1

    def _build(self, gens):
        for g in gens:
            self._add(g, 0)
        i = len(self.base) - 1
        while i >= 0:
            restart = None
            tr = self.trans[i]
            for p in list(tr):
                for s in self.gens[i]:
                    sch = compose(compose(tr[p], s), inverse(tr[s[p]]))
                    if sch == self.ident:
                        continue
                    res, lev = self._sift(sch, i + 1)
                    if res != self.ident:
                        restart = self._add(res, 0)
                        break
                if restart is not None:
                    break
            if restart is not None:
                i = len(self.base) - 1  # restart from the deepest level
            else:
                i -= 1

    def order(self):
        r = 1
        for tr in self.trans:
            r *= len(tr)
        return r


def group_order(n, gens):
    return StabChain(n, gens).order()


# ---------------------------------------------------------------- orbits
def point_orbits(n, gens):
    seen = [False] * n
    orbs = []
    for s in range(n):
        if seen[s]:
            continue
        orb = [s]
        seen[s] = True
        for p in orb:
            for g in gens:
                q = g[p]
                if not seen[q]:
                    seen[q] = True
                    orb.append(q)
        orbs.append(sorted(orb))
    return orbs


def pair_orbit_matrix(n, gens):
    """col[u][v] = index of the orbit of {u,v} (u != v); returns (col, sizes list)."""
    pid = {}
    pairs = []
    for u in range(n):
        for v in range(u + 1, n):
            pid[(u, v)] = len(pairs)
            pairs.append((u, v))
    seen = [-1] * len(pairs)
    sizes = []
    for k in range(len(pairs)):
        if seen[k] >= 0:
            continue
        c = len(sizes)
        seen[k] = c
        orb = [k]
        for x in orb:
            u, v = pairs[x]
            for g in gens:
                a, b = g[u], g[v]
                if a > b:
                    a, b = b, a
                y = pid[(a, b)]
                if seen[y] < 0:
                    seen[y] = c
                    orb.append(y)
        sizes.append(len(orb))
    col = [[-1] * n for _ in range(n)]
    for k, (u, v) in enumerate(pairs):
        col[u][v] = col[v][u] = seen[k]
    return col, sizes


# ---------------------------------------------------------------- color refinement and isomorphism search
def refine_pair(cA, cB, colA, colB):
    """Refine vertex colorings cA of (n, colA) and cB of (n, colB) in lockstep with canonical color names.
    Returns (cA', cB') or None if the two structures are distinguished."""
    n = len(cA)
    k = len(set(cA))
    while True:
        sigA = [(cA[v], tuple(sorted((colA[v][u], cA[u]) for u in range(n) if u != v))) for v in range(n)]
        sigB = [(cB[v], tuple(sorted((colB[v][u], cB[u]) for u in range(n) if u != v))) for v in range(n)]
        if sorted(sigA) != sorted(sigB):
            return None
        names = {s: i for i, s in enumerate(sorted(set(sigA)))}
        nA = [names[s] for s in sigA]
        nB = [names[s] for s in sigB]
        if len(names) == k:
            return nA, nB
        k = len(names)
        cA, cB = nA, nB


def individualize(c, v):
    """Give vertex v a new color (larger than all others)."""
    m = max(c) + 1
    d = list(c)
    d[v] = m
    return d


def iso_search(cA, cB, colA, colB):
    """Find a permutation m (list, m[u] = image of u, A -> B) with cB[m[u]] = cA[u] and colB[m[u]][m[v]] = colA[u][v];
    cA, cB already refined in lockstep.  Returns the permutation as a tuple or None."""
    n = len(cA)
    cells = {}
    for v in range(n):
        cells.setdefault(cA[v], []).append(v)
    if all(len(c) == 1 for c in cells.values()):
        bpos = {cB[v]: v for v in range(n)}
        m = tuple(bpos[cA[u]] for u in range(n))
        for u in range(n):
            for v in range(u + 1, n):
                if colA[u][v] != colB[m[u]][m[v]]:
                    return None
        return m
    col_pick = min((c for c in cells if len(cells[c]) > 1), key=lambda c: (len(cells[c]), c))
    x = cells[col_pick][0]
    ys = [v for v in range(n) if cB[v] == col_pick]
    for y in ys:
        r = refine_pair(individualize(cA, x), individualize(cB, y), colA, colB)
        if r is None:
            continue
        m = iso_search(r[0], r[1], colA, colB)
        if m is not None:
            return m
    return None


def raw_coloring(n, prefix, v=None):
    """Start coloring: prefix vertices get distinct colors 1..len(prefix), v (if given) the next one, others 0."""
    c = [0] * n
    for j, u in enumerate(prefix):
        c[u] = j + 1
    if v is not None:
        c[v] = len(prefix) + 1
    return c


def prefix_coloring(n, col, prefix):
    c = raw_coloring(n, prefix)
    return refine_pair(c, list(c), col, col)[0]


def aut_group_order(n, col, chain):
    """Order of the automorphism group of the complete graph on n vertices with edge colors col (symmetric matrix).
    chain is a StabChain of a subgroup K of Aut (K preserves col); its base and strong generators speed up the search."""
    order = 1
    prefix = []
    idx = 0
    while True:
        cP = prefix_coloring(n, col, prefix)
        if len(set(cP)) == n:
            return order
        if idx < len(chain.base):
            b = chain.base[idx]
            known = list(chain.gens[idx])
        else:
            cells = {}
            for v in range(n):
                cells.setdefault(cP[v], []).append(v)
            cc = min((c for c in cells if len(cells[c]) > 1), key=lambda c: (len(cells[c]), c))
            b = cells[cc][0]
            known = []
        found = []
        cell = [w for w in range(n) if cP[w] == cP[b]]
        orbit = {b}

        def close_orbit():
            queue = list(orbit)
            for p in queue:
                for g in known + found:
                    q = g[p]
                    if q not in orbit:
                        orbit.add(q)
                        queue.append(q)

        close_orbit()
        for w in cell:
            if w in orbit:
                continue
            r = refine_pair(raw_coloring(n, prefix, b), raw_coloring(n, prefix, w), col, col)
            if r is None:
                continue
            m = iso_search(r[0], r[1], col, col)
            if m is not None:
                found.append(m)
                close_orbit()
        order *= len(orbit)
        prefix.append(b)
        idx += 1


# ---------------------------------------------------------------- conjugacy of 2-closed groups
def color_invariants(n, col, sizes):
    """Per color class: (size, sorted tuple of vertex degrees in that class)."""
    inv = []
    for c in range(len(sizes)):
        degs = sorted(sum(1 for u in range(n) if u != v and col[v][u] == c) for v in range(n))
        inv.append((sizes[c], tuple(degs)))
    return inv


def conjugate_closed(n, col1, sz1, col2, sz2, limit=200000):
    """Exact test: is there a permutation of the vertices mapping the partition of the pairs given by col1 onto that given
    by col2 (as partitions, colors may be renamed)?  Enumerates the renamings that respect the color invariants."""
    inv1 = color_invariants(n, col1, sz1)
    inv2 = color_invariants(n, col2, sz2)
    if sorted(inv1) != sorted(inv2):
        return False
    groups = {}
    for c, iv in enumerate(inv2):
        groups.setdefault(iv, []).append(c)
    keys = sorted(set(inv1))
    pos1 = {iv: [c for c in range(len(sz1)) if inv1[c] == iv] for iv in keys}
    # enumerate bijections color of K1 -> color of K2 within each invariant class
    choices = []
    for iv in keys:
        choices.append((pos1[iv], list(permutations(groups[iv]))))
    total = 1
    for _, perms in choices:
        total *= len(perms)
    if total > limit:
        raise RuntimeError("too many color renamings (%d) for an exact conjugacy test" % total)

    def rec(i, mapping):
        if i == len(choices):
            relabel = [0] * len(sz1)
            for c1, c2 in mapping.items():
                relabel[c1] = c2
            # col1 renamed so that color c1 becomes c2; compare with col2 under an isomorphism
            colA = [[(relabel[col1[u][v]] if u != v else -1) for v in range(n)] for u in range(n)]
            r = refine_pair([0] * n, [0] * n, colA, col2)
            if r is None:
                return False
            return iso_search(r[0], r[1], colA, col2) is not None
        cs, perms = choices[i]
        for pm in perms:
            m2 = dict(mapping)
            for c1, c2 in zip(cs, pm):
                m2[c1] = c2
            if rec(i + 1, m2):
                return True
        return False

    return rec(0, {})


# ---------------------------------------------------------------- reading data
def read_types(path, n):
    rows = []
    with open(path) as f:
        for ln, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            fld = line.split("\t")
            if len(fld) != 5:
                raise ValueError("%s line %d: expected 5 fields, found %d" % (path, ln, len(fld)))
            idx, order = int(fld[0]), int(fld[1])
            po = [int(x) for x in fld[2].split(",")]
            qo = [int(x) for x in fld[3].split(",")]
            gens = [parse_perm(t, n) for t in fld[4].split(" ")]
            rows.append({"index": idx, "order": order, "po": po, "qo": qo, "gens": gens, "line": ln})
    return rows


def check_degree(n, claim, data_dir, quick, label_all_pass):
    ok_all = True
    t0 = time.time()
    path = os.path.join(data_dir, "types_n%d.txt" % n)
    try:
        rows = read_types(path, n)
    except (OSError, ValueError) as e:
        report(False, "n%d-read" % n, str(e))
        return
    fact = math.factorial(n)
    bound = claim["bound"]
    big = max([bound] + ([claim["extra_bound"]] if claim.get("extra_bound") else []))
    seen_keys = []
    bad = []
    for r in rows:
        K = StabChain(n, r["gens"])
        o = K.order()
        r["chain"] = K
        r["order_own"] = o
        # (a), (b)
        if o != r["order"]:
            bad.append("line %d: order %d recomputed %d" % (r["line"], r["order"], o))
        if fact % o != 0 or fact // o != r["index"]:
            bad.append("line %d: index %d but n!/|K| = %s" % (r["line"], r["index"], fact / o))
        if fact // o > big:
            bad.append("line %d: index %d above the bound %d" % (r["line"], fact // o, big))
        # (c)
        orbs = point_orbits(n, r["gens"])
        r["porbs"] = orbs
        po = sorted(len(x) for x in orbs)
        col, qs = pair_orbit_matrix(n, r["gens"])
        r["col"] = col
        r["qs"] = sorted(qs)
        r["qsizes"] = qs
        if po != r["po"]:
            bad.append("line %d: point orbit sizes %s recomputed %s" % (r["line"], r["po"], po))
        if sorted(qs) != r["qo"]:
            bad.append("line %d: pair orbit sizes %s recomputed %s" % (r["line"], r["qo"], sorted(qs)))
    report(not bad, "n%d-orders" % n,
           "%d groups; |K| by own Schreier-Sims, index = n!/|K| <= %d, orbit sizes on points and pairs agree with the file"
           % (len(rows), big) + ("" if not bad else "; " + "; ".join(bad[:5])))
    ok_all = ok_all and not bad

    # (d) 2-closedness
    if quick and n >= 13:
        print("SKIPPED n%d-closed: --quick" % n)
    else:
        bad = []
        t1 = time.time()
        slowest = 0.0
        for r in rows:
            ts = time.time()
            a = aut_group_order(n, r["col"], r["chain"])
            slowest = max(slowest, time.time() - ts)
            r["aut"] = a
            if a != r["order_own"]:
                bad.append("line %d: |Aut of pair-orbit coloring| = %d but |K| = %d" % (r["line"], a, r["order_own"]))
        report(not bad, "n%d-closed" % n,
               "all %d groups are 2-closed: the stabilizer in S_%d of the pair-orbit partition has order |K| (own search, %.1f s, slowest group %.1f s)"
               % (len(rows), n, time.time() - t1, slowest) + ("" if not bad else "; " + "; ".join(bad[:5])))

    # negative control of the 2-closedness search: the even subgroup K+ of a group K with an odd element has index 2 in K;
    # whenever K+ has the same pair orbits as K, the search must return |K| = 2|K+| (K+ is not 2-closed)
    if not (quick and n >= 13):
        bad = []
        ndet = 0
        nodd = 0
        for r in rows:
            gens = r["gens"]

            def parity(p):
                seen = [False] * n
                par = 0
                for i in range(n):
                    if not seen[i]:
                        j, ln = i, 0
                        while not seen[j]:
                            seen[j] = True
                            j = p[j]
                            ln += 1
                        par ^= (ln - 1) & 1
                return par

            odd = [g for g in gens if parity(g)]
            if not odd:
                continue
            nodd += 1
            o0 = odd[0]
            o0i = inverse(o0)
            ev = [g for g in gens if not parity(g)]
            ev += [compose(o0, g) for g in odd[1:]] + [compose(g, o0i) for g in odd[1:]] + [compose(o0, o0)]
            ev += [compose(compose(o0, g), o0i) for g in gens if not parity(g)]
            ev = [g for g in ev if g != tuple(range(n))]
            kp = StabChain(n, ev)
            if kp.order() * 2 != r["order_own"]:
                bad.append("line %d: even subgroup has order %d, expected %d" % (r["line"], kp.order(), r["order_own"] // 2))
                continue
            colp, qsp = pair_orbit_matrix(n, ev)
            ap = aut_group_order(n, colp, kp)
            if ap % kp.order() != 0:
                bad.append("line %d: |Aut| = %d is not a multiple of |K+| = %d" % (r["line"], ap, kp.order()))
            if sorted(qsp) == r["qs"]:
                if ap != r["order_own"]:
                    bad.append("line %d: K+ has the pair orbits of K but the search returned %d, not %d" % (r["line"], ap, r["order_own"]))
                else:
                    ndet += 1
        if nodd and ndet == 0:
            bad.append("no group gave a detected non-closed even subgroup")
        report(not bad, "n%d-closed-control" % n,
               "%d of the %d groups have an odd element; for the index-2 even subgroup the search returned |Aut| = |K| = 2|K+| (not 2-closed) in %d cases"
               % (nodd, len(rows), ndet) + ("" if not bad else "; " + "; ".join(bad[:5])))

    # (e) pairwise non-conjugate
    sig = {}
    for r in rows:
        sig.setdefault((r["order_own"], tuple(r["po"]), tuple(r["qs"])), []).append(r)
    ties = [v for v in sig.values() if len(v) > 1]
    npairs = 0
    bad = []
    for grp in ties:
        for i in range(len(grp)):
            for j in range(i + 1, len(grp)):
                npairs += 1
                a, b = grp[i], grp[j]
                try:
                    c = conjugate_closed(n, a["col"], a["qsizes"], b["col"], b["qsizes"])
                except RuntimeError as e:
                    bad.append(str(e))
                    continue
                if c:
                    bad.append("lines %d and %d are conjugate" % (a["line"], b["line"]))
    report(not bad, "n%d-nonconj" % n,
           "%d listed classes: %d distinct (order, point-orbit sizes, pair-orbit sizes) signatures; %d pairs share a signature and each was separated by an exact edge-colored-graph isomorphism search (not conjugate)"
           % (len(rows), len(sig), npairs) + ("" if not bad else "; " + "; ".join(bad[:5])))

    # positive control of the conjugacy test: a conjugate copy must be recognized as conjugate
    bad = []
    rev = tuple(range(n - 1, -1, -1))
    for r in rows:
        gens2 = [tuple(rev[g[rev[x]]] for x in range(n)) for g in r["gens"]]
        col2, qs2 = pair_orbit_matrix(n, gens2)
        if not conjugate_closed(n, r["col"], r["qsizes"], col2, qs2):
            bad.append("line %d: a conjugate copy was not recognized" % r["line"])
    report(not bad, "n%d-conjtest-control" % n,
           "the conjugacy test recognizes the image of each of the %d groups under the relabeling i -> %d-i" % (len(rows), n + 1)
           + ("" if not bad else "; " + "; ".join(bad[:5])))

    # (f) claims
    idxs = sorted(r["index"] for r in rows)
    main = sorted(i for i in idxs if i <= bound)
    extra = sorted(i for i in idxs if i > bound)
    bad = []
    if claim.get("indices") is not None:
        if main != sorted(claim["indices"]):
            bad.append("indices of the data (index <= %d) %s differ from the note's %s" % (bound, main, sorted(claim["indices"])))
    if claim.get("reference_indices") is not None:
        if main != sorted(claim["reference_indices"]):
            bad.append("indices of the data (index <= %d) %s differ from the reference list %s" % (bound, main, sorted(claim["reference_indices"])))
    if claim.get("classes") is not None:
        if len(main) != claim["classes"]:
            bad.append("%d classes in the data, the note says %d" % (len(main), claim["classes"]))
    if claim.get("extra_indices") is not None:
        if extra != sorted(claim["extra_indices"]):
            bad.append("indices above the bound %s differ from %s" % (extra, claim["extra_indices"]))
    elif extra:
        bad.append("unexpected indices above the bound: %s" % extra)
    for m in claim.get("mentioned", []):
        if m not in idxs:
            bad.append("the note uses a type of index %d which is not in the data" % m)
    ar = claim.get("no_index_in")
    if ar:
        lo, hi = ar
        hit = [i for i in idxs if lo <= i <= hi]
        if hit:
            bad.append("indices %s inside the range [%d,%d] that the note says is empty" % (hit, lo, hi))
    if claim.get("indices") is not None:
        stated = "equal to the indices stated by the note"
    elif claim.get("reference_indices") is not None:
        stated = "the note states no index list; equal to the frozen reference list of indices"
    else:
        stated = "the note states no index list"
    report(not bad, "n%d-claims" % n,
           "%d classes of index <= %d, indices %s%s (%s)"
           % (len(main), bound, main if len(main) <= 30 else str(main[:30]) + "...",
              (" and %s above the bound" % extra) if extra else "", stated) + ("" if not bad else "; " + "; ".join(bad)))

    # odd-n lemma
    if claim.get("lemma_odd"):
        k = (n - 1) // 2
        bad = []
        nexc = 0
        for r in rows:
            gens = r["gens"]
            ok = False
            # exceptional type Sym(Y) x Sym(V-Y), |Y| = k: orbits k and k+1 and order k!(k+1)!
            if sorted(len(x) for x in r["porbs"]) == [k, k + 1] and r["order_own"] == math.factorial(k) * math.factorial(k + 1):
                nexc += 1
                continue
            for O in r["porbs"]:
                if len(O) < k + 2:
                    continue
                pos = {p: i for i, p in enumerate(O)}
                res = [tuple(pos[g[p]] for p in O) for g in gens]
                if group_order(len(O), res) == math.factorial(len(O)):
                    ok = True
                    break
            if not ok:
                bad.append("line %d (index %d) has no orbit of size >= %d inducing the full symmetric group" % (r["line"], r["index"], k + 2))
        if nexc != 1:
            bad.append("the type Sym(Y) x Sym(V-Y) occurs %d times (expected once)" % nexc)
        report(not bad, "n%d-lemma" % n,
               "every listed type other than Sym(%d) x Sym(%d) (one class, index %d) has a point orbit O with |O| >= %d inducing Sym(O)"
               % (k, k + 1, math.comb(n, k), k + 2) + ("" if not bad else "; " + "; ".join(bad[:5])))
    print("  (n=%d done in %.1f s)" % (n, time.time() - t0), flush=True)


def main():
    argv = sys.argv[1:]
    quick = "--quick" in argv
    data_dir = DEFAULT_DATA
    only = None
    if "--data" in argv:
        data_dir = argv[argv.index("--data") + 1]
    if "--only" in argv:
        only = [int(x) for x in argv[argv.index("--only") + 1].split(",")]
    try:
        with open(os.path.join(data_dir, "claims.json")) as f:
            claims = json.load(f)["claims"]
    except (OSError, ValueError, KeyError) as e:
        report(False, "claims", "cannot read claims.json: %s" % e)
        print("FAILED")
        sys.exit(1)
    for claim in claims:
        if only and claim["n"] not in only:
            continue
        check_degree(claim["n"], claim, data_dir, quick, True)
    print("ALL PASS" if not FAILED else "FAILED")
    sys.exit(1 if FAILED else 0)


if __name__ == "__main__":
    main()
