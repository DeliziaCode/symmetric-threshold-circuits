"""STAGES 1-3 of the eight-vertex lower bound of the note (companion of check_small8.py, which holds the data classes and the
dichotomy enumerator and calls run() below).  Needs numpy.

The claim: no S_8-symmetric THR o THR circuit with 162 bottom gates (one orbit each of the gate types D, S, V, F and no edge-count
gate) computes the parity of the number of isolated vertices.  A circuit is described, slice by slice (a slice = the graphs with m
edges), by one CUT per gate type (the profile values where the gate fires); on the slices 0..11 the cuts of a type come from one
halfspace of the profile space.  A FOOLING POINT for chosen cuts on a set of slices is a vector y >= 0, y != 0 on the classes of
those slices with (B) sum s_G y_G = 0 and (T) sum s_G y_G N^T(G) = 0 for T = D, S, V, F, N^T(G) the number of gates of type T that
fire at G; the chosen cuts are then not those of a circuit.  The proof is a funnel on the cuts restricted to the slices MS = 5..11
(a "signature"); every statement below is derived by THIS program from its own enumeration of all halfspace dichotomies:
  STAGE 1  pairs (D, S) of signatures, F and V "whole" (every F and V value balanced per slice).  A (D, S) pair is FOOLED on a slice
           if 0 lies in the convex hull of the 2-vectors (D image, S image) of the exact points of the slice's pool (points of the
           slice with per-slice balance and all F and V values balanced); the pair survives the slice test when it is not.  The
           candidate pairs are those that survive every slice; they are grouped by global complement (complementing a gate on all
           slices negates its images) and one representative per class gets the same hull test over the pool points of all slices.
           What is left: the ALIVE pairs, and their classes (6,342, one representative each).
  STAGE 2  V single, F whole.  For each of the 6,342 pairs, a depth-first search over the V signatures by slices 5..11: a node
           (V cut fixed on the first l slices, V whole on the others) is PRUNED when 0 lies in the convex hull of at most 4 exact
           pool points' 3-vectors (D, S, V images; the data names the points); an unpruned leaf needs an exact fooling point of the
           whole system (data) or it is ALIVE.  What is left: the ALIVE triples (D, S, V): 4,330.
  STAGE 3  F single.  For each triple, slice by slice (a fixed order), the canonical F cuts fooled by exact SAMPLES (points of the
           slice with D = S = V = 0 total, the other slices contributing pool points; two samples whose F images straddle 0 fool
           the cut, because a positive combination of the two has F image 0): the F signatures with a fooled cut on some slice are
           out; each remaining (triple, F signature) candidate needs one exact global fooling point (data; its support, at most 6 classes, is checked)
           or it is a SURVIVOR: 808 (survivors.json); stage 4 (check_small8.py) excludes them.
What the data holds: pools (exact points), pruning references, leaf points, samples and global points; how they were found does
not matter, each is verified in integers here.  Taken on trust: the enumeration's completeness (tested in check_small8.py), numpy.
"""
import os, sys, json, gzip, time, itertools
import numpy as np

MS = list(range(5, 12))
ORDER3 = [8, 7, 9, 6, 10, 5, 11]
TYPES = "DSVF"


def jl(path):
    with gzip.open(path, "rt") as f:
        return [json.loads(ln) for ln in f]


def jgz(path):
    with gzip.open(path, "rt") as f:
        return json.load(f)


# ----------------------------------------------------------------------------------------------- exact helpers
def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def zero_in_hull_2d(P):
    """P: list of integer 2-vectors.  Returns True only with a VERIFIED witness (<= 3 vectors, nonnegative integer coefficients, not
    all 0, exact sum 0).  Complete (finds a witness whenever 0 is in the hull)."""
    nz = []
    for i, p in enumerate(P):
        if p[0] == 0 and p[1] == 0:
            return True
        nz.append(i)
    if not nz:
        return False
    i0 = nz[0]; p0 = P[i0]
    L = []; R = []
    for j in nz[1:]:
        c = cross(p0, P[j])
        if c > 0:
            L.append(j)
        elif c < 0:
            R.append(j)
        elif p0[0] * P[j][0] + p0[1] * P[j][1] < 0:      # opposite along a line
            a = abs(P[j][0]) + abs(P[j][1]); b = abs(p0[0]) + abs(p0[1])
            return a * p0[0] + b * P[j][0] == 0 and a * p0[1] + b * P[j][1] == 0
    if not L or not R:
        return False
    jm = L[0]
    for j in L[1:]:
        if cross(P[jm], P[j]) > 0:
            jm = j
    km = R[0]
    for k in R[1:]:
        if cross(P[km], P[k]) < 0:
            km = k
    return tri_witness(P[i0], P[jm], P[km])


def tri_witness(a, b, c):
    la, lb, lc = cross(b, c), cross(c, a), cross(a, b)      # la a + lb b + lc c = 0 identically
    if (la >= 0 and lb >= 0 and lc >= 0) or (la <= 0 and lb <= 0 and lc <= 0):
        if (la, lb, lc) != (0, 0, 0):
            return (la * a[0] + lb * b[0] + lc * c[0] == 0) and (la * a[1] + lb * b[1] + lc * c[1] == 0)
    return False


def zero_in_hull_fast(xa, xb, fa, fb):
    """xa, xb: exact integer sequences; fa, fb: their float copies (numpy).  Float-guided search for a triple, verified exactly;
    falls back to the exact search over all points."""
    nrm = np.hypot(fa, fb)
    if (nrm == 0).any():
        return True
    i0 = int(np.argmax(nrm))
    th = np.arctan2(fa[i0] * fb - fb[i0] * fa, fa[i0] * fa + fb[i0] * fb)
    for _ in range(1):
        pos = np.nonzero(th > 1e-12)[0]; neg = np.nonzero(th < -1e-12)[0]
        if len(pos) and len(neg):
            j = int(pos[np.argmax(th[pos])]); k = int(neg[np.argmin(th[neg])])
            if tri_witness((xa[i0], xb[i0]), (xa[j], xb[j]), (xa[k], xb[k])):
                return True
    return zero_in_hull_2d(list(zip(xa, xb)))


def zero_in_conv3(Q):
    """exact: is 0 in the convex hull of the integer 3-vectors Q (a few)?  Checks the circuits (minimal dependent subsets) by
    integer elimination; True only with an explicit nonnegative nonzero combination equal to 0."""
    from fractions import Fraction
    k = len(Q)
    for s in range(k, 0, -1):
        for sub in itertools.combinations(range(k), s):
            cols = [Q[i] for i in sub]
            rows = [[Fraction(int(c[t])) for c in cols] for t in range(3)]
            piv = []; r = 0
            for c in range(s):
                p = next((i for i in range(r, 3) if rows[i][c] != 0), None)
                if p is None:
                    continue
                rows[r], rows[p] = rows[p], rows[r]
                inv = 1 / rows[r][c]; rows[r] = [x * inv for x in rows[r]]
                for i in range(3):
                    if i != r and rows[i][c] != 0:
                        f = rows[i][c]; rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
                piv.append(c); r += 1
            if r != s - 1:
                continue
            free = next(c for c in range(s) if c not in piv)
            lam = [Fraction(0)] * s; lam[free] = Fraction(1)
            for i, c in enumerate(piv):
                lam[c] = -rows[i][free]
            if all(x >= 0 for x in lam) or all(x <= 0 for x in lam):
                if any(x != 0 for x in lam) and all(sum(l * int(c[t]) for l, c in zip(lam, cols)) == 0 for t in range(3)):
                    return True
    return False


# ----------------------------------------------------------------------------------------------- tables derived from the enumeration
class Tables:
    """per type: the cuts (masks) on every slice 5..11 derived from the signature keys, the signature rows (ids), complements."""
    def __init__(self, D, layouts, sigs):
        self.D, self.Ly = D, layouts
        self.masks = {}; self.idmap = {}; self.sig = {}
        for T in TYPES:
            Ly = layouts[T]
            keys = list(sigs[T])
            cols = []
            for m in MS:
                sh = Ly.off[m] - Ly.off[5]; wd = (1 << Ly.ks[m]) - 1
                lst = [(k >> sh) & wd for k in keys]
                ms_ = sorted(set(lst))
                self.masks[T, m] = ms_
                self.idmap[T, m] = {mk: i for i, mk in enumerate(ms_)}
                idm = self.idmap[T, m]
                cols.append(np.fromiter((idm[x] for x in lst), dtype=np.int64, count=len(lst)))
            A = np.stack(cols, 1)
            order = np.lexsort(tuple(A[:, c] for c in range(6, -1, -1)))
            self.sig[T] = A[order]
        self.full = {(T, m): (1 << layouts[T].ks[m]) - 1 for T in TYPES for m in MS}
        self.comp = {(T, m): np.array([self.idmap[T, m][self.full[T, m] ^ mk] for mk in self.masks[T, m]], dtype=np.int64)
                     for T in TYPES for m in MS}
        for T in TYPES:
            for m in MS:
                # a complement of a cut is a cut; canonical = the cut not containing the slice's first point
                assert all(self.full[T, m] ^ mk in self.idmap[T, m] for mk in self.masks[T, m])
        self.can = {}
        for T in TYPES:
            for m in MS:
                self.can[T, m] = np.array([i if not (mk & 1) else self.comp[T, m][i] for i, mk in enumerate(self.masks[T, m])], dtype=np.int64)
        self._ind = {}

    def ind(self, T, m):
        """npts x ncuts 0/1 matrix: profile point p in cut."""
        key = (T, m)
        if key not in self._ind:
            ks = self.Ly[T].ks[m]
            M = np.zeros((ks, len(self.masks[T, m])), dtype=np.int64)
            for j, mk in enumerate(self.masks[T, m]):
                for p in range(ks):
                    if (mk >> p) & 1:
                        M[p, j] = 1
            self._ind[key] = M
        return self._ind[key]


def prof(D, T, m, pt):
    """exact profile of a point of slice m: for each profile point p of type T on the slice, sum s_G w_G L_T[G, p] (python ints)."""
    cols = D.pts[T, m]
    acc = np.zeros(len(cols), dtype=object)
    for g, w in pt:
        acc = acc + D.L[T][g, cols].astype(object) * (int(D.sgn[g]) * int(w))
    return acc


def point_ok(D, m, pt, whole):
    """pt = [[class, w], ...] of slice m: classes distinct, in slice m, w positive integers, sum s w = 0 (balance), every value of
    each type in 'whole' balanced (profile 0)."""
    seen = set(); bal = 0
    for g, w in pt:
        if not (isinstance(g, int) and isinstance(w, int)) or w <= 0 or g in seen or not (0 <= g < D.n) or int(D.m[g]) != m:
            return False
        seen.add(g); bal += int(D.sgn[g]) * w
    if not pt or bal != 0:
        return False
    for T in whole:
        if any(x != 0 for x in prof(D, T, m, pt)):
            return False
    return True


# ----------------------------------------------------------------------------------------------- stages
def stage1(D, TB, data, report):
    t0 = time.time()
    pools = {m: data["pools1"][str(m)] for m in MS}
    bad = sum(0 if point_ok(D, m, p, "FV") else 1 for m in MS for p in pools[m])
    npool = sum(len(pools[m]) for m in MS)
    report(bad == 0 and npool == data["manifest"]["stage1_pool_points"], "stage1-pool-points",
           "%d exact pool points on slices 5..11 (%s per slice; manifest %d), %d fail (y > 0, balance, F and V whole)" %
           (npool, ", ".join(str(len(pools[m])) for m in MS), data["manifest"]["stage1_pool_points"], bad))
    PR = {(T, m): np.array([prof(D, T, m, p) for p in pools[m]], dtype=object).reshape(len(pools[m]), len(D.pts[T, m])) for T in "DS" for m in MS}
    IM = {}; FL = {}
    for T in "DS":
        for m in MS:
            IM[T, m] = PR[T, m].dot(TB.ind(T, m))                  # K x all cuts, exact (object)
            FL[T, m] = IM[T, m].astype(float)
    # per-slice alive tables over canonical cuts
    AP = {}; perslice = []
    for m in MS:
        cD = [i for i, mk in enumerate(TB.masks["D", m]) if not (mk & 1)]
        cS = [j for j, mk in enumerate(TB.masks["S", m]) if not (mk & 1)]
        tab = np.zeros((len(TB.masks["D", m]), len(TB.masks["S", m])), dtype=bool)
        fD, fS = FL["D", m], FL["S", m]
        for i in cD:
            a = fD[:, i][:, None]; b = fS[:, cS]
            zero = ((a == 0) & (b == 0)).any(0)
            ang = np.sort(np.arctan2(b, a), axis=0)
            gap = np.maximum(np.diff(ang, axis=0).max(0) if len(ang) > 1 else 0, ang[0] + 2 * np.pi - ang[-1])
            maybe = zero | (gap <= np.pi + 1e-7)
            for jj in np.nonzero(~maybe)[0]:
                tab[i, cS[jj]] = True
            for jj in np.nonzero(maybe & ~zero)[0]:
                j = cS[jj]
                if not zero_in_hull_fast(list(IM["D", m][:, i]), list(IM["S", m][:, j]), fD[:, i], fS[:, j]):
                    tab[i, j] = True
        AP[m] = tab; perslice.append(int(tab.sum()))
    report(True, "stage1-slice-tables", "canonical (D, S) cut pairs not fooled by a pool of the slice, slices 5..11: %s (expected %s)" %
           (perslice, data["manifest"]["stage1_slice_alive"]))
    report(perslice == data["manifest"]["stage1_slice_alive"], "stage1-slice-counts", "per-slice alive counts equal the manifest")
    # candidates
    sigD, sigS = TB.sig["D"], TB.sig["S"]
    okD = np.ones(len(sigD), dtype=bool); okS = np.ones(len(sigS), dtype=bool)
    for c, m in enumerate(MS):
        okD &= AP[m].any(1)[TB.can["D", m][sigD[:, c]]]
        okS &= AP[m].any(0)[TB.can["S", m][sigS[:, c]]]
    kD, kS = sigD[okD], sigS[okS]
    cSc = np.stack([TB.can["S", m][kS[:, c]] for c, m in enumerate(MS)], 1)
    cand = []
    for a, sd in enumerate(kD):
        ok = np.ones(len(kS), dtype=bool)
        for c, m in enumerate(MS):
            ok &= AP[m][TB.can["D", m][sd[c]], cSc[:, c]]
        cand += [(a, int(b)) for b in np.nonzero(ok)[0]]
    report(len(cand) == data["manifest"]["stage1_candidates"], "stage1-candidates", "D signatures %d of %d, S signatures %d of %d, candidate pairs %d (manifest %d)" %
           (len(kD), len(sigD), len(kS), len(sigS), len(cand), data["manifest"]["stage1_candidates"]))
    classes = {}
    for a, b in cand:
        sd = tuple(int(x) for x in kD[a]); ss = tuple(int(x) for x in kS[b])
        gd = tuple(int(TB.comp["D", m][sd[c]]) for c, m in enumerate(MS)); gs = tuple(int(TB.comp["S", m][ss[c]]) for c, m in enumerate(MS))
        rep = min((sd, ss), (gd, ss), (sd, gs), (gd, gs))
        classes.setdefault(rep, []).append((sd, ss))
    # multi-slice hull test, one representative per class
    alive = []; nf = 0
    for rep in classes:
        sd, ss = rep
        fa = np.concatenate([FL["D", m][:, sd[c]] for c, m in enumerate(MS)]); fb = np.concatenate([FL["S", m][:, ss[c]] for c, m in enumerate(MS)])
        ang = np.sort(np.arctan2(fb, fa))
        gap = np.diff(np.r_[ang, ang[0] + 2 * np.pi]).max()
        if ((fa == 0) & (fb == 0)).any() or gap <= np.pi + 1e-9:
            xa = [x for c, m in enumerate(MS) for x in IM["D", m][:, sd[c]]]; xb = [x for c, m in enumerate(MS) for x in IM["S", m][:, ss[c]]]
            if zero_in_hull_fast(xa, xb, fa, fb):
                nf += 1; continue
        alive.append(rep)
    npairs = sum(len(classes[r]) for r in alive)
    mf = data["manifest"]
    report(True, "stage1-classes", "%d classes of candidate pairs under global complement, %d fooled by an exact hull witness over the pool points of slices 5..11, %d ALIVE "
           "(%d pairs); manifest %d / %d / %d / %d" % (len(classes), nf, len(alive), npairs, mf["stage1_classes"], mf["stage1_classes_fooled"], mf["stage1_alive_classes"], mf["stage1_alive_pairs"]))
    ok = (len(classes), nf, len(alive), npairs) == (mf["stage1_classes"], mf["stage1_classes_fooled"], mf["stage1_alive_classes"], mf["stage1_alive_pairs"])
    report(ok, "stage1-counts", "derived counts equal the manifest")
    reps = sorted(alive)
    mk = lambda rep: [[TB.masks["D", m][rep[0][c]] for c, m in enumerate(MS)], [TB.masks["S", m][rep[1][c]] for c, m in enumerate(MS)]]
    shipped = data["pairs"]
    report([mk(r) for r in reps] == shipped, "stage1-pairs", "the %d ALIVE class representatives (sorted) are the pairs of stage2_pairs.json" % len(reps))
    print("  (stage 1: %.0f s)" % (time.time() - t0)); sys.stdout.flush()
    return reps, pools


class Stage2:
    """the tables and the replay of stage 2 (one pair at a time, so that the mutation tests can replay a single pair)."""
    def __init__(self, D, TB, data, reps, pools1, report, cutcache):
        self.D, self.TB, self.reps, self.cutcache = D, TB, reps, cutcache
        P2 = data["pools2"]
        self.F = {m: P2["F"][str(m)] for m in MS}
        FVsel = {m: P2["FV"][str(m)] for m in MS}
        self.FV = {m: [pools1[m][i] for i in FVsel[m]] for m in MS}
        bad = sum(0 if point_ok(D, m, p, "F") else 1 for m in MS for p in self.F[m]) + \
            sum(0 if point_ok(D, m, p, "FV") else 1 for m in MS for p in self.FV[m])
        report(bad == 0, "stage2-pool-points", "%d F-pool points and %d FV-pool points (slices 5..11), %d fail" %
               (sum(len(self.F[m]) for m in MS), sum(len(self.FV[m]) for m in MS), bad))
        # image tables: rows = F points then FV points, columns = all cuts (exact); the V image of an FV point is 0 (V whole, verified)
        self.TBL = {}
        for c, m in enumerate(MS):
            for T in "DSV":
                rowsF = np.array([prof(D, T, m, p) for p in self.F[m]], dtype=object).reshape(len(self.F[m]), len(D.pts[T, m]))
                rowsV = np.array([prof(D, T, m, p) for p in self.FV[m]], dtype=object).reshape(len(self.FV[m]), len(D.pts[T, m]))
                self.TBL[T, c] = np.vstack([rowsF, rowsV]).dot(TB.ind(T, m))
        self.nF = {m: len(self.F[m]) for m in MS}
        # V signatures: one per complement pair (the first slice's cut does not contain the first point), sorted by masks
        sv = TB.sig["V"]
        sv = sv[np.array([not (TB.masks["V", 5][i] & 1) for i in sv[:, 0]])]
        order = sorted(range(len(sv)), key=lambda i: tuple(TB.masks["V", m][sv[i, c]] for c, m in enumerate(MS)))
        self.sv = sv[order]
        report(len(self.sv) == data["manifest"]["stage2_vsigs"], "stage2-vsigs", "%d V signatures (one per complement pair), manifest %d" %
               (len(self.sv), data["manifest"]["stage2_vsigs"]))
        W = data["wit"]
        self.wit = {}
        for p, l, r, refs in zip(W["pair"].tolist(), W["lev"].tolist(), W["row"].tolist(), W["refs"].tolist()):
            self.wit[(p, l, r)] = [x for x in refs if x != 65535]
        report(len(self.wit) == len(W["pair"]), "stage2-witness-keys", "%d pruning records, all node names distinct" % len(self.wit))
        self.leaves = {(ln["p"], ln["r"]): ln["y"] for ln in data["leaves"]}
        report(len(self.leaves) == len(data["leaves"]), "stage2-leaf-keys", "%d leaf records, all keys distinct" % len(self.leaves))

    def witness_ok(self, ip, lev, a, refs):
        TB, sv = self.TB, self.sv
        sd, ss = self.reps[ip]
        Q = []
        for code in refs:
            c, rr = divmod(code, 256)
            if c >= 7:
                return False
            m = MS[c]
            isF = rr < 128
            if isF != (c < lev):                       # F points are valid on the slices with V fixed, FV points on the others
                return False
            if (isF and rr >= self.nF[m]) or (not isF and rr - 128 >= len(self.FV[m])):
                return False
            row = rr if isF else self.nF[m] + rr - 128
            vimg = int(self.TBL["V", c][row, sv[a, c]]) if isF else 0
            Q.append((int(self.TBL["D", c][row, sd[c]]), int(self.TBL["S", c][row, ss[c]]), vimg))
        return bool(Q) and zero_in_conv3(Q)

    def walk(self, ip, wit=None, leaves=None):
        """replay the search of pair ip.  returns dict(nodes, pruned, leaf_ok, fail, alive [rows], used_w, used_l)."""
        wit = self.wit if wit is None else wit
        leaves = self.leaves if leaves is None else leaves
        D, TB, sv = self.D, self.TB, self.sv
        sd, ss = self.reps[ip]
        r = dict(nodes=0, pruned=0, leaf_ok=0, fail=0, alive=[], used_w=0, used_l=0)
        stack = []
        i = 0
        while i < len(sv):
            j = i
            while j < len(sv) and sv[j, 0] == sv[i, 0]:
                j += 1
            stack.append((1, i, j)); i = j
        while stack:
            lev, a, b = stack.pop()
            r["nodes"] += 1
            refs = wit.get((ip, lev, a))
            if refs is not None:
                if self.witness_ok(ip, lev, a, refs):
                    r["pruned"] += 1; r["used_w"] += 1
                else:
                    r["fail"] += 1
                continue
            if lev == 7:
                y = leaves.get((ip, a))
                if y is None:
                    r["alive"].append(a)
                elif leaf_point_ok(D, TB, sd, ss, [int(sv[a, c]) for c in range(7)], y, self.cutcache):
                    r["leaf_ok"] += 1; r["used_l"] += 1
                else:
                    r["fail"] += 1
                continue
            col = sv[a:b, lev]
            i = 0
            while i < len(col):
                j = i
                while j < len(col) and col[j] == col[i]:
                    j += 1
                stack.append((lev + 1, a + i, a + j)); i = j
        return r


def leaf_point_ok(D, TB, sd, ss, sv, y, cutcache):
    """fooling point of the F-whole system on slices 5..11: y > 0, per-slice balance, F whole per slice, D = S = V = 0 with the
    true cuts (summed over the slices)."""
    seen = set(); bal = {m: 0 for m in MS}; sums = [0, 0, 0]
    byslice = {m: [] for m in MS}
    for g, w in y:
        if not (isinstance(g, int) and isinstance(w, int)) or w <= 0 or g in seen or not (0 <= g < D.n):
            return False
        seen.add(g); m = int(D.m[g])
        if m not in bal:
            return False
        bal[m] += int(D.sgn[g]) * w; byslice[m].append((g, w))
        c = MS.index(m); li = D.local[g]
        for t, (T, ids) in enumerate((("D", sd), ("S", ss), ("V", sv))):
            sums[t] += int(D.sgn[g]) * w * int(cutcache(T, m, TB.masks[T, m][ids[c]])[li])
    if any(bal.values()) or any(sums) or not y:
        return False
    return all(not any(x != 0 for x in prof(D, "F", m, byslice[m])) for m in MS if byslice[m])


def stage2(ctx, data, report):
    t0 = time.time()
    S2 = ctx["s2"]; reps = ctx["reps"]
    tot = dict(nodes=0, pruned=0, leaf_ok=0, fail=0, used_w=0, used_l=0); alive = []
    for ip in range(len(reps)):
        r = S2.walk(ip)
        for k in tot:
            tot[k] += r[k]
        alive += [(ip, a) for a in r["alive"]]
    mf = data["manifest"]
    report(tot["fail"] == 0, "stage2-tree", "%d nodes replayed over %d pairs: %d pruned by a verified hull witness, %d leaves with a verified fooling point, %d ALIVE triples, %d failures" %
           (tot["nodes"], len(reps), tot["pruned"], tot["leaf_ok"], len(alive), tot["fail"]))
    report((tot["nodes"], tot["pruned"], tot["leaf_ok"], len(alive)) == (mf["stage2_nodes"], mf["stage2_pruned"], mf["stage2_leaf_points"], mf["stage2_alive"]) and
           tot["used_w"] == len(S2.wit) and tot["used_l"] == len(S2.leaves),
           "stage2-counts", "nodes %d, pruned %d, leaf points %d, alive %d equal the manifest; every record used (%d of %d witnesses, %d of %d leaf points)" %
           (tot["nodes"], tot["pruned"], tot["leaf_ok"], len(alive), tot["used_w"], len(S2.wit), tot["used_l"], len(S2.leaves)))
    TB, sv = ctx["TB"], S2.sv
    triples = sorted([[TB.masks["D", m][reps[ip][0][c]] for c, m in enumerate(MS)], [TB.masks["S", m][reps[ip][1][c]] for c, m in enumerate(MS)],
                      [TB.masks["V", m][sv[a, c]] for c, m in enumerate(MS)]] for ip, a in alive)
    report(triples == data["triples"], "stage2-triples", "the %d ALIVE triples, sorted by their masks, are the triples of stage3_triples.json" % len(triples))
    print("  (stage 2: %.0f s)" % (time.time() - t0)); sys.stdout.flush()
    return triples


class Stage3:
    def __init__(self, D, TB, data, triples, report, cutcache):
        self.D, self.TB, self.cutcache, self.triples = D, TB, cutcache, triples
        self.PF = {m: data["pools3"][str(m)] for m in MS}
        bad = sum(0 if point_ok(D, m, p, "F") else 1 for m in MS for p in self.PF[m])
        report(bad == 0, "stage3-pool-points", "%d F-pool points of the sample slices, %d fail" % (sum(len(self.PF[m]) for m in MS), bad))
        self.TBL = {}
        for m in MS:
            for T in "DSV":
                self.TBL[T, m] = np.array([prof(D, T, m, p) for p in self.PF[m]], dtype=object).reshape(len(self.PF[m]), len(D.pts[T, m])).dot(TB.ind(T, m))
        self.sigF = TB.sig["F"]
        self.canF = np.stack([TB.can["F", m][self.sigF[:, c]] for c, m in enumerate(MS)], 1)
        self.Fc = {m: D.L["F"][np.ix_(D.cls[m], D.pts["F", m])].dot(TB.ind("F", m)) for m in MS}     # classes of slice m x all F cuts (counts)
        self.samples = {}
        for ln in data["samples"]:
            self.samples.setdefault((ln["t"], ln["m"]), []).append(ln)
        self.points = {(ln["t"], ln["f"]): ln["y"] for ln in data["points"]}
        report(len(self.points) == len(data["points"]), "stage3-point-keys", "%d global point records, all keys distinct" % len(self.points))

    def sample_ok(self, m, tr, ln):
        """sample = slice-m part y (classes of slice m, y > 0, balanced) plus multiples of pool points of the other slices; the D, S, V
        images sum to 0 with the triple's true cuts."""
        D, TB = self.D, self.TB
        c = MS.index(m)
        y = ln["y"]; o = ln["o"]
        seen = set(); bal = 0; sums = [0, 0, 0]
        for g, w in y:
            if not (isinstance(g, int) and isinstance(w, int)) or w <= 0 or g in seen or not (0 <= g < D.n) or int(D.m[g]) != m:
                return False
            seen.add(g); bal += int(D.sgn[g]) * w
            li = D.local[g]
            for t, T in enumerate("DSV"):
                sums[t] += int(D.sgn[g]) * w * int(self.cutcache(T, m, tr[t][c])[li])
        if bal != 0 or (not y and not o):
            return False
        seenp = set()
        for m2, kk, w in o:
            if m2 == m or m2 not in MS or not isinstance(w, int) or w <= 0 or not (0 <= kk < len(self.PF[m2])) or (m2, kk) in seenp:
                return False
            seenp.add((m2, kk))
            c2 = MS.index(m2)
            for t, T in enumerate("DSV"):
                sums[t] += w * int(self.TBL[T, m2][kk, TB.idmap[T, m2][tr[t][c2]]])
        return not any(sums)

    def fimg(self, m, y):
        """F images of the slice-m part of a sample, for all cuts of the slice (int64 when safe, else exact python ints)."""
        D, Fc = self.D, self.Fc
        safe = bool(y) and max(abs(int(w)) for _, w in y) * 72 * len(y) < (1 << 62)          # entries of Fc are counts <= 70
        acc = None
        for g, w in y:
            r = Fc[m][D.local[g]] * (int(D.sgn[g]) * int(w)) if safe else Fc[m][D.local[g]].astype(object) * (int(D.sgn[g]) * int(w))
            acc = r if acc is None else acc + r
        return acc if acc is not None else np.zeros(Fc[m].shape[1], dtype=np.int64)

    def walk(self, ti, samples=None, points=None):
        D, TB = self.D, self.TB
        samples = self.samples if samples is None else samples
        points = self.points if points is None else points
        tr = self.triples[ti]
        r = dict(dead=0, cand=0, fool=0, surv=[], nsamp=0, nbad=0, usedsamp=0, usedpts=0)
        rows = np.arange(len(self.sigF))
        for m in ORDER3:
            c = MS.index(m)
            lo = hi = None
            for ln in samples.get((ti, m), []):
                r["nsamp"] += 1
                if not self.sample_ok(m, tr, ln):
                    r["nbad"] += 1; continue
                r["usedsamp"] += 1
                v = self.fimg(m, ln["y"])
                lo = v if lo is None else np.minimum(lo, v)
                hi = v if hi is None else np.maximum(hi, v)
            if lo is not None:
                rows = rows[~((lo <= 0) & (hi >= 0))[self.canF[rows, c]]]
            if len(rows) == 0:
                r["dead"] = 1
                return r
        for ri in rows.tolist():
            r["cand"] += 1
            fm = [TB.masks["F", m][self.sigF[ri, c]] for c, m in enumerate(MS)]
            y = points.get((ti, ri))
            if y is not None and point_global_ok(D, tr, fm, y, self.cutcache):
                r["fool"] += 1; r["usedpts"] += 1
            else:
                r["surv"].append([tr[0], tr[1], tr[2], fm])
        return r


def stage3(ctx, data, report):
    t0 = time.time()
    S3 = ctx["s3"]
    tot = dict(dead=0, cand=0, fool=0, nsamp=0, nbad=0, usedsamp=0, usedpts=0); surv = []
    for ti in range(len(S3.triples)):
        r = S3.walk(ti)
        for k in tot:
            tot[k] += r[k]
        surv += r["surv"]
    mf = data["manifest"]
    report(tot["nbad"] == 0, "stage3-samples", "%d exact samples verified (slice balance, D = S = V = 0), %d rejected" % (tot["nsamp"], tot["nbad"]))
    report(True, "stage3-funnel", "%d triples; %d lose every F signature on the slice filters; %d candidate (triple, F) pairs, %d fooled by a verified global point, %d SURVIVORS" %
           (len(S3.triples), tot["dead"], tot["cand"], tot["fool"], len(surv)))
    sv0 = data["survivors"]
    key = lambda s: (tuple(s[0]), tuple(s[1]), tuple(s[2]), tuple(s[3]))
    report(sorted(key(s) for s in surv) == sorted(key([s["D"], s["S"], s["V"], s["F"]]) for s in sv0), "stage3-survivors",
           "the %d derived survivors are exactly the entries of survivors.json" % len(surv))
    report((tot["dead"], tot["cand"], tot["fool"], len(surv), tot["nsamp"]) == (mf["stage3_dead"], mf["stage3_candidates"], mf["stage3_points"], len(sv0), mf["stage3_samples"]) and
           tot["usedpts"] == len(S3.points) and tot["usedsamp"] == tot["nsamp"] == len(data["samples"]) and
           mf["stage3_survivors"] == len(surv),
           "stage3-counts", "dead %d, candidates %d, global points %d, samples %d equal the manifest; every record used" %
           (tot["dead"], tot["cand"], tot["fool"], tot["nsamp"]))
    print("  (stage 3: %.0f s)" % (time.time() - t0)); sys.stdout.flush()


def point_global_ok(D, tr, fm, y, cutcache):
    """one balance over the slices 5..11, D = S = V = F = 0 with the true cuts, y > 0."""
    seen = set(); bal = 0; sums = [0, 0, 0, 0]
    if len(y) > 6:          # the support bound the docstring states
        return False
    for g, w in y:
        if not (isinstance(g, int) and isinstance(w, int)) or w <= 0 or g in seen or not (0 <= g < D.n):
            return False
        seen.add(g); m = int(D.m[g])
        if m not in MS:
            return False
        c = MS.index(m); li = D.local[g]; s = int(D.sgn[g])
        bal += s * w
        for t, (T, mk) in enumerate((("D", tr[0][c]), ("S", tr[1][c]), ("V", tr[2][c]), ("F", fm[c]))):
            sums[t] += s * w * int(cutcache(T, m, mk)[li])
    return bool(y) and bal == 0 and not any(sums)


def run(D, layouts, sigs, DATA, report, cutcache):
    t0 = time.time()
    data = {"manifest": json.load(open(os.path.join(DATA, "manifest.json")))}
    data["pools1"] = jgz(os.path.join(DATA, "stage1_pools.json.gz"))
    data["pairs"] = json.load(open(os.path.join(DATA, "stage2_pairs.json")))
    data["pools2"] = jgz(os.path.join(DATA, "stage2_pools.json.gz"))
    z = np.load(os.path.join(DATA, "stage2_wit.npz"))
    data["wit"] = {k: z[k] for k in z.files}
    data["leaves"] = jl(os.path.join(DATA, "stage2_leaves.jsonl.gz"))
    data["triples"] = json.load(open(os.path.join(DATA, "stage3_triples.json")))
    data["pools3"] = jgz(os.path.join(DATA, "stage3_pools.json.gz"))
    data["samples"] = jl(os.path.join(DATA, "stage3_samples.jsonl.gz"))
    data["points"] = jl(os.path.join(DATA, "stage3_points.jsonl.gz"))
    data["survivors"] = json.load(open(os.path.join(DATA, "survivors.json")))
    TB = Tables(D, layouts, sigs)
    mf = data["manifest"]
    report([len(TB.sig[T]) for T in TYPES] == mf["signatures"], "signatures",
           "signatures on slices 5..11 (D, S, V, F): %s (manifest %s)" % ([len(TB.sig[T]) for T in TYPES], mf["signatures"]))
    reps, pools1 = stage1(D, TB, data, report)
    ctx = dict(TB=TB, reps=reps, data=data)
    ctx["s2"] = Stage2(D, TB, data, reps, pools1, report, cutcache)
    triples = stage2(ctx, data, report)
    ctx["s3"] = Stage3(D, TB, data, data["triples"], report, cutcache)
    stage3(ctx, data, report)
    print("stages 1-3: %.0f s" % (time.time() - t0))
    return ctx


# ----------------------------------------------------------------------------------------------- mutation tests
def mutation_tests(ctx, D, report, cutcache):
    """corrupted copies of the data must be rejected (each kind on a sample; n/a when a mutation cannot act)."""
    import random
    rng = random.Random(2)
    S2, S3, TB, data = ctx["s2"], ctx["s3"], ctx["TB"], ctx["data"]
    res = []

    def run_kind(name, items, mut, rejects):
        n = acc = 0
        for it in items:
            r = mut(it)
            if r is None:
                continue
            n += 1
            if not rejects(r):
                acc += 1
        res.append((name, n, acc))

    def point_muts(pt):
        out = {}
        out["one weight +1"] = [[pt[0][0], pt[0][1] + 1]] + pt[1:]
        out["a weight made 0"] = [[pt[0][0], 0]] + pt[1:]
        out["a weight made negative"] = [[pt[0][0], -pt[0][1]]] + pt[1:]
        if len(pt) > 1:
            out["one entry dropped"] = pt[1:]
        g0 = pt[0][0]; used = {a for a, _ in pt}
        for g in D.cls[int(D.m[g0])]:
            if int(D.sgn[g]) != int(D.sgn[g0]) and int(g) not in used:
                out["class replaced by one of the other sign (same slice)"] = [[int(g), pt[0][1]]] + pt[1:]
                break
        return out

    # stage 1 / 2 / 3 pool points and leaf points and global points
    pools1 = [(m, p) for m in MS for p in data["pools1"][str(m)]]
    samp1 = rng.sample(pools1, min(300, len(pools1)))
    for kind in ("one weight +1", "a weight made 0", "a weight made negative", "one entry dropped", "class replaced by one of the other sign (same slice)"):
        run_kind("stage-1 pool point: " + kind, samp1, lambda it, kind=kind: (it[0], point_muts(it[1]).get(kind)) if point_muts(it[1]).get(kind) is not None else None,
                 lambda r: not point_ok(D, r[0], r[1], "FV"))
    leaves = [(k, y) for k, y in S2.leaves.items()]
    sl = rng.sample(leaves, min(300, len(leaves)))
    reps = ctx["reps"]

    def leaf_ctx(k):
        ip, a = k
        return reps[ip][0], reps[ip][1], [int(S2.sv[a, c]) for c in range(7)]
    for kind in ("one weight +1", "a weight made 0", "a weight made negative", "one entry dropped", "class replaced by one of the other sign (same slice)"):
        run_kind("stage-2 leaf point: " + kind, sl, lambda it, kind=kind: (it, point_muts(it[1]).get(kind)) if point_muts(it[1]).get(kind) is not None else None,
                 lambda r: not leaf_point_ok(D, TB, *leaf_ctx(r[0][0]), r[1], cutcache))
    pts = list(S3.points.items())
    sp = rng.sample(pts, min(300, len(pts)))

    def pt_ctx(k):
        ti, ri = k
        return S3.triples[ti], [TB.masks["F", m][S3.sigF[ri, c]] for c, m in enumerate(MS)]
    for kind in ("one weight +1", "a weight made 0", "a weight made negative", "one entry dropped", "class replaced by one of the other sign (same slice)"):
        run_kind("stage-3 global point: " + kind, sp, lambda it, kind=kind: (it, point_muts(it[1]).get(kind)) if point_muts(it[1]).get(kind) is not None else None,
                 lambda r: not point_global_ok(D, *pt_ctx(r[0][0]), r[1], cutcache))

    def flip(it):
        """flip a mask bit of a gate at a profile point that changes a sum of the point (a flip at a point whose net count is 0 would leave it fooled)."""
        k, y = it
        tr, fm = pt_ctx(k)
        for g, _ in y:
            m = int(D.m[g]); c = MS.index(m)
            ti = rng.randrange(4); T = TYPES[ti]
            ps = [p for p, col in enumerate(D.pts[T, m]) if sum(int(D.sgn[h]) * w * int(D.L[T][h, col]) for h, w in y if int(D.m[h]) == m) != 0]
            if not ps:
                continue
            tr2 = [list(x) for x in tr]; fm2 = list(fm)
            bit = 1 << rng.choice(ps)
            if ti < 3:
                tr2[ti][c] ^= bit
            else:
                fm2[c] ^= bit
            return (tr2, fm2, y)
        return None
    run_kind("stage-3 global point: one cut mask bit flipped at a profile point that changes a sum", sp, flip,
             lambda r: not point_global_ok(D, r[0], r[1], r[2], cutcache))

    # samples of stage 3
    smp = [ln for lst in S3.samples.values() for ln in lst]
    ss_ = rng.sample(smp, min(300, len(smp)))

    def sample_mut(kind):
        def f(ln):
            y = ln["y"]
            if not y:
                return None
            pt = point_muts(y).get(kind)
            return None if pt is None else dict(ln, y=pt)
        return f
    for kind in ("one weight +1", "a weight made 0", "a weight made negative", "one entry dropped", "class replaced by one of the other sign (same slice)"):
        run_kind("stage-3 sample: " + kind, ss_, sample_mut(kind), lambda ln: not S3.sample_ok(ln["m"], S3.triples[ln["t"]], ln))

    def o_plus(ln):
        """a pool multiplier +1 where the pool point's (D, S, V) image under the triple's cuts is not 0 (otherwise the sums do not change)."""
        tr = S3.triples[ln["t"]]
        for i, (m2, kk, w) in enumerate(ln["o"]):
            c2 = MS.index(m2)
            if any(int(S3.TBL[T, m2][kk, TB.idmap[T, m2][tr[t][c2]]]) != 0 for t, T in enumerate("DSV")):
                o2 = [list(x) for x in ln["o"]]; o2[i][2] += 1
                return dict(ln, o=o2)
        return None
    run_kind("stage-3 sample: a pool multiplier +1 (image of that pool point not 0)", ss_, o_plus, lambda ln: not S3.sample_ok(ln["m"], S3.triples[ln["t"]], ln))
    # stage-2 pruning witnesses: a single point is a witness only if it is 0
    wk = rng.sample(sorted(S2.wit), min(300, len(S2.wit)))

    def single(k):
        refs = S2.wit[k]
        if len(refs) < 2:
            return None
        return (k, refs[:1])
    n1 = n1acc = 0
    for k in wk:
        r = single(k)
        if r is None:
            continue
        n1 += 1
        ip, lev, a = k
        c, rr = divmod(r[1][0], 256)
        isF = rr < 128
        row = rr if isF else S2.nF[MS[c]] + rr - 128
        vimg = int(S2.TBL["V", c][row, S2.sv[a, c]]) if isF else 0
        zero = (int(S2.TBL["D", c][row, reps[ip][0][c]]), int(S2.TBL["S", c][row, reps[ip][1][c]]), vimg) == (0, 0, 0)
        ok = S2.witness_ok(ip, lev, a, r[1])
        if ok != zero:
            n1acc += 1
    res.append(("stage-2 witness cut down to its first point (accepted exactly when that point's image is 0)", n1, n1acc))
    # tree level: one pruning record, one leaf point, one global point, all samples of one triple removed
    def tree_tests():
        out = []
        k = max(S2.wit)
        before = S2.walk(k[0])
        w2 = dict(S2.wit); del w2[k]
        after = S2.walk(k[0], wit=w2)
        out.append(("stage-2: one pruning record removed", len(after["alive"]) > len(before["alive"]) or after["fail"] > 0))
        lk = sorted(S2.leaves)[len(S2.leaves) // 2]
        before = S2.walk(lk[0]); l2 = dict(S2.leaves); del l2[lk]
        after = S2.walk(lk[0], leaves=l2)
        out.append(("stage-2: one leaf point removed", len(after["alive"]) > len(before["alive"])))
        gk = sorted(S3.points)[len(S3.points) // 2]
        before = S3.walk(gk[0]); p2 = dict(S3.points); del p2[gk]
        after = S3.walk(gk[0], points=p2)
        out.append(("stage-3: one global point removed", len(after["surv"]) == len(before["surv"]) + 1))
        ti = gk[0]
        s2 = {k: v for k, v in S3.samples.items() if k[0] != ti}
        before = S3.walk(ti)
        after = S3.walk(ti, samples=s2)
        out.append(("stage-3: all samples of one triple removed", after["cand"] > before["cand"] and len(after["surv"]) > len(before["surv"])))
        return out
    for name, n, acc in res:
        if n == 0:
            print("N/A  mutation %s (cannot act)" % name); continue
        report(acc == 0, "mutation", "%s: %d corrupted copies tested, %d accepted" % (name, n, acc))
    for name, ok in tree_tests():
        report(ok, "mutation", "%s: the replay then fails or loses a count" % name)
