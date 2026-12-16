#!/usr/bin/env python3
"""Exact check of the explicit symmetric circuits of the appendix "Circuits and certificates for the small cases" of the
accompanying note, for n = 5, 6, 7, 8, 9: each circuit computes oplus-ISO_n (output 1 iff the number I(G) of isolated
vertices of the graph G is odd) on every graph on n vertices, and has the claimed number of bottom gates.

STATEMENT CHECKED
  A symmetric THR-of-THR circuit is given by gate families.  A family is a linear form (c_in, c_btw, c_out), a comparison
  (<= or >=), a threshold, a top weight and a size w; for every w-set W of vertices there is one bottom gate that fires iff
        c_in * x + c_btw * y + c_out * z   (op)   threshold,
  where x, y, z are the numbers of edges inside W, between W and its complement, and inside the complement.  (For a family
  marked unordered with 2w = n only the w-sets containing vertex 0 are used, i.e. the unordered bisections.)  An edge-count
  gate fires iff the number m of edges is at least a given value.  The top gate outputs 1 iff
        const + sum of (weight * [gate fires])   (op)   threshold.
  The note gives these circuits for n = 5 (15 gates), 6 (31), 7 (65), 8 (163) and 9 (382, of which 381 are not edge-count gates).
  Checked here: (a) the number of bottom gates equals the claimed number; (b) the output equals the parity of the number of
  isolated vertices on
      n = 5, 6, 7 : every labeled graph (2^10, 2^15, 2^21 of them);
      n = 8, 9    : one labeled copy of every isomorphism class (12,346 and 274,668 of them), which is a complete check because the
                    circuit is invariant under every permutation of the vertices (a gate family contains all W of its size), plus
                    a fixed-seed random sample of labeled graphs of mixed density (every sparse and dense case included);
  (c) the least distance of the top sum to the threshold, printed per n: 1 for n = 6, ..., 9; 0 for n = 5, whose output
  comparison is non-strict and is met with equality on some graphs.

DATA FORMAT  data/isolated_vertices/circuits/circuits.json: {"format": text, "circuits": {"5": {...}, ...}}, per n: n, claimed_gates, const, output
  {"op", "thr"}, families [{name, size, ordered, coef [c_in, c_btw, c_out], op, thr, weight}], edge_gates [{min_edges, weight}].

RE-DERIVED HERE (standard library only; exact integers): the gates are evaluated from their definition on every graph tested.
TAKEN ON TRUST: for n = 8 and 9 the list of isomorphism classes is the output of nauty's `geng` (a program of the nauty package);
  the checker checks that the number of classes equals the known counts 12,346 and 274,668 and that all graphs are distinct, and
  without `geng` on the path it prints SKIP for the class-complete part of n = 8, 9 and runs the random sample only (the final line
  then says so).  The graph6 decoder and the enumeration of labeled graphs for n <= 7 are own code.
USAGE  python3 check_circuits.py [--quick] [--only 5 6 7 8 9] [--no-geng]
  --quick: for n = 7 use a fixed 1/16 sample of the labeled graphs, and n = 9 the random sample only.
RUNTIME on the development machine (one core): about 15 minutes in all (n = 7 about 7 minutes, n = 8 under 1 minute, n = 9 about 8 minutes).
"""
import itertools
import json
import os
import random
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data", "isolated_vertices", "circuits", "circuits.json")
CLASSES = {8: 12346, 9: 274668}


def pc(x):
    return bin(x).count("1")


def pair_index(n):
    idx = {}
    k = 0
    for j in range(1, n):
        for i in range(j):
            idx[(i, j)] = k
            k += 1
    return idx


def build_gates(spec):
    """Return (families, edge_gates): families = list of (name, [(mask_in, mask_btw)], coef, op, thr, weight)."""
    n = spec["n"]
    idx = pair_index(n)
    out = []
    count = 0
    for f in spec["families"]:
        masks = []
        for W in itertools.combinations(range(n), f["size"]):
            if (not f["ordered"]) and 2 * f["size"] == n and 0 not in W:
                continue
            ws = set(W)
            mi = mb = 0
            for (i, j), k in idx.items():
                a, b = (i in ws), (j in ws)
                if a and b:
                    mi |= 1 << k
                elif a != b:
                    mb |= 1 << k
            masks.append((mi, mb))
        out.append((f["name"], masks, f["coef"], f["op"], f["thr"], f["weight"]))
        count += len(masks)
    count += len(spec["edge_gates"])
    return out, count


def compare(op, a, b):
    if op == "<=":
        return a <= b
    if op == ">=":
        return a >= b
    if op == ">":
        return a > b
    if op == "<":
        return a < b
    raise ValueError(op)


def evaluate(spec, fams, G, m):
    """Top sum of the circuit on the graph with edge bitmask G and m edges."""
    L = spec["const"]
    for name, masks, coef, op, thr, weight in fams:
        ci, cb, co = coef
        fire = 0
        if op == "<=":
            for mi, mb in masks:
                x = pc(G & mi)
                y = pc(G & mb)
                if ci * x + cb * y + co * (m - x - y) <= thr:
                    fire += 1
        else:
            for mi, mb in masks:
                x = pc(G & mi)
                y = pc(G & mb)
                if ci * x + cb * y + co * (m - x - y) >= thr:
                    fire += 1
        L += weight * fire
    for g in spec["edge_gates"]:
        if m >= g["min_edges"]:
            L += g["weight"]
    return L


def isolated(n, G, pair_masks):
    c = 0
    for v in range(n):
        if G & pair_masks[v] == 0:
            c += 1
    return c


def vertex_masks(n):
    idx = pair_index(n)
    vm = [0] * n
    for (i, j), k in idx.items():
        vm[i] |= 1 << k
        vm[j] |= 1 << k
    return vm


def g6_to_mask(s, n, idx):
    data = [ord(ch) - 63 for ch in s[1:]]
    bits = []
    for d in data:
        for sh in range(5, -1, -1):
            bits.append((d >> sh) & 1)
    G = 0
    t = 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]:
                G |= 1 << idx[(i, j)]
            t += 1
    return G


class Result:
    def __init__(self):
        self.ok = True

    def line(self, ok, name, text):
        print(("PASS " if ok else "FAIL ") + name + ": " + text, flush=True)
        if not ok:
            self.ok = False


def test_graphs(spec, fams, graphs, vm, n):
    """Return (tested, wrong, least distance of the top sum to the output threshold)."""
    out = spec["output"]
    thr = out["thr"]
    wrong = 0
    margin = None
    tested = 0
    for G in graphs:
        m = pc(G)
        L = evaluate(spec, fams, G, m)
        val = 1 if compare(out["op"], L, thr) else 0
        want = isolated(n, G, vm) & 1
        if val != want:
            wrong += 1
        d = abs(L - thr)
        margin = d if margin is None else min(margin, d)
        tested += 1
    return tested, wrong, margin


def labeled(n, quick):
    N = n * (n - 1) // 2
    if quick and n == 7:
        return range(0, 1 << N, 16)
    return range(1 << N)


def geng_classes(n):
    exe = shutil.which("geng")
    if exe is None:
        return None
    r = subprocess.run([exe, "-q", str(n)], capture_output=True, text=True)
    return r.stdout.split()


def main(argv):
    quick = "--quick" in argv
    no_geng = "--no-geng" in argv
    only = [int(a) for a in argv if a.isdigit()]
    spec_all = json.load(open(DATA))["circuits"]
    res = Result()
    skipped = []
    t0 = time.time()
    for key in sorted(spec_all, key=int):
        n = int(key)
        if only and n not in only:
            continue
        spec = spec_all[key]
        fams, count = build_gates(spec)
        res.line(count == spec["claimed_gates"], "n=%d/gates" % n,
                 "%d bottom gates (%s), claimed %d" % (count, " + ".join("%d %s" % (len(f[1]), f[0]) for f in fams)
                                                      + (" + %d edge-count" % len(spec["edge_gates"]) if spec["edge_gates"] else ""),
                                                      spec["claimed_gates"]))
        vm = vertex_masks(n)
        ts = time.time()
        if n <= 7:
            tested, wrong, margin = test_graphs(spec, fams, labeled(n, quick), vm, n)
            res.line(wrong == 0, "n=%d/labeled" % n,
                     "%d labeled graphs%s, %d wrong outputs, least distance of the top sum to the threshold %s (%.1f s)" %
                     (tested, " (sample)" if (quick and n == 7) else " (all)", wrong, margin, time.time() - ts))
        else:
            idx = pair_index(n)
            classes = None if (no_geng or (quick and n == 9)) else geng_classes(n)
            if classes is None:
                skipped.append(n)
                print("SKIP n=%d/classes: %s" % (n, "geng not used or not found; class-complete test skipped"), flush=True)
            else:
                res.line(len(classes) == CLASSES[n] and len(set(classes)) == len(classes), "n=%d/class-list" % n,
                         "%d distinct graph6 strings from geng, known number of isomorphism classes %d" % (len(classes), CLASSES[n]))
                tested, wrong, margin = test_graphs(spec, fams, (g6_to_mask(s, n, idx) for s in classes), vm, n)
                res.line(wrong == 0, "n=%d/classes" % n,
                         "%d isomorphism classes (one labeled copy each), %d wrong outputs, least distance of the top sum to the threshold %s (%.1f s)" %
                         (tested, wrong, margin, time.time() - ts))
            rnd = random.Random(20260101 + n)
            N = n * (n - 1) // 2
            sample = []
            size = 20000 if quick else 100000
            for _ in range(size):
                p = rnd.choice([0.03, 0.06, 0.1, 0.15, 0.25, 0.4, 0.6, 0.8, 0.95])
                G = 0
                for k in range(N):
                    if rnd.random() < p:
                        G |= 1 << k
                sample.append(G)
            ts = time.time()
            tested, wrong, margin = test_graphs(spec, fams, sample, vm, n)
            res.line(wrong == 0, "n=%d/random" % n, "%d random labeled graphs (fixed seed, mixed density), %d wrong outputs (%.1f s)" % (tested, wrong, time.time() - ts))
    note = ""
    if skipped:
        note = " (class-complete part SKIPPED for n = %s)" % ", ".join(map(str, skipped))
    print("ALL PASS" + note if res.ok else "FAILED")
    return 0 if res.ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
