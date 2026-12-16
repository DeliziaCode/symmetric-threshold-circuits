#!/usr/bin/env python3
"""Checker for the numerical conditions of the orbit lemmas (Appendix "Orbit lemmas" of the accompanying note).

STATEMENT CHECKED
  The orbit lemmas of the appendix (restriction to a large orbit, the imprimitive count, and the lemmas on
  orbits below C(n+1,n/2), C(n,k)+C(n,k-2), C(n,k)+2C(n,k-1), C(n,k)+C(n,k-1)+C(n,k-2), the third-level
  thresholds T_e and T_o, and L = 2C(n,k)+C(n,k-1)) use numerical conditions that the note says are verified
  by exact integer computation for every n up to 401.  With k = floor(n/2), s the size of the complement of
  the large orbit, d = n - s, an index bound B, and R_s = B / C(n,s) (a rational number), they are
    C1  d!/R_s >= 2,
    C2  P(d;r,l) >= R_s for every r >= 3, l >= 2 with r*l = d, where P(d;r,l) = d!/((l!)^r r!),
    C3  ceil(d/2)! >= R_s            (Bochert's bound),
  and, for the third-level thresholds, also C4  (1/2) C(d,d/2) >= R_s for even d.  The ranges are
    B3     even n in [10,400], B = C(n+1,k),                     0 <= s <= k-2; C3 fails exactly for s = 0, n = 10, 12, 14
    B3odd  odd n in [11,401], B = C(n,k)+C(n,k-2),               0 <= s <= k-3
    B4     even n in [16,400], B = C(n,k)+2C(n,k-1),             0 <= s <= k-2
    B4odd  odd n in [17,401], B = C(n,k)+C(n,k-1)+C(n,k-2),      0 <= s <= k-3
    iiL    odd n in [17,401], B = 2C(n,k)+C(n,k-1),              0 <= s <= k-3
    B4T    n = 11, 13, 15 (B = C(n,k)+C(n,k-2)+C(n,k-4), 0 <= s <= k-3) and
           n = 12, 14 (B = C(n,k)+C(n,k-1)+C(n,k-3), 1 <= s <= k-2, plus C1 and C2 at s = 0)
    n = 10 run of the B4 lemma (B = 672): the conditions hold except exactly three (C3 at s = 0, k! > 120,
           C(k,s) >= 28 at s = 2).
  Lemma "imprimitive count": for r >= 3, l >= 2, d = r*l >= 8, P(d;r,l) >= C(d, floor(d/2)), and
  P(d;2,d/2) = (1/2) C(d,d/2); checked for every d <= 400 (and the finite cases 3<=r<=8, 2<=l<=9 of its step I:4).
  In addition the checker recomputes the inequalities and numbers that the proofs state in passing (identities
  between binomial coefficients, ratios such as B3/C(n,k) < 2, the constants 630, 2310, 30030, 6435, ...); these
  are marked "supplementary" in the data.  Each case family is exactly one row of CONDITIONS.md.
  A family PASSES only if the set of cases where the inequality is false equals the exceptions that the note
  states (for most families the empty set).

DATA FORMAT (data/isolated_vertices/orbit/)
  conditions.json  {"format", "definitions", "families": [...]}.  A family has: id, lemma, line (line of the note's
    source), range (human text), text (plain mathematical statement), kind ("computed" or "supplementary"),
    steps, lhs, op, rhs, exceptions.  "steps" is a list evaluated in order: {"loop": v, "from": e, "to": e,
    "step": c, "divides": e} (inclusive range over integers; with "divides" only values dividing e), or
    {"loop": v, "values": [..]}, {"def": name, "expr": e} and {"where": e} (skip the case if false).  Every
    expression e is a small expression language over Python integers and fractions.Fraction: integer constants
    (no floating point is accepted), names defined earlier, + - * // % ** (non-negative integer exponent),
    / (exact Fraction division), comparisons, and, or, "a if c else b", and the functions
    fact(m), binom(a,b) (0 outside 0<=b<=a), P(d,r,l) = d!/((l!)^r r!), chain(r,l) = prod_{i=1..r} binom(i*l-1,l-1),
    primorial(m) = product of the primes below m.  A case is one assignment of all loop variables.  lhs, rhs
    are expressions, op is one of >= > <= < ==.  "exceptions" lists the cases (as dictionaries of the loop
    variables) in which the note says the condition fails.
  results.txt  the checker's own table: per family and per value of its first loop variable, the number of
    cases, the smallest slack (lhs/rhs for >=, >, ==; rhs/lhs for <=, <; the condition holds iff slack >= 1,
    > 1 for strict operators; shown truncated to 6 decimals or as d.ddddde+X) with the case where it occurs,
    and the failing cases.  Written by --write-table, compared by the default run.
  CONDITIONS.md  the table of all conditions, written from conditions.json by --write-conditions-md and
    compared by the default run.

TRUSTED / RE-DERIVED
  Everything numerical is re-derived here with Python integers and exact rationals (math.comb, math.factorial).
  Rationals are pairs of Python integers compared by cross multiplication (class Q, for speed; it is tested
  against fractions.Fraction at the start), and fractions.Fraction is used to print the table.
  The group-theoretic statements of the lemmas (Bochert's theorem, Jordan's theorem, simplicity of Alt(d)),
  and the estimates for n > 401 (which the note proves by hand), are not checked here.  That the list of
  conditions is the list the proofs need is a matter of reading the note; the file CONDITIONS.md says which
  line of the note each condition comes from.

USAGE   python3 check_orbit.py [--write-table] [--write-conditions-md] [--only ID,ID] [--conditions FILE] [--results FILE]
RUNTIME about one minute (Python 3.9+, standard library only).
"""
import ast
import json
import math
import os
import sys
import time
from fractions import Fraction
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data", "isolated_vertices", "orbit")

# ----------------------------------------------------------------------------- exact helper functions


@lru_cache(maxsize=None)
def fact(m):
    return math.factorial(m)


def binom(a, b):
    if b < 0 or b > a or a < 0:
        return 0
    return math.comb(a, b)


@lru_cache(maxsize=None)
def Pcount(d, r, l):
    assert r * l == d
    return fact(d) // (fact(l) ** r * fact(r))


def chain(r, l):
    p = 1
    for i in range(1, r + 1):
        p *= binom(i * l - 1, l - 1)
    return p


def primorial(m):
    p = 1
    for q in range(2, m):
        t = 2
        while t * t <= q and q % t:
            t += 1
        if t * t > q:
            p *= q
    return p


class Q:
    """Exact rational num/den of Python integers, kept unreduced (reduced only on output) for speed.

    Comparisons are done by cross multiplication, so no gcd of big integers is ever computed.
    """
    __slots__ = ("n", "d")

    def __init__(self, n, d=1):
        if d == 0:
            raise ZeroDivisionError
        if d < 0:
            n, d = -n, -d
        self.n = n
        self.d = d

    @staticmethod
    def of(x):
        return x if isinstance(x, Q) else Q(x, 1)

    def __add__(self, o):
        o = Q.of(o)
        return Q(self.n * o.d + o.n * self.d, self.d * o.d)
    __radd__ = __add__

    def __sub__(self, o):
        o = Q.of(o)
        return Q(self.n * o.d - o.n * self.d, self.d * o.d)

    def __rsub__(self, o):
        return Q.of(o) - self

    def __mul__(self, o):
        o = Q.of(o)
        return Q(self.n * o.n, self.d * o.d)
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Q.of(o)
        return Q(self.n * o.d, self.d * o.n)

    def __rtruediv__(self, o):
        return Q.of(o) / self

    def __neg__(self):
        return Q(-self.n, self.d)

    def __pow__(self, e):
        return Q(self.n ** e, self.d ** e)

    def __lt__(self, o):
        o = Q.of(o)
        return self.n * o.d < o.n * self.d

    def __le__(self, o):
        o = Q.of(o)
        return self.n * o.d <= o.n * self.d

    def __gt__(self, o):
        o = Q.of(o)
        return self.n * o.d > o.n * self.d

    def __ge__(self, o):
        o = Q.of(o)
        return self.n * o.d >= o.n * self.d

    def __eq__(self, o):
        o = Q.of(o)
        return self.n * o.d == o.n * self.d

    def __ne__(self, o):
        return not self.__eq__(o)

    __hash__ = None

    def fraction(self):
        return Fraction(self.n, self.d)


def _div(a, b):
    return Q.of(a) / Q.of(b)


def _pow(a, b):
    if type(b) is not int or b < 0:
        raise ValueError("exponent must be a non-negative integer")
    return a ** b


def selftest():
    """Q must agree with fractions.Fraction on a grid of small rationals."""
    vals = [Fraction(a, b) for a in range(-4, 5) for b in range(1, 5)]
    for x in vals:
        for y in vals:
            qx, qy = Q(x.numerator * 3, x.denominator * 3), Q(y.numerator, y.denominator)
            assert (qx + qy).fraction() == x + y and (qx - qy).fraction() == x - y
            assert (qx * qy).fraction() == x * y
            assert (qx < qy) == (x < y) and (qx <= qy) == (x <= y) and (qx == qy) == (x == y)
            assert (qx > qy) == (x > y) and (qx >= qy) == (x >= y)
            if y != 0:
                assert (qx / qy).fraction() == x / y
        assert (Q(x.numerator, x.denominator) ** 3).fraction() == x ** 3
    return len(vals) ** 2


FUNCS = {"fact": fact, "binom": binom, "P": Pcount, "chain": chain, "primorial": primorial,
         "_div": _div, "_pow": _pow}

# ----------------------------------------------------------------------------- the expression language

_ALLOWED = (ast.Expression, ast.BinOp, ast.UnaryOp, ast.Constant, ast.Name, ast.Call, ast.Compare, ast.BoolOp,
            ast.IfExp, ast.Load, ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow, ast.USub,
            ast.UAdd, ast.Gt, ast.GtE, ast.Lt, ast.LtE, ast.Eq, ast.NotEq, ast.And, ast.Or, ast.Not)


class _Rewrite(ast.NodeTransformer):
    def visit_BinOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.Div):
            return ast.Call(ast.Name("_div", ast.Load()), [node.left, node.right], [])
        if isinstance(node.op, ast.Pow):
            return ast.Call(ast.Name("_pow", ast.Load()), [node.left, node.right], [])
        return node


def compile_expr(src, known):
    """Validate and compile an expression; 'known' is the set of variable names visible at this point."""
    tree = ast.parse(str(src), mode="eval")
    for nd in ast.walk(tree):
        if not isinstance(nd, _ALLOWED):
            raise ValueError("forbidden syntax %s in %r" % (type(nd).__name__, src))
        if isinstance(nd, ast.Constant) and (type(nd.value) is not int):
            raise ValueError("only integer constants allowed in %r" % (src,))
        if isinstance(nd, ast.Name) and nd.id not in known and nd.id not in FUNCS:
            raise ValueError("unknown name %s in %r" % (nd.id, src))
        if isinstance(nd, ast.Call):
            if not (isinstance(nd.func, ast.Name) and nd.func.id in FUNCS and not nd.keywords):
                raise ValueError("bad call in %r" % (src,))
    tree = ast.fix_missing_locations(_Rewrite().visit(tree))
    return compile(tree, "<expr>", "eval")


_GLOBALS = dict(FUNCS)
_GLOBALS["__builtins__"] = {}


def ev(code, env):
    return eval(code, _GLOBALS, env)


# ----------------------------------------------------------------------------- families

OPS = {">=", ">", "<=", "<", "=="}


def prepare(fam):
    """Compile a family; returns (plan, loopvars, lhs_code, rhs_code)."""
    known = set()
    plan = []
    loopvars = []
    for st in fam["steps"]:
        if "loop" in st:
            v = st["loop"]
            if "values" in st:
                plan.append(("values", v, [int(x) for x in st["values"]]))
            else:
                a = compile_expr(st["from"], known)
                b = compile_expr(st["to"], known)
                dv = compile_expr(st["divides"], known) if "divides" in st else None
                plan.append(("range", v, a, b, int(st.get("step", 1)), dv))
            known.add(v)
            loopvars.append(v)
        elif "def" in st:
            plan.append(("def", st["def"], compile_expr(st["expr"], known)))
            known.add(st["def"])
        elif "where" in st:
            plan.append(("where", compile_expr(st["where"], known)))
        else:
            raise ValueError("bad step %r" % (st,))
    if fam["op"] not in OPS:
        raise ValueError("bad operator")
    return plan, loopvars, compile_expr(fam["lhs"], known), compile_expr(fam["rhs"], known)


def cases(plan, i, env):
    """Yield the environment for every case of the plan."""
    if i == len(plan):
        yield env
        return
    st = plan[i]
    kind = st[0]
    if kind == "def":
        env[st[1]] = ev(st[2], env)
        yield from cases(plan, i + 1, env)
    elif kind == "where":
        if ev(st[1], env):
            yield from cases(plan, i + 1, env)
    elif kind == "values":
        for x in st[2]:
            env[st[1]] = x
            yield from cases(plan, i + 1, env)
    else:
        _, v, a, b, step, dv = st
        lo, hi = ev(a, env), ev(b, env)
        top = ev(dv, env) if dv is not None else None
        for x in range(lo, hi + 1, step):
            if top is not None and top % x != 0:
                continue
            env[v] = x
            yield from cases(plan, i + 1, env)


def fmt_q(q):
    """Exact decimal rendering of a positive Fraction, truncated (integer arithmetic only)."""
    q = q.fraction() if isinstance(q, Q) else Fraction(q)
    if q <= 0:
        return "0"
    e = len(str(q.numerator)) - len(str(q.denominator))
    while q >= Fraction(10) ** (e + 1):
        e += 1
    while q < Fraction(10) ** e:
        e -= 1
    if -3 <= e <= 6:
        t = q * 10 ** 6
        sc = t.numerator // t.denominator
        return "%d.%06d" % (sc // 10 ** 6, sc % 10 ** 6)
    m = q / Fraction(10) ** e * 10 ** 5
    mi = m.numerator // m.denominator
    return "%d.%05de%+d" % (mi // 10 ** 5, mi % 10 ** 5, e)


def holds(op, a, b):
    if op == ">=":
        return a >= b
    if op == ">":
        return a > b
    if op == "<=":
        return a <= b
    if op == "<":
        return a < b
    return a == b


def run_family(fam):
    """Returns dict with groups (ordered), failures (list of tuples), counts."""
    plan, loopvars, lc, rc = prepare(fam)
    op = fam["op"]
    groups = {}
    order = []
    fails = []
    total = 0
    first_vals = []
    env = {}
    for env in cases(plan, 0, {}):
        a = ev(lc, env)
        b = ev(rc, env)
        if isinstance(a, bool) or isinstance(b, bool) or not (a > 0 and b > 0):
            raise ValueError("family %s: both sides must be positive numbers (got %r, %r)" % (fam["id"], a, b))
        total += 1
        key = tuple(env[v] for v in loopvars)
        g = key[0] if key else "-"
        if g not in groups:
            groups[g] = {"cases": 0, "min": None, "at": None, "fails": []}
            order.append(g)
            first_vals.append(g)
        gr = groups[g]
        gr["cases"] += 1
        slack = Q.of(a) / Q.of(b) if op in (">=", ">", "==") else Q.of(b) / Q.of(a)
        if gr["min"] is None or slack < gr["min"]:
            gr["min"] = slack
            gr["at"] = key[1:]
        if not holds(op, a, b):
            gr["fails"].append(key)
            fails.append(key)
    return {"loopvars": loopvars, "groups": groups, "order": order, "fails": fails, "total": total}


def keystr(loopvars, key):
    return "(" + ",".join("%s=%d" % (v, x) for v, x in zip(loopvars, key)) + ")"


def table_lines(fam, res):
    out = []
    lv = res["loopvars"]
    for g in res["order"]:
        gr = res["groups"][g]
        name = lv[0] if lv else "-"
        at = ",".join("%s=%d" % (v, x) for v, x in zip(lv[1:], gr["at"])) if lv else ""
        fl = "[" + " ".join(keystr(lv, f) for f in gr["fails"]) + "]"
        out.append("%s\t%s=%s\tcases=%d\tmin_slack=%s\tat=%s\tfails=%s" % (
            fam["id"], name, g, gr["cases"], fmt_q(gr["min"]), at or "-", fl))
    return out


def stated_exceptions(fam, loopvars):
    out = []
    for ex in fam.get("exceptions", []):
        if sorted(ex.keys()) != sorted(loopvars):
            raise ValueError("family %s: an exception must give exactly the loop variables %s" % (fam["id"], loopvars))
        out.append(tuple(int(ex[v]) for v in loopvars))
    return out


# ----------------------------------------------------------------------------- CONDITIONS.md

def md_text(spec):
    L = []
    L.append("# Numerical conditions of the orbit lemmas")
    L.append("")
    L.append("Every row below is a family of cases that the checker `isolated_vertices/check_orbit.py` evaluates with Python")
    L.append("integers and fractions, from the machine-readable file `conditions.json` (same ids). The column")
    L.append("\"source line\" is the line of the accompanying note's LaTeX source where the condition appears.")
    L.append("Rows marked `computed` are the conditions that the note says are verified by exact integer")
    L.append("computation; rows marked `supplementary` are inequalities and numbers that the proofs state or")
    L.append("use in passing, which the checker recomputes as well.")
    L.append("")
    L.append("## Definitions")
    L.append("")
    for d in spec["definitions"]:
        L.append("- " + d)
    L.append("")
    L.append("## Conditions")
    L.append("")
    L.append("| id | kind | lemma label | range of n (and s, r, l) | condition | source line | stated exceptions |")
    L.append("|---|---|---|---|---|---|---|")
    for f in spec["families"]:
        plan, lv, _, _ = prepare(f)
        ex = stated_exceptions(f, lv)
        exs = "none" if not ex else "; ".join(keystr(lv, e) for e in ex)

        def esc(t):
            return str(t).replace("|", "\\|")
        L.append("| %s | %s | %s | %s | %s | %s | %s |" % (
            f["id"], f["kind"], esc(f["lemma"]), esc(f["range"]), esc(f["text"]), f["line"], esc(exs)))
    L.append("")
    return "\n".join(L)


# ----------------------------------------------------------------------------- main

def main(argv):
    write_table = "--write-table" in argv
    write_md = "--write-conditions-md" in argv
    cpath = os.path.join(DATA, "conditions.json")
    rpath = os.path.join(DATA, "results.txt")
    mpath = os.path.join(DATA, "CONDITIONS.md")
    if "--conditions" in argv:
        cpath = argv[argv.index("--conditions") + 1]
    if "--results" in argv:
        rpath = argv[argv.index("--results") + 1]
    if "--md" in argv:
        mpath = argv[argv.index("--md") + 1]
    t0 = time.time()
    print("PASS selftest: the rational type agrees with fractions.Fraction on %d pairs" % selftest())
    with open(cpath) as fh:
        spec = json.load(fh)
    ok_all = True
    fams = spec["families"]
    only = None
    if "--only" in argv:
        only = set(argv[argv.index("--only") + 1].split(","))
        fams = [f for f in fams if f["id"] in only]
        if not fams:
            print("FAIL --only: no such family")
            return 1
    ids = [f["id"] for f in fams]
    if len(set(ids)) != len(ids):
        print("FAIL ids: duplicate family ids")
        return 1
    table = ["# family, first loop variable = value, number of cases, smallest slack, case of the smallest slack, failing cases",
             "# slack = lhs/rhs for >=, >, == and rhs/lhs for <=, <; the condition holds iff slack >= 1 (> 1 if strict)",
             "# slack values are truncated decimals computed with integers"]
    nfam = 0
    for f in fams:
        tf = time.time()
        try:
            res = run_family(f)
            lv = res["loopvars"]
            stated = stated_exceptions(f, lv)
        except Exception as e:  # malformed family
            print("FAIL %s: %s" % (f["id"], e))
            ok_all = False
            continue
        table.extend(table_lines(f, res))
        nfam += 1
        found = sorted(res["fails"])
        want = sorted(stated)
        grp = res["order"]
        if lv:
            rng = "%s=%d..%d" % (lv[0], min(grp), max(grp))
        else:
            rng = "single case"
        if found == want and len(set(found)) == len(found):
            exs = "no failures" if not found else "failures = stated exceptions " + ",".join(keystr(lv, x) for x in found)
            print("PASS %s: %d cases, %s, %s [%s]" % (f["id"], res["total"], rng, exs, f["kind"]), flush=True)
            if os.environ.get("ORBIT_TIMING"):
                print("   (%.2f s)" % (time.time() - tf), flush=True)
        else:
            extra = [x for x in found if x not in want]
            missing = [x for x in want if x not in found]
            print("FAIL %s: %d cases, %s; unexpected failures %s; stated exceptions that do not fail %s"
                  % (f["id"], res["total"], rng, [keystr(lv, x) for x in extra[:12]], [keystr(lv, x) for x in missing]))
            ok_all = False
    text = "\n".join(table) + "\n"
    if only is not None:
        print("(--only given: table and CONDITIONS.md comparisons skipped)")
        print("ALL PASS" if ok_all else "FAILED")
        return 0 if ok_all else 1
    if write_table:
        with open(rpath, "w") as fh:
            fh.write(text)
        print("wrote %s (%d lines)" % (rpath, len(table)))
    else:
        try:
            with open(rpath) as fh:
                old = fh.read()
        except OSError:
            old = None
        if old == text:
            print("PASS results-table: all %d lines of results.txt agree with the recomputation" % len(table))
        else:
            print("FAIL results-table: results.txt differs from the recomputation")
            ok_all = False
    mtxt = md_text(spec)
    if write_md:
        with open(mpath, "w") as fh:
            fh.write(mtxt)
        print("wrote %s" % mpath)
    else:
        try:
            with open(mpath) as fh:
                oldm = fh.read()
        except OSError:
            oldm = None
        if oldm == mtxt:
            print("PASS conditions-md: CONDITIONS.md is the table of conditions.json (%d rows)" % len(fams))
        else:
            print("FAIL conditions-md: CONDITIONS.md differs from the table generated from conditions.json")
            ok_all = False
    print("%d families, %.1f s" % (nfam, time.time() - t0))
    if write_table or write_md:
        return 0 if ok_all else 1
    print("ALL PASS" if ok_all else "FAILED")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
