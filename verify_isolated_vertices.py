#!/usr/bin/env python3
"""Run the exact checkers for the data behind the note on symmetric threshold circuits for the parity of the
number of isolated vertices (files under isolated_vertices/ and data/isolated_vertices/).

    python3 verify_isolated_vertices.py            run every checker (long: see the table in README_isolated_vertices.md)
    python3 verify_isolated_vertices.py --quick    pass --quick to each checker that has it (skips its slowest part)
    python3 verify_isolated_vertices.py NAME ...   run only the named checkers (measures, orbit, types, upper, circuits, rays, relax, lift15, small9, small567, small8)

Each checker is a separate program in isolated_vertices/ that reads only its own directory under data/isolated_vertices/ and prints one PASS or
FAIL line per statement. This driver prints the checker's last line and exits with status 1 if any checker failed.
Python 3.9 or later, standard library only (a few checkers say in their own docstring which optional tool they need).
"""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ORDER = ["measures", "orbit", "types", "upper", "circuits", "rays", "relax", "lift15", "small9", "small567", "small8"]


def main(argv):
    quick = "--quick" in argv
    names = [a for a in argv if not a.startswith("--")] or ORDER
    bad = 0
    for name in names:
        script = os.path.join(HERE, "isolated_vertices", "check_%s.py" % name)
        if not os.path.exists(script):
            print("MISSING  %s (no isolated_vertices/check_%s.py in this copy)" % (name, name))
            bad += 1
            continue
        has_quick = '"--quick"' in open(script, encoding="utf-8").read()   # --quick is passed only to a program that has it
        cmd = [sys.executable, script] + (["--quick"] if quick and has_quick else [])
        t0 = time.time()
        r = subprocess.run(cmd, capture_output=True, text=True)
        lines = [l for l in r.stdout.splitlines() if l.strip()]
        last = lines[-1] if lines else "(no output)"
        status = "ok" if r.returncode == 0 else "FAILED"
        print("%-9s %-6s %6.1fs  %s" % (name, status, time.time() - t0, last))
        if r.returncode != 0:
            bad += 1
            sys.stdout.write(r.stdout[-2000:])
            sys.stdout.write(r.stderr[-1000:])
    print("ALL CHECKERS PASS" if bad == 0 else "%d CHECKER(S) FAILED OR MISSING" % bad)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
