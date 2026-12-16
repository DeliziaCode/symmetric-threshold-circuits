## Numerical conditions of the orbit lemmas (`isolated_vertices/check_orbit.py`)

The appendix "Orbit lemmas" of the accompanying note proves that a vector whose orbit is below a given index bound is set-type, using Bochert's bound and the structure of imprimitive groups. Each proof needs a few numerical conditions, which the note says were verified by exact integer computation for every n up to 401 (for example d!/R_s >= 2, P(d;r,l) >= R_s for every r >= 3, l >= 2 with r*l = d, and ceil(d/2)! >= R_s, where R_s = B/binom(n,s) and B is the index bound of the lemma at hand). This item holds the list of all such conditions with their ranges and the checker that recomputes them. It also checks the statement of the lemma on the imprimitive count (P(d;r,l) >= binom(d,floor(d/2)) for r >= 3, l >= 2, d = r*l >= 8, and P(d;2,d/2) = binom(d,d/2)/2) for every d up to 400.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_orbit.py` | the checker (standard library only, exact integers and rationals) | 20 KB |
| `data/isolated_vertices/orbit/conditions.json` | the conditions in machine-readable form, 151 families, with the exceptions the note states | 84 KB |
| `data/isolated_vertices/orbit/CONDITIONS.md` | the same conditions as a table (lemma, range of n, condition in plain notation, line of the note's source, stated exceptions) | 60 KB |
| `data/isolated_vertices/orbit/results.txt` | the checker's own table, one line per family and per value of n, with the smallest margin and the failing cases | 1.1 MB |

Check it with

    python3 isolated_vertices/check_orbit.py

The run takes about ten seconds and prints one `PASS` line per family (number of cases, range, and the list of failing cases, which must equal the exceptions the note states), then compares its recomputed table with `results.txt` and `CONDITIONS.md`, and ends with `ALL PASS`. The options `--write-table` and `--write-conditions-md` regenerate those two files.

What the checker re-derives. Every case of every family is evaluated with Python integers and exact rationals (pairs of integers compared by cross multiplication, tested against `fractions.Fraction` at the start); no floating point decides anything. A family passes only if the set of cases where its inequality is false equals the stated exceptions exactly. The stated exceptions are the failures of ceil(d/2)! >= R_s at s = 0 for n = 10, 12, 14 (Lemma "orbits below binom(n+1,n/2)"), and, for the run of the B* lemma at n = 10, the failures of ceil(d/2)! >= R_0, of k! > 120 and of binom(k,2) >= 28. Rows marked `supplementary` are inequalities and numbers that the proofs use in passing (identities between binomial coefficients, ratios such as B/binom(n,k) < 2, the constants 630, 2310, 30030, 6435); rows marked `computed` are the ones the note attributes to computation.

What is trusted. Bochert's theorem, Jordan's theorem, the group theory of the proofs, and the estimates for n above 401 (which the note proves by hand) are not checked here. That the list of conditions is the list that the proofs need is a matter of reading the note; each row of `CONDITIONS.md` gives the line of the note's source it comes from.

Data format. `conditions.json` has the keys `definitions` and `families`. A family has an `id`, the `lemma` and source `line`, a human `range` and `text`, a `kind` (`computed` or `supplementary`), a list of `steps`, the expressions `lhs` and `rhs`, an operator `op` (one of `>=`, `>`, `<=`, `<`, `==`) and a list of `exceptions`. The steps run in order and build the cases: `{"loop": v, "from": e, "to": e}` (inclusive; optional `step`, and optional `divides` to keep only divisors), `{"loop": v, "values": [...]}`, `{"def": name, "expr": e}`, and `{"where": e}` to skip a case. The expressions use integers, names defined earlier, `+ - * // % **`, `/` (exact), comparisons, `if ... else`, and the functions `fact`, `binom`, `P(d,r,l)`, `chain`, `primorial`; the checker rejects floating-point constants. An exception is a dictionary giving every loop variable of the family. In `results.txt`, `slack` is lhs/rhs for `>=`, `>` and `==`, and rhs/lhs for `<=` and `<`, so a condition holds exactly when the slack is at least 1 (strictly above 1 for strict operators); values are truncated decimals computed with integers.
