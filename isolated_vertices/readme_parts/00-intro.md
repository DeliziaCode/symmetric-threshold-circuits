# Exact checks for the note on symmetric threshold circuits for the parity of the number of isolated vertices

This part of the archive holds the data of the accompanying note, "Symmetric depth-two threshold circuits for the parity of the number of isolated vertices" (the note's appendix "Data" lists it), and a separate checking program for each data set. The programs were written independently of the programs that found the data. Every program uses exact integer and rational arithmetic, never floating point. All of them need only the Python 3.9 (or later) standard library except the checkers of the items `small567` and `small8` (and the helper `isolated_vertices/small_lib.py` of `small567`), which also need numpy (it is used for int64 arrays; the item `small8` uses scipy only in an optional sampling test). Every program prints one `PASS` or `FAIL` line per statement, ends with `ALL PASS` or `FAILED`, and exits with status 1 on any failure.

Run everything with

    python3 verify_isolated_vertices.py

or one item at a time with `python3 verify_isolated_vertices.py NAME` for NAME in `measures`, `orbit`, `types`, `upper`, `circuits`, `rays`, `relax`, `lift15`, `small9`, `small567`, `small8`. The option `--quick` is passed on to each program that has it. Each program finds its data relative to its own location (`data/isolated_vertices/<NAME>/`).

| item | statement of the note supported | program | data | time |
|---|---|---|---|---|
| `measures` | the nine signed measures of the lower-bound appendix (zero levels, fooling levels) | `isolated_vertices/check_measures.py` | `data/isolated_vertices/measures/` | {{time measures}} |
| `orbit` | the numerical conditions of the orbit lemmas for every n up to 401 | `isolated_vertices/check_orbit.py` | `data/isolated_vertices/orbit/` | {{time orbit}} |
| `types` | the lists of 2-closed subgroups of S_n of small index, n = 6, 7, 8, 9, 11, 13, 15 | `isolated_vertices/check_types.py` | `data/isolated_vertices/types/` | {{time types}} |
| `upper` | the upper-bound construction for every n from 10 to 200 | `isolated_vertices/check_upper.py` | `data/isolated_vertices/upper/` | {{time upper}} |
| `circuits` | the explicit circuits for n = 5, ..., 9 | `isolated_vertices/check_circuits.py` | `data/isolated_vertices/circuits/` | {{time circuits}} |
| `rays` | the rays and cap certificates for n = 11, 13 and for the lifts to n = 17, ..., 151 | `isolated_vertices/check_rays.py` | `data/isolated_vertices/rays/` | {{time rays}} |
| `relax` | the n = 11 relaxations with two real split orbits (967 rays) and with no real orbit (one ray) | `isolated_vertices/check_relax.py` | `data/isolated_vertices/relax/` | {{time relax}} |
| `lift15` | the n = 15 lift of the nine-vertex base (rays, the join of the four slices and its 36 certificates) | `isolated_vertices/check_lift15.py` | `data/isolated_vertices/lift15/` | {{time lift15}} |
| `small567` | the lower-bound certificates for 5, 6 and 7 vertices (15, 31 and 65 bottom gates): rays and search trees over halfspaces, the cover of all orbit multisets of total index below the bound | `isolated_vertices/check_small567.py` | `data/isolated_vertices/small567/` | {{time small567}} |
| `small9` | the lower-bound certificates for nine vertices (381 gates that are not edge-count gates): eight certificate trees, 72,855 leaves, and the cover of all orbit multisets of total index at most 400 | `isolated_vertices/check_small9.py` | `data/isolated_vertices/small9/` | {{time small9}} |
| `small8` | the lower bound for eight vertices, all four stages: 6,342 pair classes, 4,330 triples, 808 survivors, none left after stage 4 (needs numpy) | `isolated_vertices/check_small8.py` | `data/isolated_vertices/small8/` | {{time small8}} |

Times are for one run on a laptop with a single core in use. Each section below says what its program re-derives and what it takes on trust.

## Scope of this version and what the checkers take on trust

- The lower-bound certificates of the appendix on the small cases are in the items `small567` (n = 5, 6, 7), `small8` (n = 8) and `small9` (n = 9). The circuits of the same appendix, which give the upper bounds, are included.
- The eight-vertex lower bound is in the item `small8` with all four stages: the checker re-enumerates the halfspace dichotomies and derives the funnel 6,342 pair classes, 4,330 triples, 808 survivors, none left, checking an exact fooling point or pruning record for every step; the note's reduction to the shape 56 + 28 + 8 + 70 is taken on trust.
- The rays of the lifts to n = 15 and of the two relaxations at n = 11 are in the items `lift15` and `relax`. The rays and caps for n = 13, for the single-slice relaxation at n = 11, and for the lifts of that relaxation to every odd n from 17 to 151 are in `rays`.
- The subgroup lists are included together with the GAP scripts and outputs that produced them, but the checker does not re-derive that the lists are complete.
