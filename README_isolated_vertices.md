# Exact checks for the note on symmetric threshold circuits for the parity of the number of isolated vertices

This part of the archive holds the data of the accompanying note, "Symmetric depth-two threshold circuits for the parity of the number of isolated vertices" (the note's appendix "Data" lists it), and a separate checking program for each data set. The programs were written independently of the programs that found the data. Every program uses exact integer and rational arithmetic, never floating point. All of them need only the Python 3.9 (or later) standard library except the checkers of the items `small567` and `small8` (and the helper `isolated_vertices/small_lib.py` of `small567`), which also need numpy (it is used for int64 arrays; the item `small8` uses scipy only in an optional sampling test). Every program prints one `PASS` or `FAIL` line per statement, ends with `ALL PASS` or `FAILED`, and exits with status 1 on any failure.

Run everything with

    python3 verify_isolated_vertices.py

or one item at a time with `python3 verify_isolated_vertices.py NAME` for NAME in `measures`, `orbit`, `types`, `upper`, `circuits`, `rays`, `relax`, `lift15`, `small9`, `small567`, `small8`. The option `--quick` is passed on to each program that has it. Each program finds its data relative to its own location (`data/isolated_vertices/<NAME>/`).

| item | statement of the note supported | program | data | time |
|---|---|---|---|---|
| `measures` | the nine signed measures of the lower-bound appendix (zero levels, fooling levels) | `isolated_vertices/check_measures.py` | `data/isolated_vertices/measures/` | under 10 seconds |
| `orbit` | the numerical conditions of the orbit lemmas for every n up to 401 | `isolated_vertices/check_orbit.py` | `data/isolated_vertices/orbit/` | about 10 seconds |
| `types` | the lists of 2-closed subgroups of S_n of small index, n = 6, 7, 8, 9, 11, 13, 15 | `isolated_vertices/check_types.py` | `data/isolated_vertices/types/` | a few seconds |
| `upper` | the upper-bound construction for every n from 10 to 200 | `isolated_vertices/check_upper.py` | `data/isolated_vertices/upper/` | about 3 minutes |
| `circuits` | the explicit circuits for n = 5, ..., 9 | `isolated_vertices/check_circuits.py` | `data/isolated_vertices/circuits/` | 15 minutes |
| `rays` | the rays and cap certificates for n = 11, 13 and for the lifts to n = 17, ..., 151 | `isolated_vertices/check_rays.py` | `data/isolated_vertices/rays/` | about 50 minutes |
| `relax` | the n = 11 relaxations with two real split orbits (967 rays) and with no real orbit (one ray) | `isolated_vertices/check_relax.py` | `data/isolated_vertices/relax/` | about a minute |
| `lift15` | the n = 15 lift of the nine-vertex base (rays, the join of the four slices and its 36 certificates) | `isolated_vertices/check_lift15.py` | `data/isolated_vertices/lift15/` | under 10 seconds |
| `small567` | the lower-bound certificates for 5, 6 and 7 vertices (15, 31 and 65 bottom gates): rays and search trees over halfspaces, the cover of all orbit multisets of total index below the bound | `isolated_vertices/check_small567.py` | `data/isolated_vertices/small567/` | about 30 minutes |
| `small9` | the lower-bound certificates for nine vertices (381 gates that are not edge-count gates): eight certificate trees, 72,855 leaves, and the cover of all orbit multisets of total index at most 400 | `isolated_vertices/check_small9.py` | `data/isolated_vertices/small9/` | about 3 minutes |
| `small8` | the lower bound for eight vertices, all four stages: 6,342 pair classes, 4,330 triples, 808 survivors, none left after stage 4 (needs numpy) | `isolated_vertices/check_small8.py` | `data/isolated_vertices/small8/` | 13 minutes on a server on which the item rays takes 10 minutes (longer on a laptop) |

Times are for one run on a laptop with a single core in use. Each section below says what its program re-derives and what it takes on trust.

## Scope of this version and what the checkers take on trust

- The lower-bound certificates of the appendix on the small cases are in the items `small567` (n = 5, 6, 7), `small8` (n = 8) and `small9` (n = 9). The circuits of the same appendix, which give the upper bounds, are included.
- The eight-vertex lower bound is in the item `small8` with all four stages: the checker re-enumerates the halfspace dichotomies and derives the funnel 6,342 pair classes, 4,330 triples, 808 survivors, none left, checking an exact fooling point or pruning record for every step; the note's reduction to the shape 56 + 28 + 8 + 70 is taken on trust.
- The rays of the lifts to n = 15 and of the two relaxations at n = 11 are in the items `lift15` and `relax`. The rays and caps for n = 13, for the single-slice relaxation at n = 11, and for the lifts of that relaxation to every odd n from 17 to 151 are in `rays`.
- The subgroup lists are included together with the GAP scripts and outputs that produced them, but the checker does not re-derive that the lists are complete.

## Signed measures of the lower bound (`isolated_vertices/check_measures.py`)

The appendix on the forced-gate argument of the accompanying note uses nine finitely supported signed measures on isomorphism classes of graphs, called sigma9, sigma10, sigma11, eta11, eta13, zeta12, zeta13, zeta14 and zeta15. Each is a list of graphs (graph6) with positive rational weights on n vertices and m edges, positive on graphs with an odd number of isolated vertices and negative on the others. Each has total mass 1 on each side, is a fooling pair up to a stated level (all profile counts up to that level cancel), and is zero at the levels of the table below. This item holds the nine lists and the checker.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_measures.py` | the checker (standard library only, exact integers and fractions) | 15 KB |
| `data/isolated_vertices/measures/CLAIMS.json` | for each measure its name, n, m, number of graphs, fooling level c and the levels q at which it is zero | 1 KB |
| `data/isolated_vertices/measures/<name>.json` | the graphs of one measure, as `["graph6", "p/q"]` pairs (nine files) | 54 KB in all |

Check it with

    python3 isolated_vertices/check_measures.py

The run takes under 10 seconds and prints, for each measure, four `PASS` lines (shape and graph count, pairwise non-isomorphism, mass, fooling pair) and one for the zero levels, then `ALL PASS`. The option `--only eta13 zeta12` restricts it to named measures.

What the checker re-derives. It decodes every graph6 string with its own decoder, counts edges and isolated vertices, tests that no two graphs are isomorphic (color refinement and exact backtracking), computes the sign of each graph from its isolated vertices, adds the weights exactly, recomputes the profile counts p_c of every graph for every c up to the claimed level and checks that the weighted sums vanish, and recomputes, for all 2^n subsets of every graph, the triples (edges inside, across, outside) that define the level counts L_q, checking that the weighted sum vanishes as a vector at every level q in the claimed set and printing the full set of levels where it vanishes. Nothing is taken on trust beyond Python itself.

Data format. `CLAIMS.json` is a list of objects `{name, n, m, N, c, Z}`. Each measure file is `{"name", "n", "m", "graphs": [["graph6", "p/q"], ...]}`. The sign and the number of isolated vertices are recomputed and not stored.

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

## Subgroups of S_n of small index (`isolated_vertices/check_types.py`)

The lower-bound proofs of the accompanying note use lists of the conjugacy classes of subgroups of S_n that are stabilizers of edge-weight vectors (2-closed subgroups) below an index bound: n = 6 (index at most 41), 7 (at most 99), 8 (at most 218), 9 (at most 400, with the type of index 504 that the note uses), 11 (at most 1,847), 13 (at most 4,718) and 15 (at most 17,874). The lists were produced with GAP. This item holds them in a plain format with generators, and a checker that re-derives everything about each listed group except the completeness of the lists.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_types.py` | the checker (standard library only; own Schreier-Sims, own automorphism-group search) | 29 KB |
| `data/isolated_vertices/types/types_n<n>.txt` | one line per class: index, order, point-orbit sizes, pair-orbit sizes, generators (seven files, n = 6, 7, 8, 9, 11, 13, 15) | 38 KB in all with the files below |
| `data/isolated_vertices/types/claims.json` | the indices and the number of classes that the note states for each n, and the statement checked for odd n | 3 KB |
| `data/isolated_vertices/types/gap_n<n>.out`, `types_list.g` | the raw GAP output and script from which the lists were made (not read by the checker) | see above |

Check it with

    python3 isolated_vertices/check_types.py

The run takes a few seconds (the option `--quick` skips the exact 2-closedness search for n = 13 and 15) and prints `PASS` lines per n, then `ALL PASS`.

What the checker re-derives, from the generators alone: the order of each group (its own Schreier-Sims algorithm), the index and its bound, the orbits on points and on pairs, that each group is 2-closed (the automorphism group of the complete graph colored by the group's pair orbits has the same order as the group, computed exactly by an individualization-refinement search), that two listed groups with equal invariants are not conjugate in S_n (exact search for a permutation carrying one partition of the pairs onto the other), that the indices and class counts agree with the statements of the note, and for n = 13 and 15 the statement of the lemma on odd n (every listed type other than Sym(Y) x Sym(complement), with |Y| = (n-1)/2, has a point orbit of size at least (n-1)/2 + 2 on which it induces the full symmetric group).

What is trusted. That each list is complete, meaning that no conjugacy class of 2-closed subgroups of the stated index range is missing, is the output of the group-theory system GAP (all conjugacy classes of subgroups of S_n for n at most 9; a recursion over maximal subgroups for n = 11, 13, 15). The checker shows that every listed group is a 2-closed subgroup of the stated index and that no two are conjugate. The GAP scripts and outputs are included so that the lists can be reproduced with GAP 4.

Data format. Lines starting with `#` are comments. Every other line has five tab-separated fields: index, order, point-orbit sizes, pair-orbit sizes (comma-separated, ascending) and generators as permutations of 1..n in cycle notation separated by spaces, with `()` for the identity.

## The upper-bound construction (`isolated_vertices/check_upper.py`)

The accompanying note gives, for every n >= 10, a symmetric circuit with sum_{q=1}^{n-4} binom(n,q) set gates and at most four edge-count gates that computes the parity of the number of isolated vertices. The proof reduces correctness to two groups of conditions on the top weights, all exact. This item holds the parameters of the construction for every n from 10 to 200 and the checker.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_upper.py` | the checker (standard library only; exact fractions) | 33 KB |
| `data/isolated_vertices/upper/parameters.json` | for each n from 10 to 200 the parameters p, epsilon, b, the shifts s_a(q), s_b(q), the top weights beta_q, the top constant and the edge-count gates, as exact fraction strings | 3.4 MB |

Check it with

    python3 isolated_vertices/check_upper.py

The run takes about three minutes (`--quick` skips the spot check of the whole circuit and the larger graph classes) and prints one `PASS` line per statement and per n, then `ALL PASS`; `--only 10,11,45` restricts it to the named n.

What the checker re-derives for each n. It evaluates every gate from its definition, as the linear form in the edge counts inside W, between W and its complement and inside the complement, by symmetry over the vertex sets T of the non-isolated vertices (every gate of a level is covered exactly once, and this is asserted), on the nine graphs with at most three edges and on all 37 classes of graphs with four or five edges and no isolated vertex, and tests the two groups of conditions (that the top sum has the right sign for every I = 0, ..., n-4, and that the sparse graphs are computed correctly) with exact integers. It checks the closed formulas of the appendix as a cross-check, solves the open interval of admissible values of b exactly and shows that the stored b lies strictly inside it and that the conditions also hold at two further rational points of the interval, counts the gates and compares the count with the bound, and runs a literal evaluation of every gate of the whole circuit on a spot check of n = 10 to 16 (one copy of each isomorphism class with at most six edges, their complements and a fixed-seed random sample).

What is trusted. The reduction itself, that the circuit is correct exactly when the conditions hold, is the argument of the appendix; the checker tests its clause-off claim on the classes with four and five edges, and tests the whole circuit only in the spot check, which is not a proof for n above 11. Python's integer and fraction arithmetic is trusted.

Data format. `parameters.json` is `{"format", "n": {"10": {...}, ..., "200": {...}}}`. For each n: `p`, `eps`, `b` (fraction strings or null), `u_rule`, `s_a` and `s_b` (lists indexed by level q = 1, ..., n-4), `beta` (the top weights, fraction strings), `top_constant`, and `edge_gates` (a list of `{"threshold": j, "weight": w}`).

## Explicit circuits for n = 5, ..., 9 (`isolated_vertices/check_circuits.py`)

The appendix on the small cases of the accompanying note gives symmetric circuits for the parity of the number of isolated vertices on 5, 6, 7, 8 and 9 vertices, with 15, 31, 65, 163 and 382 bottom gates. This item holds each circuit as a list of gate families and a checker that evaluates the circuit on every graph (on every labeled graph for n up to 7, and on one labeled copy of every isomorphism class for n = 8 and 9, which is complete because every circuit is invariant under all permutations of the vertices).

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_circuits.py` | the checker (standard library only; exact integers) | 11 KB |
| `data/isolated_vertices/circuits/circuits.json` | for each n the gate families (size of the vertex set W, the linear form in the numbers of edges inside W, across, and outside, the comparison, the threshold and the top weight), the edge-count gates, the top constant and the output threshold | 4 KB |

Check it with

    python3 isolated_vertices/check_circuits.py

The run takes about 15 minutes (n = 7 about 7 minutes, n = 9 about 8 minutes; `--only 9` runs one n) and prints `PASS` lines for the number of gates, the labeled graphs or classes tested, the number of wrong outputs (which must be 0) and the least distance of the top sum to the output threshold, then `ALL PASS`. For n = 8 and 9 the list of isomorphism classes is produced with the program `geng` of the nauty package, which must be on the path; the checker verifies that it returns 12,346 and 274,668 distinct graphs, which are the known numbers of classes, and without `geng` it skips that part, runs the fixed-seed random sample and says so on its last line. `--quick` tests a sixteenth of the labeled graphs at n = 7 and only the random sample at n = 9.

What the checker re-derives. Every gate of every circuit is evaluated from its definition on every graph tested, the number of isolated vertices of each graph is recounted, and the circuit's output is compared with the parity of that number. Python's integer arithmetic is trusted. The completeness of the list of classes for n = 8 and 9 rests on `geng`, as stated.

Not in this item. The lower-bound certificates of the same appendix (the exact certificates that no symmetric circuit with fewer gates exists) are in the items `small567` (n = 5, 6, 7), `small8` (n = 8: the staged exclusion of 162 gates; the reduction to that shape is not in this version of the data) and `small9` (n = 9).

Data format. `circuits.json` is `{"format": text, "circuits": {"5": {...}, ..., "9": {...}}}`. A circuit has `n`, `claimed_gates`, `const`, `output` (`{"op", "thr"}`), `families` (a list of `{name, size, ordered, coef: [inside, across, outside], op, thr, weight}`; a family has one gate for every vertex set of its size, and when `ordered` is false and twice the size is n only the sets containing vertex 1 are used) and `edge_gates` (`{min_edges, weight}`). A gate of a family fires when the linear form of the three edge counts satisfies the comparison with the threshold.

## Rays and cap certificates (`isolated_vertices/check_rays.py`)

The proof for two middle orbits (appendix "Computations for the two-middle-orbit bound" of the accompanying note) rests on certificates called rays. A ray is a set of non-isomorphic n-vertex graphs with m edges and positive integer weights, whose signed form (positive on graphs with an odd number of isolated vertices, negative otherwise) sums to zero and is orthogonal to all profiles of (k-1)-sets, where n = 2k+1. A ray covers a cap, the trace of a halfspace on the triangle of triples (edges inside U, edges across, edges outside) of the k-sets U, when the sum of its image over the cap is at most 0. This item holds the rays for part (a) of the appendix (n = 13, m = 10, ten rays covering all 2,690 caps of the 66 points of the triangle), for the n = 11, m = 8 relaxation in the proof of the n = 11 proposition (nine rays covering its 1,262 caps), and for part (c) (21 rays at n = 11, m = 8 whose lifts cover every cap for every n = 17, 19, ..., 151).

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_rays.py` | the checker (standard library only, exact integers) | 33 KB |
| `data/isolated_vertices/rays/rays_n13_m10.json` | 10 rays at n = 13, m = 10 (768 to 1,221 graphs each) | 1.6 MB |
| `data/isolated_vertices/rays/rays_n11_m8_base.json` | 9 rays at n = 11, m = 8 (22 to 144 graphs each) | 28 KB |
| `data/isolated_vertices/rays/rays_n11_m8_lift.json` | 12 further rays at n = 11, m = 8, used only for the lifts of part (c) | 93 KB |

Check it with

    python3 isolated_vertices/check_rays.py

or in pieces, for example `python3 isolated_vertices/check_rays.py --only A`, `--only B`, `--only C --tmin 3 --tmax 40`, `--only C --tmin 41 --tmax 70`. The option `--quick` runs part C for t = 3 to 12 only, `--jobs N` spreads the values of t over N processes, and `--count-max T` sets the largest t for which distinct caps are counted exactly (default 24). The checker prints one `PASS` or `FAIL` line per ray and per statement and ends with `ALL PASS` or `FAILED`, with exit status 1 on failure.

Runtime on the development machine (one process, CPython 3.9, memory under 1 GB): part A about 4 minutes (the ten rays have 10,000 graphs and each is expanded over all subsets and all 5-sets), part B about 7 seconds, part C about 10 seconds for the rays plus 43 minutes for t = 3 to 70 (sum of the 68 per-t times, 2,564 seconds, measured in seven separate runs on a machine that was also running other work) (the value for t = 70 alone, 3,160 points, 11,136 directions and 35,200,896 prefixes, is 153 seconds). Time for t = 3 to 22: 34 s; 23 to 40: 242 s; 41 to 52: 470 s; 53 to 60: 627 s; 61 to 65: 571 s; 66 and 67: 233 s; 68 and 69: 243 s; 70: 153 s. The time grows like the number of points times the number of directions, about the fourth power of t.

What the checker re-derives. It decodes every graph6 string, checks that it has n vertices and m edges, that each weight is a positive integer, that the graphs of a ray are pairwise non-isomorphic (exact test), and counts isolated vertices itself. It then verifies in exact integer arithmetic that the signed weights sum to zero and that, for every profile of a (k-1)-set (isomorphism type of the induced subgraph with each vertex labeled by its degree in the whole graph), the signed weighted count is zero. It computes the image of each ray on the triangle by counting all k-sets of every graph. For a point set P it enumerates all caps exactly as described in the note: it takes one integer direction strictly inside each arc between consecutive critical directions (normals of differences of two points, over the full circle), sorts P along it, and takes every prefix, including the empty set and P. Part A uses P = the full triangle with 66 points and gets 2,690 distinct caps; part B uses the full triangle of 45 points and gets 1,262 caps; both counts equal those in the note. Part C uses the full triangle with (t+9)(t+10)/2 points for every t from 3 to 70, tests every prefix along every direction against the 21 images L(sigma) convolved with q_t(i,j,l) = (-1)^t t!/(i! j! l!) (-2)^j (exact integers throughout), counts distinct caps for t up to 24 (3,752 at t = 3 and 115,310 at t = 20, the numbers of the note), and for each t prints the number of directions, the number of prefixes tested and the rays that were the first cover for some prefix when the 21 rays are tried in the order of the two files (base rays 0 to 8, then lift rays 0 to 11). The note's remark that the first eleven rays cover every t up to 47 and from 49 to 65 is an observation about its own order and is not checked here. For large t the critical directions are generated from the hexagon |dx|, |dy|, |dx+dy| <= s of possible differences of two points of the triangle of side s = 8 + t. The checker first confirms for s = 1 to 14 that this equals the set of differences of all pairs of points, and that for s = 3, 5, 8 no chosen direction is orthogonal to a difference.

What is trusted. The lifting lemma of the note (the lifted measure of a ray at n = 11 is a ray at n = 11 + 2t, m = 8 + t, with image L(sigma) * q_t) is not re-derived, and the lifted rays are not constructed; the checker verifies the cap covers for the formula. Whether the covering statements suffice for the lower bound is the reduction theorem of the note. How the rays were found plays no role.

Where the other rays are. The lifts of the n0 = 9 base rays to n = 15 and their pairwise join are in the item `lift15`, and the two-orbit relaxation at n = 11 (967 rays) and the all-free relaxation at n = 11 (one ray supported on 58 classes) are in the item `relax`; this item holds only the rays of the list above.

Data format. Each file is JSON of the form `{"n": 13, "m": 10, "rays": [{"id": 0, "y": {"<graph6>": weight, ...}}, ...]}`. A key is the graph6 string of one isomorphism class (n vertices, m edges), the value is its positive integer weight (an arbitrary-precision JSON integer, up to about 170 digits in the n = 13 file). The sign of a graph is not stored; it is +1 when the number of isolated vertices is odd and -1 when it is even.

## The n = 11 relaxations: two real orbits and all free (`isolated_vertices/check_relax.py`)

The proof of the proposition on eleven vertices in the accompanying note (the bound 3·C(11,5) + 3·C(11,1) = 1,419) rests on three computations. The one-orbit relaxation on the slice with 8 edges (9 rays) is in the item `rays`. This item holds the other two: the relaxation with two real split orbits (type of index 462) and free pools 11, 55, 110, 330 on the 1,305 classes with 9 edges, which is shown infeasible by 967 rays that cover every pair of caps of Delta_9 (1,880 caps, 1,768,140 unordered pairs with repetition), and the relaxation with no real orbit and free pools 1386, 11, 55, 110, 165 on the slice with 8 edges, which is shown infeasible by one ray on 58 classes.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_relax.py` | the checker (standard library only; exact integers; it imports the graph and cap code of `isolated_vertices/check_rays.py`, which must stay beside it) | 12 KB |
| `data/isolated_vertices/relax/relax_n11_R2x_m9.json` | the pools (index and generators), and 967 rays given as graph6 strings with positive integer weights | 1.9 MB |
| `data/isolated_vertices/relax/relax_n11_free_m8.json` | the five pools and the single ray | 3 KB |

Check it with

    python3 isolated_vertices/check_relax.py            (or --only R2x, --only free)

The run takes about a minute and prints `PASS` lines for each pool (the number of its gates, recounted), for the rays, for the number of caps (1,880) and for the pairs of caps, then `ALL PASS`.

What the checker re-derives. From the generators of each pool group it computes the orbits of the group on the 55 pairs of vertices, colors the pairs by orbit, and generates the gates of the type as the distinct images of this coloring under S_11 (it checks that their number is the index the file states). A gate sees, for a graph, the vector of the numbers of its edges in each color. For every ray it checks that the graphs have 11 vertices and the stated number of edges, are pairwise non-isomorphic, and have positive integer weights; that the signed weights (positive on an odd number of isolated vertices, negative on an even number) add up to 0; and that for every pool and every vector of color counts the signed sum of the numbers of gates seeing that vector vanishes. For the two-orbit file it enumerates the caps of Delta_9 exactly (one integer direction in each arc between consecutive critical directions, every prefix of the sorted points), computes for every ray the image of the signed weights on the points (the number of 5-sets with each triple of edge counts, summed with the signed weights), and tests every unordered pair of caps (with repetition) for a ray whose image sums to at most 0 on both caps. All arithmetic is in Python integers.

What is trusted. The lemmas of the note that turn rays of this kind into the statement about circuits, and that the pool groups listed are the groups of the note's types of those indices (`isolated_vertices/check_types.py` lists the groups of each index). The checker does not need to know that the 1,305 classes with 9 edges are all of them, since a ray on any set of graphs is a certificate. How the rays were found does not matter.

Data format. Each file is `{"format", "name", "n", "m", "k", "statement", "pools", "rays"}`; a pool is `{"name", "index", "gens"}` with the generators as 0-based permutations of the eleven vertices written as lists of images (copied from `data/isolated_vertices/types/types_n11.txt`); a ray is `{"id", "y"}` with `y` a dictionary from graph6 strings to positive integers. The weights are large (up to about 10^30) and are plain JSON integers.

## The n = 15 lift of the base of nine vertices (`isolated_vertices/check_lift15.py`)

Part (b) of the note's appendix on the computations for the two-middle-orbit bound shows that every halfspace of R^3 has, on at least one of the slices 9, 10, 11, 12 of 15-vertex graphs, a trace that is covered by the lift (with t = 3) of a ray of the base relaxation on nine vertices. This item holds the base data and the exact certificates for it.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_lift15.py` | the checker (standard library only; exact integers; it imports `isolated_vertices/check_rays.py`, which must stay beside it) | 11 KB |
| `isolated_vertices/make_lift15_certs.py` | the program that found the multipliers of the last row's file (not needed for checking; needs numpy and scipy) | 4 KB |
| `data/isolated_vertices/lift15/lift15_base.json` | for each base slice m0 = 6, 7, 8, 9: all isomorphism classes of 9-vertex graphs with m0 edges, the rays of the base relaxation (graph6 and integer weights), and 36 Farkas certificates for the join | 75 KB |

Check it with

    python3 isolated_vertices/check_lift15.py

The run takes under 10 seconds and prints `PASS` lines per slice (the classes, the rays, the caps), for the join and for the final statement, then `ALL PASS`.

What the checker re-derives. For each m0 it decodes the listed classes, checks that they are pairwise non-isomorphic and as many as the known numbers 63, 148, 345 and 771, and computes from them the points P of the 4-set triples (edges inside, across, outside) and the set M = P + Delta_3. It checks that every ray has the right graphs, weights summing to 0 with the signs of the parity of isolated vertices, and zero signed sum on every profile of a 3-set (the type of the induced graph with every vertex labeled by its degree). It enumerates all caps of M exactly (1,880, 2,624, 3,492 and 4,476 caps), convolves the image of every ray with the vector q_3 on Delta_3 and finds the caps for which no ray has a sum of at most 0 (2, 17, 17 and 21). For every choice of one such cap on each slice it tests whether the four caps are realized by one common direction of the plane (it enumerates one direction in every arc of the arrangement of all the critical directions), which leaves 36 tuples. For each of these the file gives integer multipliers for the linear system "u.(x, y) + g(m0 + 3) - th >= 1 on the points of the cap and <= -1 on the other points of M"; the checker verifies in integers that the multipliers are positive, that they combine the rows of the system to the zero vector and that their sum is positive, which shows that the system has no solution, so that no halfspace has these four traces. A tuple without a certificate fails.

What is trusted. The lifting lemma of the note and the reduction theorem that uses the covers; that the note's slice for a halfspace has a threshold that is affine in the slice total (the checker uses the form u.(x, y) + g T - th, which is that statement). How the rays and the multipliers were found does not matter.

Data format. `lift15_base.json` is `{"format", "n0", "k0", "t", "slices", "join"}` with `slices` a list of `{"m0", "classes", "rays"}` (a ray is `{"id", "y"}` with `y` from graph6 strings to positive integers) and `join` a list of `{"caps", "lambda"}`: `caps` has four lists of points `[x, y]` (the caps on the four slices, in the order of m0), and `lambda` lists triples `[slice index, [x, y], multiplier]`.

## The lower-bound certificates for nine vertices (`isolated_vertices/check_small9.py`)

The last paragraph of the appendix on the small cases proves that every S_9-symmetric depth-two threshold circuit for the parity of the number of isolated vertices has at least 381 bottom gates that are not edge-count gates. The proof covers every multiset of gate orbits of total index at most 400, except (9, 36, 84, 126, 126) of total 381 and six multisets of total at least 387, by eight relaxations, each shown infeasible by an exact certificate organized as a search tree over the halfspaces of its real orbits. This item holds those eight certificates and a checker that verifies every leaf and every tree, and then recomputes which multisets of orbits they exclude.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_small9.py` | the checker (standard library only, plus `isolated_vertices/check_rays.py` for graph6 decoding and the isomorphism test; exact integers) | 31 KB |
| `data/isolated_vertices/small9/manifest.json` | the eight certificate groups, their files and leaf counts | 1 KB |
| `data/isolated_vertices/small9/*.jsonl.gz` | the leaves (gzip, JSON lines; 72,855 leaves in all) | 59.7 MB |

Check it with

    python3 isolated_vertices/check_small9.py

The run takes about 3 minutes and prints one `PASS` line per group (leaves verified, the tree complete, the leaf count equal to the manifest's) and a `PASS` line for the cover (the shapes not excluded). `--quick` skips the two largest groups and the cover. `--selftest` adds the mutation tests, each of which must reject.

What a certificate says. A group names its real orbits (a gate type whose halfspace is a free choice, one tree branching column per profile point) and its pool types (arbitrarily many orbits of that type, so free columns). The profile of a graph for a type is the vector of its numbers of edges in the orbits of the stabilizer on pairs; the header of the checker's docstring lists every type, its structures and its profile order (for the type 378, a 5-set with a 4-cycle on the rest, the order diagonals of the cycle, sides, inside the 5-set, across was fitted: it is the only one of the 24 orders under which the 106 leaves verify). The classes are the 108 isomorphism classes of 9-vertex graphs with at most 6 edges (groups A, R0, T378) or the 63 with exactly 6 (the other five groups), as graph6 in the file header; the checker recomputes that they are pairwise non-isomorphic and as many as the known 108 and 63. The relaxation has one row per class (the output has the sign of the parity of the number of isolated vertices) and rows saying that each real gate is a halfspace of the profile space (a value is at most the top weight; three collinear profile points obey convexity of the halfspace and of its complement; orbits of the same type are sorted by top weight). A leaf fixes the 0/1 value of some profile points of some real orbits and carries integer multipliers of the rows: a Farkas ray. The checker adds the rows with their multipliers, in integers, and tests that the sum has coefficient 0 on every free column (the edge-count columns and every pool column), at most 0 on every other column that is not fixed to 0, and that the multipliers of the class rows add up to more than 0. The tree must be a complete binary tree (every internal node has the two children of one column, the sum of 2^-depth over the leaves is 1). A group with several files is one tree; leaving one file out is detected as an incomplete tree.

The cover. From the headers the checker reads, for each group, the number of real orbits of each type and the set of pool types, and enumerates all multisets of orbits over the types 9, 36, 72, 84, 126, 252, 280, 315, 378 of total index at most 400. A multiset is excluded by a group when every orbit type in it is a pool of the group or has no more orbits than the group's real orbits of that type. The checker prints the multisets that no group excludes: the single one of total 381 (one orbit each of the types 9 and 36 and 84, two of 126), none of total 382 to 386, and the rest of total at least 387. The group R0 has the pools 504, 280, 315 and the extra pools 9, 36, 72, 84, 252 (`also_pools`); the checker tests that its one leaf also has coefficient 0 on all columns of the extra pools.

What is trusted. The note's reduction of every circuit with fewer than 400 gates to a multiset of orbits of the listed types (Lemma "avg" and the list of subgroups of S_9 of index at most 400 in `data/isolated_vertices/types/`, whose completeness the checker for `types` does not re-derive), the restriction to the classes with at most 6 edges (it only removes constraints), the sorting of the top weights of orbits of the same type, and Python. How the leaves were found does not matter. The groups C and M1 (two real orbits of type 126, pools 9 and 9, 36) that excluded smaller multisets in earlier versions of the argument are not needed for 381 and are not in this item.

Data format. Each file starts with a header line {"format": "iso9-farkas-1", "name", "edges": "6" or "<=6", "orbits": [{"type", "kind": "b" real or "p" pool}, ...] (real orbits first), "also_pools", "classes", "points": {type: [profile points in the order the leaves use]}, "triples": {type: [[a, b, c], ...] indices of collinear points}} and then one line per leaf {"fix": [[orbit, point index, 0 or 1], ...], "ray": {row: integer multiplier}}. A row is "g:<graph6>" (the class row), "b:k:j" and "f:k:j" (the top weight bounds the value at point j of orbit k; the value is at least the top weight, allowed only at a leaf that fixes the value to 1), "r:k:i" and "s:k:i" (the i-th listed triple, for the halfspace and for its complement) or "o:k" (orbit k has top weight at least that of orbit k + 1, of the same type).

Mutation tests. `--selftest` corrupts each group in eleven ways (one multiplier changed, a row dropped, a negative multiplier added, one fixing flipped, all class signs or one class sign flipped, the two ray families exchanged, the class of every class row shifted, the type of the first real orbit changed, two profile points exchanged in the header, a false claim of an extra pool) and requires that every corrupted copy verifies no leaf (on the first 1,500 leaves of the group) or is rejected by the header test; a mutation that cannot act on a group (no such rows) is reported as `n/a`.

## The lower-bound certificates of the small cases n = 5, 6, 7 (`isolated_vertices/check_small567.py`)

The note's appendix on the circuits and certificates for the small cases shows that no S_n-symmetric depth-two threshold circuit with fewer than 15, 31 and 65 bottom gates computes the parity of the number of isolated vertices of a graph on n = 5, 6 and 7 vertices (the circuits with 15, 31 and 65 gates are in the item `circuits`). This item holds the lower-bound certificates and a checker. It needs numpy and Python 3.9 or later; every statement is decided in exact integer arithmetic.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_small567.py` | the checker | 12 KB |
| `isolated_vertices/small_lib.py` | the library of the checker: graphs, types, gates, the enumeration of all halfspace dichotomies, the node test (it must stay beside the checker) | 30 KB |
| `isolated_vertices/mutate_small.py` | the mutation test of the checker (not needed for checking) | 11 KB |
| `data/isolated_vertices/small567/small_n5.json` | n = 5: the 34 classes, the three types, the rays and the tree for the 10-orbit with three level sets | 1 KB |
| `data/isolated_vertices/small567/small_n6.json` | n = 6: the 156 classes, the six types, the rays for the two maximal fooled sets of types, and the search trees for one B-orbit with one P-orbit (445 children) and one M-orbit with one P-orbit (292 children) | 189 KB |
| `data/isolated_vertices/small567/small_n7.json` | n = 7: the 1,044 classes, the four types, one ray, and three search trees (1,303, 1,119 and 1 nodes) | 2.0 MB |

Check it with

    python3 isolated_vertices/check_small567.py [--only 5|6|7]

The run takes about 30 minutes (n = 5: seconds; n = 6: about 8 minutes; n = 7: about 22 minutes) and prints one `PASS` line per statement, then `ALL PASS`. The mutation test is `python3 isolated_vertices/mutate_small.py 5|6|7 [--quick]`; every mutation of a data file listed there must make the checker fail.

The statement, in the terms of the checker. A *type* is a coloring of the pairs of vertices, and its *gates* are the distinct images of the coloring under relabeling; a gate of the type reads the numbers of edges in the blocks and compares a linear form of them with a threshold. For a set of fixed gates and a set of free types, a *ray* is a nonnegative nonzero integer vector y on the isomorphism classes of graphs such that (R1) the signed weights s(G) y(G) (s = +1 for an odd number of isolated vertices, else -1) add up to 0 on every edge count, (R2) y is orthogonal to the signed count column of every fixed gate and (R3) to the signed count of every gate of every free type at every value of its block counts. A ray shows that no circuit consisting of the fixed gates' orbits, arbitrary gates of the free types and gates that read only the edge count computes the parity. A *node* is a certificate that this holds for every halfspace dichotomy of the grid of a *slot* type: the listed vectors satisfy R1-R3 for the node's fixed gates and free types, and every dichotomy is either killed (some listed vector gives it the value 0, or two give it opposite signs, so a positive combination is a ray) or matched, up to adding a function of the edge count and a nonzero factor, by the last fixed gate of a child node. The checker lists the dichotomies itself: for every cell of the arrangement of critical directions (up to 453,016 for n = 7) it sorts the grid points and takes every prefix. It checks that the number of distinct orders found equals the number of cells given by a separate formula (for three block counts 2 + 2 times the sum, over the rays at which critical planes meet, of the number of planes minus 1), and it prints the number of dichotomies found. These can be compared with the numbers in the note: for n = 6, 2,724 for the vertex type, 3,044 for B, 1,672 for M and 244,588 for P; for n = 5, 22,618 for the 10-orbit with three level sets.

Three node variants shorten the n = 7 trees. A node with a `slice` number m restricts the grid of its slot to the block counts that belong to graphs with exactly m edges (an edge-count gate is an arbitrary function of the edge count, so the restriction of R1-R3 to the graphs with m edges is a valid relaxation, with all vectors supported on that slice) and must kill every dichotomy. A node of kind `ray` is a leaf with a ray for its fixed gates. A node of kind `runs` fixes a full set of orbits and allows one more gate that reads only the edge count, a step at t: for t = none and for every t = 1, ..., 21 it holds a vector y with the signed weights adding up to 0 in total and over the graphs with at least t edges, orthogonal to the fixed gates' columns. Such a vector is not balanced on every edge count, so the identification of columns up to a function of the edge count, which is sound for rays, is not used on the way to a `runs` node: there every dichotomy that stays alive must be matched by a child that carries its own column, up to a constant, a nonzero factor and complement, and the `runs` node then carries the columns of the real gates.

What is in each n = 7 claim (the checker's cover step shows that these claims cover all 34 multisets of orbits of the four types of total index at most 64). The types are V (index 7, blocks 6 + 15), E (21, the 5 | 2 split, blocks 1 + 10 + 10), D (35, the 4 | 3 split, blocks 3 + 6 + 12) and F (42, the 5 | 1 | 1 split). (1) Free V, E, F: one ray, for all circuits without a D orbit. (2) D, E, V (at most one edge-count gate): the root fixes a D orbit, with 64 vectors that leave 1,164 dichotomies of the 6,159,880 alive (1,118 distinct columns); 1,115 of them have a child with a `slice` (slice 4 for 10, slice 5 for 405, slice 6 for 700) that kills every E dichotomy on that slice with free V, and 3 have a child that goes on: every E dichotomy that stays alive (57, 56 and 57 distinct columns), then every V dichotomy (a pair node with no free type), then 10 triples, each with its own `runs` node of 22 vectors (one E node has four further E columns that agree with it only up to a non-constant function of the edge count; each has its own copy of the V node and its own `runs` node). (3) D, E with no V and any number of edge-count gates: the same root, the 1,115 slice children and, for the 3 remaining D, a node that kills every E dichotomy with no free type (30 vectors). (4) D with any number of V orbits and edge-count gates and no E: one node (30 vectors) kills every D dichotomy. The note's own counts of the same search (1,164 D, 259 pairs, 10 triples) count dichotomies, whereas the children here are one per distinct column after the identification, except on the way to a `runs` node; the 1,164 agrees, the 10 triples are the 10 `runs` nodes, and the checker does not compare the note's 259 pairs with the 170 pair nodes (57 + 56 + 57) here.

What the checker re-derives. The classes (graph6 decoding, pairwise non-isomorphism by canonical forms, their number against Burnside's count), the types (for n = 5 all 115,975 partitions of the ten pairs, listing the closed types of index at most 14; for n = 6 and 7 the indices and the closedness of the listed types), every gate count and every vector condition, the halfspace dichotomies of every slot grid, the kill test and the matching of every non-killed dichotomy with a child, and the case analysis over all multisets of orbits whose total index is below the bound (each must be covered by a claim of the file).

What is trusted. The lemmas of the note that reduce a circuit with fewer gates to a union of orbits of closed types and edge-count gates (the averaging lemma and Lemma F of the note, and the exclusion of the orbits that are too large), that the lists of closed types of index below the bound for n = 6 and 7 are complete (GAP, item `types`; for n = 5 the checker derives the list), and Python and numpy. How the vectors and children were found does not matter. A claim with no free type (the circuits that have only edge-count gates) is also in the file for n = 5 and 6; any other free claim implies it.

Data format. Each file is `{"format", "n", "bound", "classes", "types", "nodes", "claims", "statement"}`. `classes` lists the graph6 strings of the isomorphism classes; `types` maps a type name to the list of the block numbers of the pairs in the order (0,1), (0,2), (1,2), (0,3), (1,3), (2,3), ...; a vector is a dictionary from graph6 strings to positive integers; a node is `{"kind": "tree", "fixed": [[type, c, t], ...], "free": [type, ...], "slot": type, "vertices": [vector, ...], "children": [node id, ...]}` where the fixed gate [type, c, t] is the halfspace c.q >= t of the block counts q (the optional field `slice` is described above); `{"kind": "ray", "fixed", "free", "vertices"}` is a ray node; `{"kind": "runs", "fixed", "rays": {"none": vector, "1": vector, ...}}` is a runs node. A claim is either `{"types": [...], "node": id}` (a ray for free types) or `{"orbits": [...], "extra": [...], "root": id}` (a search tree for exactly these orbits plus any number of orbits of the extra free types), with the optional `edge_limit` (the largest number of edge-count gates the claim handles) and `runs` (the leaves are runs nodes).

## The lower bound for eight vertices, all four stages (`isolated_vertices/check_small8.py`)

The appendix on the small cases proves that no S_8-symmetric depth-two threshold circuit for the parity of the number of isolated vertices has 162 bottom gates, so that 163 is the exact size. After the note's reduction (taken on trust here) the only shape of size 162 is one orbit each of the four gate types D (a 3-set, 56 gates), S (a pair, 28), V (a vertex, 8) and F (a 4-set against its complement, 70) and no gate that reads only the number of edges. The proof is a four-stage exclusion of every choice of the four gates' halfspace dichotomies on the slices 0..11 (a slice is the set of graphs with m edges), and **this item holds all four stages**: 6,342 classes of pairs of cuts of D and S on the slices 5..11 are left after stage 1, 4,330 triples (D, S, V) after stage 2, 808 quadruples (D, S, V, F) after stage 3, and none after stage 4.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_small8.py` | the checker: graphs, enumeration of all halfspace dichotomies, stage 4 (needs numpy; scipy only for the optional sampling test) | 33 KB |
| `isolated_vertices/check_small8_s123.py` | stages 1 to 3 (imported by `check_small8.py`) and their mutation tests | 40 KB |
| `data/isolated_vertices/small8/classes8.g6` | the 12,346 graphs on eight vertices, one per isomorphism class (graph6) | 86 KB |
| `data/isolated_vertices/small8/survivors.json` | the 808 quadruples that stage 3 leaves (the checker derives the same list), as the cuts of the four gates on slices 5..11 | 208 KB |
| `data/isolated_vertices/small8/stage1_pools.json.gz` | stage 1: 4,491 exact points (slices 5..11), each balanced with every F and V value balanced | 466 KB |
| `data/isolated_vertices/small8/stage2_pairs.json`, `stage2_pools.json.gz`, `stage2_wit.npz`, `stage2_leaves.jsonl.gz` | stage 2: the 6,342 pair classes, the pool points, one pruning record (at most four pool points) for each pruned search node, one fooling point for each leaf the pools do not prune | 858 KB for the records |
| `data/isolated_vertices/small8/stage3_triples.json`, `stage3_pools.json.gz`, `stage3_samples.jsonl.gz`, `stage3_points.jsonl.gz` | stage 3: the 4,330 triples, the pool points, the exact sample points of the slice filters, one exact fooling point for each candidate quadruple the filters leave except the 808 survivors | 693 KB for the samples |
| `data/isolated_vertices/small8/stage4_0.jsonl.gz` | stage 4: one exact fooling point for each of 83,208 nodes of the search (gzip, JSON lines) | 1.1 MB |
| `data/isolated_vertices/small8/manifest.json` | counts the checker compares with | 767 bytes |

Check it with

    python3 isolated_vertices/check_small8.py

The run takes 13 minutes on a server on which the item rays takes 10 minutes (longer on a laptop). `--quick` checks the first 40 survivors of stage 4 only and skips stages 1 to 3, `--no-stages123` runs stage 4 only, `--no-sample` skips the optional sampling test (which needs scipy). `--selftest` adds the mutation tests, each of which must reject.

What is checked. A CUT of a gate type on a slice is the set of profile values at which the gate fires; a circuit of the shape above gives one cut per type and slice, and on the slices 0..11 the four cuts together come from one halfspace of the profile space for each type (a threshold gate of the profile). A FOOLING POINT for a choice of cuts on some slices is a vector y > 0 on the classes of those slices with sum s_G y_G = 0 (s_G = +1 for an odd number of isolated vertices, else -1) and, for each type, sum s_G y_G N(G) = 0, where N(G) is the number of structures of that type at which the gate fires; such a point shows that no top weights separate odd from even classes, so the choice is not a circuit. The program (a) decodes the 12,346 graphs and tests that they are pairwise non-isomorphic; (b) builds, directly from the edges, the profile of each structure (D: edges inside the other five vertices, between, inside the 3-set; S: inside the other six, between, the pair's edge; V: the degree and the other edges; F: inside the 4-set, between, inside the rest); (c) enumerates all halfspace dichotomies of the profile points of slices 0..11 for each type (planes through three affinely independent points together with all lower-dimensional dichotomies of the points on the plane; the enumerator is first tested on random point sets against the closed count and by a linear program, and sampled real halfspaces with a prescribed cut on the slices 5..11 must have their cuts on slices 0..4 among the enumerated extensions) and records every signature of a gate on the slices 5..11; (d) derives the funnel:

- **Stage 1** (D and S, with F and V "whole", meaning that every F and V value is balanced on its slice). On each slice a pair of cuts (D, S) is fooled when 0 lies in the convex hull of the pairs of images (D, S) of the exact pool points of that slice (an exact test with a witness of at most three points). The pairs of signatures that survive every slice are grouped by global complement (complementing a gate on every slice negates its images, so one representative per class suffices), and the same hull test over the pool points of all seven slices fools all classes but 6,342 (25,368 pairs). No per-pair record is needed: the checker finds each witness itself.
- **Stage 2** (V single, F whole). For each of the 6,342 classes, a depth-first search over the 884 signatures of V (one of each complement pair) by slices 5, 6, ..., 11. A search node fixes V on the first l slices and leaves it whole on the others; it is pruned when 0 lies in the convex hull of the 3-vectors (D, S, V images) of at most four exact pool points, named in a data record and re-verified in integers; a leaf the pools do not prune carries one exact fooling point or is ALIVE. What is left, 4,330 triples, must equal `stage3_triples.json`.
- **Stage 3** (F single). For each triple, slice by slice, a canonical cut of F on the slice is fooled when two exact samples (a slice's part with D = S = V = 0 in total, the other slices contributing pool points) have F images on opposite sides of 0 (or one of them 0); the checker derives the fooled cuts from the samples, removes every F signature with a fooled cut on some slice, and for each F signature that remains takes a data record, an exact global fooling point, and verifies it in integers. The F signatures without a point are the survivors; they must be exactly the 808 of `survivors.json`.
- **Stage 4** (the survivors, slices 4, 3, 2, 1, 0, searched as a tree over the cuts of the four gates on those slices): a node of the search is covered by a verified fooling point or has all its children, and an uncovered node at depth 5 is a failure.

What is trusted. The note's reduction to the shape 56 + 28 + 8 + 70 (the list of gate types of index at most 163 and the subgroup tables of the item `types`), the completeness of the dichotomy enumeration (tested as above, not proved), and Python and numpy. How the pools, records, samples and fooling points were found does not matter: every one is verified in integers, and every count of the funnel is derived by the program. The 163-gate circuit that gives the upper bound is in the item `circuits`.

Data format. A mask is an integer whose bit p says that the gate fires at the p-th profile point of the slice, the profile points of a type on a slice being those profile tuples that occur at some class with m edges, in increasing lexicographic order. A point is a list [[class index into classes8.g6, positive integer], ...]. `stage2_wit.npz` holds four arrays of one row per pruned node: the pair index (position in the sorted list of the 6,342 class representatives, as in `stage2_pairs.json`), the level l (1..7), the first row of the node's V signatures (rows of the 884 V signatures sorted by their masks on slices 5..11), and up to four references 256·c + r (c = slice − 5; r < 128: the r-th point of that slice's F pool, valid when c < l; r ≥ 128: the (r − 128)-th point of the FV pool, valid when c ≥ l; 65535 = none). A line of `stage2_leaves.jsonl.gz` is {"p": pair index, "r": row of a V signature, "y": point}. A line of `stage3_samples.jsonl.gz` is {"t": triple index, "m": slice, "y": point on the slice, "o": [[slice, pool point, positive integer], ...]}; a line of `stage3_points.jsonl.gz` is {"t": triple index, "f": rank of the F signature among the F signatures sorted by their masks, "y": point}.

Mutation tests. `--selftest` corrupts a sample of 300 points of each kind (the pool points, the leaf points, the samples and the global points) in five ways (one weight raised by one, one weight made zero, one weight made negative, one entry dropped, one class replaced by a class of the other sign on the same slice) and, in the global points, one mask bit flipped at a profile point that changes a sum, and in the samples one pool multiplier raised by one; each corrupted copy must be rejected. A pruning record cut down to its first point must be rejected unless that point's image is 0. One pruning record, one leaf point, one global point and all the samples of one triple are removed in turn and the replay must then fail or lose a count. For stage 4 it also corrupts a sample of 300 fooling points in seven ways and removes one fooling point. A mutation that cannot act on a point is reported as `n/a`.
