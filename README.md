# Symmetric threshold circuits for graph parities: Lean development and exact-arithmetic checks

**In short.** A symmetric circuit is one that treats every vertex of a graph alike: renaming the vertices only reshuffles its gates. This repository machine-checks that every such depth-two threshold circuit deciding whether a graph on n vertices has an odd number of isolated vertices needs at least C(n, ⌊n/2⌋) gates (about 2^n/√n) for every n ≥ 10, a bound that is within a factor of about √n of the best construction; the proof is in Lean 4 with Mathlib, and the computer-assisted steps come with exact certificates and a verifier. Archived on Zenodo; the DOI [10.5281/zenodo.24712197](https://doi.org/10.5281/zenodo.24712197) always points to the latest version, and version 1.0 is [10.5281/zenodo.24712198](https://doi.org/10.5281/zenodo.24712198).

Formal and computational companion to the paper "Exponential lower bounds for vertex-symmetric
depth-two threshold circuits computing graph parities" by Timothy Werby (in preparation). The paper
studies S_n-symmetric weighted THR-of-THR circuits for the parities of the number of isolated
vertices, triangles and components of an n-vertex graph. This repository has two independent parts.
Nothing here is needed to read the paper, and nothing needs a network connection except fetching
Mathlib. Names such as Theorem K2a, E3, E1, M, Lemma E or `cor:O` in comments refer to the labelled
statements of the paper and its long version.

## 1. Lean development (`lean/`)

A standalone Lake project (package `symmetric-threshold-circuits`, library `SymmetricThresholdCircuits`, root module
`SymmetricThresholdCircuits`) with the files that the paper's Lean appendix names, including `mainGate_ISO_ge10` (the
main bound for every n >= 10), the least-support theorems, Bochert's bound and the ported
Dixon-Mortimer files.

- Toolchain: `leanprover/lean4:v4.36.0` (`lean/lean-toolchain`); Mathlib `v4.36.0`, pinned by
  commit in `lean/lake-manifest.json`.
- Build: `cd lean && lake exe cache get && lake build`
- Axiom report: `cd lean && lake env lean AxiomCheck.lean` prints `#print axioms` for 222
  declarations, including the Main Theorem form `SymmetricThresholdCircuits.mainGate_ISO_ge10` and the least-support
  theorems `thmK2a`, `thmE3`, `thmE6`, `theoremM`, `bochert_fact`. Expected: only `propext`,
  `Classical.choice`, `Quot.sound` (four declarations use only `propext` and `Quot.sound`). The
  recorded output is `lean/axiom-check-output.txt`. Check for gaps with
  `grep -rw sorry lean/SymmetricThresholdCircuits lean/AxiomCheck.lean` (no output).
- Where each paper statement lives: the table in the paper's Appendix "Lean development" (one file
  per theorem under `lean/SymmetricThresholdCircuits/`; the Dixon-Mortimer small-index port is in `lean/SymmetricThresholdCircuits/DixonMortimerPort/`).
- Hypotheses that remain hypotheses: the Lean theorems for parity of triangles and of components
  (least support) take the base certificates (`TriBaseCertificates`) and the least-support input as
  explicit hypotheses, as the paper says. `verify.py` below re-checks those certificates outside Lean.

## 2. Certificates and verifier (`data/`, `verify.py`)

`python3 verify.py` (Python 3.9 or later, standard library only; measured at about 70 seconds on a 16-core Linux server for version 1.1, against about 20 seconds on a laptop for version 1.0, because of the p = 11 and p = 12 certificates) re-checks in exact
rational or integer arithmetic and prints PASS or FAIL per item. `python3 verify.py --quick` skips the n = 6
lower-bound items (about 66 seconds on the same server, since the triangle certificates dominate). Exit code 1 if any item fails.

| Item | Supports | Data |
|---|---|---|
| ⊕TRI base fooling certificates, p = 4..10 (level p-4) | Theorem on triangle parity (E3), step 1 | `data/tri_base_certificates.txt` |
| ⊕TRI base fooling certificates, p = 11 (slice m = 22, 93 graphs) and p = 12 (slice m = 24, 552 graphs), all 4-regular, level p-4; added in version 1.1 | Theorem on triangle parity (E3), step 1b, in the full draft of the paper (see below) | `data/tri_base_certificates.txt` |
| ⊕COMP fooling pair built from the closed formula, n = 7, 8, 10, 11 (level n-4 fooled, level n-3 not) | Theorem `thm:C` (components), lower bound n-3 | formula in `verify.py` |
| 15-gate symmetric circuit for ⊕ISO_5 on all 1,024 labelled graphs | Proposition "small cases" (b), upper bound | `data/circuit_n5.json` |
| 31-gate symmetric circuit for ⊕ISO_6 on all 32,768 labelled graphs, exact integer weights | Proposition "small cases" (c), upper bound | `data/circuit_n6.json` |
| s_sym(⊕ISO_5) >= 15: 4 closed types, fooling vectors, 22,618 dichotomy certificates, case analysis (4 items) | Proposition "small cases" (b), lower bound | `data/lower_n5.json`, `data/lower_regions.sage` |
| s_sym(⊕ISO_6) >= 31: 7 closed types, dichotomy lists B, M, P, two fooled families, case analysis, shapes B+P and M+P (7 items) | Proposition "small cases" (c), lower bound | `data/lower_n6.json`, `data/lower_n6_dichotomies_P.txt.gz`, `data/lower_n6_types_gap.txt`, `data/lower_regions.sage` |

Certificate format is described at the top of `data/tri_base_certificates.txt`. The
verifier uses its own graph6 decoder and its own profile canonical form (colour refinement and
exhaustive search inside colour classes), so it is independent of any other code. A
modified certificate or circuit makes it print FAIL (tested by changing one weight and one
threshold).

### Lower-bound certificates (n = 5 and n = 6)

Model, as in the paper's definitions: an S_n-symmetric weighted THR-of-THR circuit for the parity of the
number of isolated vertices, with one top weight and one top threshold per orbit of bottom gates.
The following reductions are mathematical arguments given in the paper (Section on exact values for n = 5 and n = 6, Proposition "exact values"); they are not machine-checked:

1. The stabiliser of a gate is a closed group K(P), the group fixing every orbit of itself on the pairs, so a
   gate orbit has a closed type P (a partition of the pairs into blocks) and index n!/|K(P)| gates. A circuit
   with at most s gates uses only closed types of index at most s.
2. A gate of type P depends only on its block counts q, i.e. it is a halfspace dichotomy {q : c.q >= t} of the
   block-count grid. Its orbit sum on a graph G is N_z(G) = sum over q in z of cnt[G][q], where cnt[G][q] is
   the number of relabellings pi with block counts of pi.G equal to q, divided by |K(P)|.
3. Orbit-1 gates (edge-count thresholds) and the constant are relaxed to arbitrary functions of the edge count
   m, which only enlarges the circuit class ("layers": sum of y_G s_G over each edge-count slice is 0).
4. Farkas (easy direction): if y >= 0, y != 0, has sum_G y_G s_G f(G) = 0 for every layer and for the column
   f = N_z of every orbit of the circuit, then no circuit of that shape computes the parity (s_G = +1 or -1 for
   odd or even number of isolated vertices). Such a y is a "fooling vector".

What `verify.py` re-checks, in exact integer arithmetic, with its own enumeration of the isomorphism classes
(34 classes at n = 5, 156 at n = 6), of the relabellings and of the block-count tables:

n = 5 (`data/lower_n5.json`, 4 items). (a) The closed types of orbit size at most 14 are re-derived from all 156
subgroups of S_5: constant (1), vertex type 4|6 (5), type 1|3|6 (10), type 5|5 (12). (The partitions 1|9, 3|7
and 4|6 of orbit size 10 are not closed; their gates are gates of type 1|3|6.) (b) Integer fooling vectors for the
orbit-1-only case and orthogonal to every grid point of the vertex type and of the 5|5 type, which kills every
column of those types at once. (c) For type 1|3|6, each of its 22,618 halfspace dichotomies (empty and full included; they give 22,608 distinct orbit-sum columns, the paper's count of programs) (rows c0 c1 c2 t,
re-evaluated with >=) has a listed fooling vector orthogonal to its column (393 distinct vectors). (d) Every
multiset of orbits of total size at most 14 is refuted, so s_sym(parity of isolated vertices on 5 vertices) >= 15;
with the 15-gate circuit above the value is exactly 15.

n = 6 (`data/lower_n6.json`, 7 items). (a) The 7 closed types (indices 1, 6, 10, 15, 15, 20, 30) are closed with
the stated indices. (b) Halfspace dichotomies of the grids B (9|6), M (3|12) and P (6|8|1): every listed integer
(c, t) is re-evaluated with >=, and the number of distinct dichotomies equals the Sage region count (3,044,
1,672, 244,588). (c) Exact integer fooling vectors for the two maximal fooled sets of types {V,P,Q} and {V,B,M,S}.
(d) Enumeration of all multisets of non-trivial orbits of total index at most 30: exactly B+P (cost 25, with up to
5 orbit-1 gates) and M+P (cost 30) lie in no fooled set. (e) For each of these two shapes: one root fooling vector
(orthogonal to every grid point of P and to the layers) kills 918 of 1,522 B columns (422 of 836 M columns, columns
counted up to complement and including the empty one); each remaining column is orthogonal to all vertices of
one of 445 (M: 292) node vertex sets, and each node's vertices kill every one of the 122,294 P columns (a vertex with
l = 0, or two with opposite signs). (f) Summary item: every circuit with at most 30 bottom gates is refuted, so
s_sym(parity of isolated vertices on 6 vertices) >= 31; with the 31-gate circuit above the value is exactly 31.

Data format. Graph classes are named by their canonical mask: the least value over all relabellings of the
bit mask of the graph, where bit e is the edge number e in `itertools.combinations(range(n), 2)` order. A
vector is a list of `[class mask, positive integer]`. A type is `labels` (the block number of each of the pairs in
that order), `index` and `block_sizes`; the block-count grid is `itertools.product(range(size+1))` over the blocks
in that order. A dichotomy row is `c0 ... c_{d-1} t`, the set {q : c.q >= t}. In `lower_n6.json`, `vertices` is a
pool of fooling vectors, a shape lists the pool indices of its `root` vertices, and each of its `nodes` lists the
pool indices of that node's vertices. In `lower_n5.json`, each type-D row has a fifth entry, the index of its
certificate in `certificates`. `lower_n6_dichotomies_P.txt.gz` has one `c0 c1 c2 t` line per dichotomy.

What is not re-derived by `verify.py` (each is stated in the item's output line):

- The completeness of the closed-type list at n = 6 (all closed subgroup classes of S_6 of index at most 41,
  seven of them with index at most 30) is GAP 4.16.1's output (`data/lower_n6_types_gap.txt` holds the script and
  its output). At n = 5 it is re-derived.
- The completeness of each dichotomy list (that no halfspace dichotomy of the grid is missing) rests on the
  number of regions of the central hyperplane arrangement {(c,t) : c.q = t}, computed with Sage 10.9
  (`data/lower_regions.sage` with the recorded output; the P count took 662 seconds). `verify.py` checks that the
  listed rows give exactly that many distinct dichotomies.
- The reductions 1 to 4 above, and the modelling (symmetric circuit, one weight per orbit); see the paper.
- A mutation test (changing one weight in a fooling vector, one node vertex, one dichotomy threshold, one root
  vertex, deleting a node or a dichotomy line) makes the corresponding items print FAIL.

Not included in this folder:

- The fooling pairs for the ⊕ISO least-support bound (Theorem `thm:K2a`) are not stored as data; they
  are proved in Lean (`lean/SymmetricThresholdCircuits/Cube.lean`, `lean/SymmetricThresholdCircuits/IsolatedVertexParityBound.lean`).
- Triangle certificates for p >= 13 are not included.

### Version 1.1: the p = 11 and p = 12 triangle certificates

Version 1.0 held the certificates for p = 4..10 only, and this file said the one for p = 12 was not used. That line was wrong for the full draft of the paper (the long version), whose Theorem on triangle parity (step 1b) uses the p = 11 and p = 12 certificates to give c*(⊕TRI_p) >= p - 3 for 4 <= p <= 12 and, by composing copies, the bound c_T(n) = 9⌊n/12⌋ + max(0, (n mod 12) - 3) with rate 3/4. Version 1.1 adds both certificates to `data/tri_base_certificates.txt` in the same format, so `verify.py` re-checks them with the same code. The short release version of the paper (being prepared for posting) does not use them: it uses only the certificates for p <= 10. The statements about the long version quoted here are not machine-checked in this repository; only the certificates themselves are re-checked, by `verify.py`.

Each added certificate is a signed measure on isomorphism classes of graphs with p vertices and exactly 2p edges (4-regular graphs), positive on graphs with an odd number of triangles and negative on the others (every listed weight is nonzero), with total weight 0 and vanishing profile sums at level p - 4. They were found by linear programming and solved again by an exact rational solver; the weights are exact rationals (the p = 12 certificate takes about 110 kB because of their size).

## 3. Fingerprints (`FINGERPRINTS.md`, `fingerprints/`)

Dated SHA-256 codes of later, unpublished work, anchored with OpenTimestamps. They show when that work existed and nothing else;
the two parts above don't depend on them.

## Licence notes

LICENSE: Apache License 2.0 (see `LICENSE` and `NOTICE`). Copyright 2026 Timothy Werby, for the files written for this repository.

- `lean/SymmetricThresholdCircuits/DixonMortimerPort/*.lean` are taken from the repository
  `tseppelt/lax-symmetric-depth-reduction` at commit `54683d1` (Apache-2.0, text in
  `lean/LICENSE-Lax-Apache-2.0`) and modified only in their import lines, module path and file names. Each file begins with a
  notice to that effect (Apache-2.0 section 4(b)).
- Mathlib (Apache-2.0) is fetched at build time and is not copied here.

## AI-use note

AI systems are not authors. The author directed the work, chose which results to pursue and the
standard each had to meet, and is responsible for every statement. The Lean files, the verifier and
the data were first written by AI agents (Claude, Anthropic) and checked by separate AI agents
instructed to break them, by independent re-computation with separately written programs, and by
the Lean kernel. See the paper's section on the use of AI tools.

## Citation

The paper (in preparation).
