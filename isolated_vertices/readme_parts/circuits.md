## Explicit circuits for n = 5, ..., 9 (`isolated_vertices/check_circuits.py`)

The appendix on the small cases of the accompanying note gives symmetric circuits for the parity of the number of isolated vertices on 5, 6, 7, 8 and 9 vertices, with 15, 31, 65, 163 and 382 bottom gates. This item holds each circuit as a list of gate families and a checker that evaluates the circuit on every graph (on every labeled graph for n up to 7, and on one labeled copy of every isomorphism class for n = 8 and 9, which is complete because every circuit is invariant under all permutations of the vertices).

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_circuits.py` | the checker (standard library only; exact integers) | {{size isolated_vertices/check_circuits.py}} |
| `data/isolated_vertices/circuits/circuits.json` | for each n the gate families (size of the vertex set W, the linear form in the numbers of edges inside W, across, and outside, the comparison, the threshold and the top weight), the edge-count gates, the top constant and the output threshold | {{size data/isolated_vertices/circuits/circuits.json}} |

Check it with

    python3 isolated_vertices/check_circuits.py

The run takes about 15 minutes (n = 7 about 7 minutes, n = 9 about 8 minutes; `--only 9` runs one n) and prints `PASS` lines for the number of gates, the labeled graphs or classes tested, the number of wrong outputs (which must be 0) and the least distance of the top sum to the output threshold, then `ALL PASS`. For n = 8 and 9 the list of isomorphism classes is produced with the program `geng` of the nauty package, which must be on the path; the checker verifies that it returns 12,346 and 274,668 distinct graphs, which are the known numbers of classes, and without `geng` it skips that part, runs the fixed-seed random sample and says so on its last line. `--quick` tests a sixteenth of the labeled graphs at n = 7 and only the random sample at n = 9.

What the checker re-derives. Every gate of every circuit is evaluated from its definition on every graph tested, the number of isolated vertices of each graph is recounted, and the circuit's output is compared with the parity of that number. Python's integer arithmetic is trusted. The completeness of the list of classes for n = 8 and 9 rests on `geng`, as stated.

Not in this item. The lower-bound certificates of the same appendix (the exact certificates that no symmetric circuit with fewer gates exists) are in the items `small567` (n = 5, 6, 7), `small8` (n = 8: the staged exclusion of 162 gates; the reduction to that shape is not in this version of the data) and `small9` (n = 9).

Data format. `circuits.json` is `{"format": text, "circuits": {"5": {...}, ..., "9": {...}}}`. A circuit has `n`, `claimed_gates`, `const`, `output` (`{"op", "thr"}`), `families` (a list of `{name, size, ordered, coef: [inside, across, outside], op, thr, weight}`; a family has one gate for every vertex set of its size, and when `ordered` is false and twice the size is n only the sets containing vertex 1 are used) and `edge_gates` (`{min_edges, weight}`). A gate of a family fires when the linear form of the three edge counts satisfies the comparison with the threshold.
