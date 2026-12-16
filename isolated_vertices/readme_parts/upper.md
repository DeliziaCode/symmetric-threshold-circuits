## The upper-bound construction (`isolated_vertices/check_upper.py`)

The accompanying note gives, for every n >= 10, a symmetric circuit with sum_{q=1}^{n-4} binom(n,q) set gates and at most four edge-count gates that computes the parity of the number of isolated vertices. The proof reduces correctness to two groups of conditions on the top weights, all exact. This item holds the parameters of the construction for every n from 10 to 200 and the checker.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_upper.py` | the checker (standard library only; exact fractions) | {{size isolated_vertices/check_upper.py}} |
| `data/isolated_vertices/upper/parameters.json` | for each n from 10 to 200 the parameters p, epsilon, b, the shifts s_a(q), s_b(q), the top weights beta_q, the top constant and the edge-count gates, as exact fraction strings | {{size data/isolated_vertices/upper/parameters.json}} |

Check it with

    python3 isolated_vertices/check_upper.py

The run takes about three minutes (`--quick` skips the spot check of the whole circuit and the larger graph classes) and prints one `PASS` line per statement and per n, then `ALL PASS`; `--only 10,11,45` restricts it to the named n.

What the checker re-derives for each n. It evaluates every gate from its definition, as the linear form in the edge counts inside W, between W and its complement and inside the complement, by symmetry over the vertex sets T of the non-isolated vertices (every gate of a level is covered exactly once, and this is asserted), on the nine graphs with at most three edges and on all 37 classes of graphs with four or five edges and no isolated vertex, and tests the two groups of conditions (that the top sum has the right sign for every I = 0, ..., n-4, and that the sparse graphs are computed correctly) with exact integers. It checks the closed formulas of the appendix as a cross-check, solves the open interval of admissible values of b exactly and shows that the stored b lies strictly inside it and that the conditions also hold at two further rational points of the interval, counts the gates and compares the count with the bound, and runs a literal evaluation of every gate of the whole circuit on a spot check of n = 10 to 16 (one copy of each isomorphism class with at most six edges, their complements and a fixed-seed random sample).

What is trusted. The reduction itself, that the circuit is correct exactly when the conditions hold, is the argument of the appendix; the checker tests its clause-off claim on the classes with four and five edges, and tests the whole circuit only in the spot check, which is not a proof for n above 11. Python's integer and fraction arithmetic is trusted.

Data format. `parameters.json` is `{"format", "n": {"10": {...}, ..., "200": {...}}}`. For each n: `p`, `eps`, `b` (fraction strings or null), `u_rule`, `s_a` and `s_b` (lists indexed by level q = 1, ..., n-4), `beta` (the top weights, fraction strings), `top_constant`, and `edge_gates` (a list of `{"threshold": j, "weight": w}`).
