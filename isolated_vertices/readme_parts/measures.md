## Signed measures of the lower bound (`isolated_vertices/check_measures.py`)

The appendix on the forced-gate argument of the accompanying note uses nine finitely supported signed measures on isomorphism classes of graphs, called sigma9, sigma10, sigma11, eta11, eta13, zeta12, zeta13, zeta14 and zeta15. Each is a list of graphs (graph6) with positive rational weights on n vertices and m edges, positive on graphs with an odd number of isolated vertices and negative on the others. Each has total mass 1 on each side, is a fooling pair up to a stated level (all profile counts up to that level cancel), and is zero at the levels of the table below. This item holds the nine lists and the checker.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_measures.py` | the checker (standard library only, exact integers and fractions) | {{size isolated_vertices/check_measures.py}} |
| `data/isolated_vertices/measures/CLAIMS.json` | for each measure its name, n, m, number of graphs, fooling level c and the levels q at which it is zero | {{size data/isolated_vertices/measures/CLAIMS.json}} |
| `data/isolated_vertices/measures/<name>.json` | the graphs of one measure, as `["graph6", "p/q"]` pairs (nine files) | {{size data/isolated_vertices/measures}} in all |

Check it with

    python3 isolated_vertices/check_measures.py

The run takes under 10 seconds and prints, for each measure, four `PASS` lines (shape and graph count, pairwise non-isomorphism, mass, fooling pair) and one for the zero levels, then `ALL PASS`. The option `--only eta13 zeta12` restricts it to named measures.

What the checker re-derives. It decodes every graph6 string with its own decoder, counts edges and isolated vertices, tests that no two graphs are isomorphic (color refinement and exact backtracking), computes the sign of each graph from its isolated vertices, adds the weights exactly, recomputes the profile counts p_c of every graph for every c up to the claimed level and checks that the weighted sums vanish, and recomputes, for all 2^n subsets of every graph, the triples (edges inside, across, outside) that define the level counts L_q, checking that the weighted sum vanishes as a vector at every level q in the claimed set and printing the full set of levels where it vanishes. Nothing is taken on trust beyond Python itself.

Data format. `CLAIMS.json` is a list of objects `{name, n, m, N, c, Z}`. Each measure file is `{"name", "n", "m", "graphs": [["graph6", "p/q"], ...]}`. The sign and the number of isolated vertices are recomputed and not stored.
