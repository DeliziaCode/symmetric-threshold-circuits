## Subgroups of S_n of small index (`isolated_vertices/check_types.py`)

The lower-bound proofs of the accompanying note use lists of the conjugacy classes of subgroups of S_n that are stabilizers of edge-weight vectors (2-closed subgroups) below an index bound: n = 6 (index at most 41), 7 (at most 99), 8 (at most 218), 9 (at most 400, with the type of index 504 that the note uses), 11 (at most 1,847), 13 (at most 4,718) and 15 (at most 17,874). The lists were produced with GAP. This item holds them in a plain format with generators, and a checker that re-derives everything about each listed group except the completeness of the lists.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_types.py` | the checker (standard library only; own Schreier-Sims, own automorphism-group search) | {{size isolated_vertices/check_types.py}} |
| `data/isolated_vertices/types/types_n<n>.txt` | one line per class: index, order, point-orbit sizes, pair-orbit sizes, generators (seven files, n = 6, 7, 8, 9, 11, 13, 15) | {{size data/isolated_vertices/types}} in all with the files below |
| `data/isolated_vertices/types/claims.json` | the indices and the number of classes that the note states for each n, and the statement checked for odd n | {{size data/isolated_vertices/types/claims.json}} |
| `data/isolated_vertices/types/gap_n<n>.out`, `types_list.g` | the raw GAP output and script from which the lists were made (not read by the checker) | see above |

Check it with

    python3 isolated_vertices/check_types.py

The run takes a few seconds (the option `--quick` skips the exact 2-closedness search for n = 13 and 15) and prints `PASS` lines per n, then `ALL PASS`.

What the checker re-derives, from the generators alone: the order of each group (its own Schreier-Sims algorithm), the index and its bound, the orbits on points and on pairs, that each group is 2-closed (the automorphism group of the complete graph colored by the group's pair orbits has the same order as the group, computed exactly by an individualization-refinement search), that two listed groups with equal invariants are not conjugate in S_n (exact search for a permutation carrying one partition of the pairs onto the other), that the indices and class counts agree with the statements of the note, and for n = 13 and 15 the statement of the lemma on odd n (every listed type other than Sym(Y) x Sym(complement), with |Y| = (n-1)/2, has a point orbit of size at least (n-1)/2 + 2 on which it induces the full symmetric group).

What is trusted. That each list is complete, meaning that no conjugacy class of 2-closed subgroups of the stated index range is missing, is the output of the group-theory system GAP (all conjugacy classes of subgroups of S_n for n at most 9; a recursion over maximal subgroups for n = 11, 13, 15). The checker shows that every listed group is a 2-closed subgroup of the stated index and that no two are conjugate. The GAP scripts and outputs are included so that the lists can be reproduced with GAP 4.

Data format. Lines starting with `#` are comments. Every other line has five tab-separated fields: index, order, point-orbit sizes, pair-orbit sizes (comma-separated, ascending) and generators as permutations of 1..n in cycle notation separated by spaces, with `()` for the identity.
