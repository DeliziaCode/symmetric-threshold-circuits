## The n = 15 lift of the base of nine vertices (`isolated_vertices/check_lift15.py`)

Part (b) of the note's appendix on the computations for the two-middle-orbit bound shows that every halfspace of R^3 has, on at least one of the slices 9, 10, 11, 12 of 15-vertex graphs, a trace that is covered by the lift (with t = 3) of a ray of the base relaxation on nine vertices. This item holds the base data and the exact certificates for it.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_lift15.py` | the checker (standard library only; exact integers; it imports `isolated_vertices/check_rays.py`, which must stay beside it) | {{size isolated_vertices/check_lift15.py}} |
| `isolated_vertices/make_lift15_certs.py` | the program that found the multipliers of the last row's file (not needed for checking; needs numpy and scipy) | {{size isolated_vertices/make_lift15_certs.py}} |
| `data/isolated_vertices/lift15/lift15_base.json` | for each base slice m0 = 6, 7, 8, 9: all isomorphism classes of 9-vertex graphs with m0 edges, the rays of the base relaxation (graph6 and integer weights), and 36 Farkas certificates for the join | {{size data/isolated_vertices/lift15}} |

Check it with

    python3 isolated_vertices/check_lift15.py

The run takes {{time lift15}} and prints `PASS` lines per slice (the classes, the rays, the caps), for the join and for the final statement, then `ALL PASS`.

What the checker re-derives. For each m0 it decodes the listed classes, checks that they are pairwise non-isomorphic and as many as the known numbers 63, 148, 345 and 771, and computes from them the points P of the 4-set triples (edges inside, across, outside) and the set M = P + Delta_3. It checks that every ray has the right graphs, weights summing to 0 with the signs of the parity of isolated vertices, and zero signed sum on every profile of a 3-set (the type of the induced graph with every vertex labeled by its degree). It enumerates all caps of M exactly (1,880, 2,624, 3,492 and 4,476 caps), convolves the image of every ray with the vector q_3 on Delta_3 and finds the caps for which no ray has a sum of at most 0 (2, 17, 17 and 21). For every choice of one such cap on each slice it tests whether the four caps are realized by one common direction of the plane (it enumerates one direction in every arc of the arrangement of all the critical directions), which leaves 36 tuples. For each of these the file gives integer multipliers for the linear system "u.(x, y) + g(m0 + 3) - th >= 1 on the points of the cap and <= -1 on the other points of M"; the checker verifies in integers that the multipliers are positive, that they combine the rows of the system to the zero vector and that their sum is positive, which shows that the system has no solution, so that no halfspace has these four traces. A tuple without a certificate fails.

What is trusted. The lifting lemma of the note and the reduction theorem that uses the covers; that the note's slice for a halfspace has a threshold that is affine in the slice total (the checker uses the form u.(x, y) + g T - th, which is that statement). How the rays and the multipliers were found does not matter.

Data format. `lift15_base.json` is `{"format", "n0", "k0", "t", "slices", "join"}` with `slices` a list of `{"m0", "classes", "rays"}` (a ray is `{"id", "y"}` with `y` from graph6 strings to positive integers) and `join` a list of `{"caps", "lambda"}`: `caps` has four lists of points `[x, y]` (the caps on the four slices, in the order of m0), and `lambda` lists triples `[slice index, [x, y], multiplier]`.
