## The n = 11 relaxations: two real orbits and all free (`isolated_vertices/check_relax.py`)

The proof of the proposition on eleven vertices in the accompanying note (the bound 3·C(11,5) + 3·C(11,1) = 1,419) rests on three computations. The one-orbit relaxation on the slice with 8 edges (9 rays) is in the item `rays`. This item holds the other two: the relaxation with two real split orbits (type of index 462) and free pools 11, 55, 110, 330 on the 1,305 classes with 9 edges, which is shown infeasible by 967 rays that cover every pair of caps of Delta_9 (1,880 caps, 1,768,140 unordered pairs with repetition), and the relaxation with no real orbit and free pools 1386, 11, 55, 110, 165 on the slice with 8 edges, which is shown infeasible by one ray on 58 classes.

| file | what it holds | size |
|---|---|---|
| `isolated_vertices/check_relax.py` | the checker (standard library only; exact integers; it imports the graph and cap code of `isolated_vertices/check_rays.py`, which must stay beside it) | {{size isolated_vertices/check_relax.py}} |
| `data/isolated_vertices/relax/relax_n11_R2x_m9.json` | the pools (index and generators), and 967 rays given as graph6 strings with positive integer weights | {{size data/isolated_vertices/relax/relax_n11_R2x_m9.json}} |
| `data/isolated_vertices/relax/relax_n11_free_m8.json` | the five pools and the single ray | {{size data/isolated_vertices/relax/relax_n11_free_m8.json}} |

Check it with

    python3 isolated_vertices/check_relax.py            (or --only R2x, --only free)

The run takes {{time relax}} and prints `PASS` lines for each pool (the number of its gates, recounted), for the rays, for the number of caps (1,880) and for the pairs of caps, then `ALL PASS`.

What the checker re-derives. From the generators of each pool group it computes the orbits of the group on the 55 pairs of vertices, colors the pairs by orbit, and generates the gates of the type as the distinct images of this coloring under S_11 (it checks that their number is the index the file states). A gate sees, for a graph, the vector of the numbers of its edges in each color. For every ray it checks that the graphs have 11 vertices and the stated number of edges, are pairwise non-isomorphic, and have positive integer weights; that the signed weights (positive on an odd number of isolated vertices, negative on an even number) add up to 0; and that for every pool and every vector of color counts the signed sum of the numbers of gates seeing that vector vanishes. For the two-orbit file it enumerates the caps of Delta_9 exactly (one integer direction in each arc between consecutive critical directions, every prefix of the sorted points), computes for every ray the image of the signed weights on the points (the number of 5-sets with each triple of edge counts, summed with the signed weights), and tests every unordered pair of caps (with repetition) for a ray whose image sums to at most 0 on both caps. All arithmetic is in Python integers.

What is trusted. The lemmas of the note that turn rays of this kind into the statement about circuits, and that the pool groups listed are the groups of the note's types of those indices (`isolated_vertices/check_types.py` lists the groups of each index). The checker does not need to know that the 1,305 classes with 9 edges are all of them, since a ray on any set of graphs is a certificate. How the rays were found does not matter.

Data format. Each file is `{"format", "name", "n", "m", "k", "statement", "pools", "rays"}`; a pool is `{"name", "index", "gens"}` with the generators as 0-based permutations of the eleven vertices written as lists of images (copied from `data/isolated_vertices/types/types_n11.txt`); a ray is `{"id", "y"}` with `y` a dictionary from graph6 strings to positive integers. The weights are large (up to about 10^30) and are plain JSON integers.
