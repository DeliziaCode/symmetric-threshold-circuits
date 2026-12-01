# Number of halfspace dichotomies {q in grid : c.q >= t} (empty and full included) of a block-count grid
# = number of regions of the central arrangement {(c,t) : c.q = t, q in grid} (Zaslavsky).
# usage: sage regions.sage
import itertools
grids = {'n5_D': [6,1,3], 'n6_B': [9,6], 'n6_M': [3,12], 'n6_P': [6,8,1]}
for name in sys.argv[1:] or list(grids):
    sizes = grids[name]; d = len(sizes)
    pts = list(itertools.product(*[range(s+1) for s in sizes]))
    H = HyperplaneArrangements(QQ, tuple('x%d' % i for i in range(d+1)))
    X = H.gens()
    A = H([sum(int(q[i])*X[i] for i in range(d)) - X[d] for q in pts])
    print(name, sizes, len(pts), 'points; regions =', A.n_regions(), flush=True)

# Recorded output (Sage 10.9):
#   n5_D [6, 1, 3] 56 points; regions = 22618
#   n6_B [9, 6] 70 points; regions = 3044
#   n6_M [3, 12] 52 points; regions = 1672
#   n6_P: 126 points; regions = 244588 (661.8 s; run earlier with the block sizes in the order [8, 1, 6],
#         which is the same arrangement with the coordinates permuted)
