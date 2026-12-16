# Numerical conditions of the orbit lemmas

Every row below is a family of cases that the checker `isolated_vertices/check_orbit.py` evaluates with Python
integers and fractions, from the machine-readable file `conditions.json` (same ids). The column
"source line" is the line of the accompanying note's LaTeX source where the condition appears.
Rows marked `computed` are the conditions that the note says are verified by exact integer
computation; rows marked `supplementary` are inequalities and numbers that the proofs state or
use in passing, which the checker recomputes as well.

## Definitions

- n is the number of vertices; k = floor(n/2); s is the size of the complement S of the orbit Delta and d = n - s = |Delta|.
- B is the index bound of the lemma at hand (stated in each row); R_s = B/binom(n,s) as a rational number.
- P(d;r,l) = d!/((l!)^r r!) is the number of partitions of a d-set into r blocks of size l; in the rows 'r, l' range over r >= 3, l >= 2, r*l = d.
- Bochert's bound for a primitive group of degree d not containing Alt(d) is ceil(d/2)!; two blocks (r = 2) give P(d;2,d/2) = (1/2) binom(d,d/2).
- Condition C1 is d!/R_s >= 2, C2 is P(d;r,l) >= R_s for every r >= 3, l >= 2, r*l = d, C3 is ceil(d/2)! >= R_s, C4 is the two-block inequality R_s < (1/2) binom(d,d/2).
- kind = computed means the note says the condition is checked by exact computation; kind = supplementary means an inequality or number the note proves by hand or quotes, which the checker also recomputes.
- Each row lists the exceptions (cases where the inequality is false) that the note states; the checker passes a row only if the set of failing cases equals the stated list exactly.

## Conditions

| id | kind | lemma label | range of n (and s, r, l) | condition | source line | stated exceptions |
|---|---|---|---|---|---|---|
| B3.C1 | computed | Lemma 'B3' (orbits below C(n+1,n/2)), step 'B3:7' | even n, 10 <= n <= 400; 0 <= s <= k-2 | d!/R_s >= 2   (B = binom(n+1,k)) | 716-723 | none |
| B3.C2 | computed | Lemma 'B3' (orbits below C(n+1,n/2)), step 'B3:7' | even n, 10 <= n <= 400; 0 <= s <= k-2 | P(d;r,l) >= R_s for every r>=3, l>=2, r*l=d   (B = binom(n+1,k)) | 716-723 | none |
| B3.C3 | computed | Lemma 'B3' (orbits below C(n+1,n/2)), step 'B3:7' | even n, 10 <= n <= 400; 0 <= s <= k-2 | ceil(d/2)! >= R_s   (B = binom(n+1,k)) | 716-723 | (n=10,s=0); (n=12,s=0); (n=14,s=0) |
| B3odd.C1 | computed | Lemma 'B3odd' (odd n, orbits below C(n,k)+C(n,k-2)), step 'B3o:4' | odd n, 11 <= n <= 401; 0 <= s <= k-3 | d!/R_s >= 2   (B = binom(n,k)+binom(n,k-2)) | 777-781 | none |
| B3odd.C2 | computed | Lemma 'B3odd' (odd n, orbits below C(n,k)+C(n,k-2)), step 'B3o:4' | odd n, 11 <= n <= 401; 0 <= s <= k-3 | P(d;r,l) >= R_s for every r>=3, l>=2, r*l=d   (B = binom(n,k)+binom(n,k-2)) | 777-781 | none |
| B3odd.C3 | computed | Lemma 'B3odd' (odd n, orbits below C(n,k)+C(n,k-2)), step 'B3o:4' | odd n, 11 <= n <= 401; 0 <= s <= k-3 | ceil(d/2)! >= R_s   (B = binom(n,k)+binom(n,k-2)) | 777-781 | none |
| B4.C1 | computed | Lemma 'B4' (orbits below C(n,k)+2C(n,k-1)), step 'B4:7' | even n, 16 <= n <= 400; 0 <= s <= k-2 | d!/R_s >= 2   (B = binom(n,k)+2 binom(n,k-1)) | 862-864 | none |
| B4.C2 | computed | Lemma 'B4' (orbits below C(n,k)+2C(n,k-1)), step 'B4:7' | even n, 16 <= n <= 400; 0 <= s <= k-2 | P(d;r,l) >= R_s for every r>=3, l>=2, r*l=d   (B = binom(n,k)+2 binom(n,k-1)) | 862-864 | none |
| B4.C3 | computed | Lemma 'B4' (orbits below C(n,k)+2C(n,k-1)), step 'B4:7' | even n, 16 <= n <= 400; 0 <= s <= k-2 | ceil(d/2)! >= R_s   (B = binom(n,k)+2 binom(n,k-1)) | 862-864 | none |
| B4odd.C1 | computed | Lemma 'B4odd' (odd n, orbits below C(n,k)+C(n,k-1)+C(n,k-2)), step 'B4o:4' | odd n, 17 <= n <= 401; 0 <= s <= k-3 | d!/R_s >= 2   (B = binom(n,k)+binom(n,k-1)+binom(n,k-2)) | 897-900 | none |
| B4odd.C2 | computed | Lemma 'B4odd' (odd n, orbits below C(n,k)+C(n,k-1)+C(n,k-2)), step 'B4o:4' | odd n, 17 <= n <= 401; 0 <= s <= k-3 | P(d;r,l) >= R_s for every r>=3, l>=2, r*l=d   (B = binom(n,k)+binom(n,k-1)+binom(n,k-2)) | 897-900 | none |
| B4odd.C3 | computed | Lemma 'B4odd' (odd n, orbits below C(n,k)+C(n,k-1)+C(n,k-2)), step 'B4o:4' | odd n, 17 <= n <= 401; 0 <= s <= k-3 | ceil(d/2)! >= R_s   (B = binom(n,k)+binom(n,k-1)+binom(n,k-2)) | 897-900 | none |
| iiL.C1 | computed | Lemma 'iiL' (odd n, orbits below L), step 'iiL:2' | odd n, 17 <= n <= 401; 0 <= s <= k-3 | d!/R_s >= 2   (B = L = 2 binom(n,k)+binom(n,k-1)) | 974-977 | none |
| iiL.C2 | computed | Lemma 'iiL' (odd n, orbits below L), step 'iiL:2' | odd n, 17 <= n <= 401; 0 <= s <= k-3 | P(d;r,l) >= R_s for every r>=3, l>=2, r*l=d   (B = L = 2 binom(n,k)+binom(n,k-1)) | 974-977 | none |
| iiL.C3 | computed | Lemma 'iiL' (odd n, orbits below L), step 'iiL:2' | odd n, 17 <= n <= 401; 0 <= s <= k-3 | ceil(d/2)! >= R_s   (B = L = 2 binom(n,k)+binom(n,k-1)) | 974-977 | none |
| B3.C4 | supplementary | Lemma 'B3', step 'B3:52' | even n, 10 <= n <= 400; even s, 2 <= s <= k-2 | two blocks: R_s < (1/2) binom(d,d/2)   (B' = binom(n+1,k); d = n-s even) | 689-692 | none |
| B3odd.C4 | supplementary | Lemma 'B3odd', step 'B3o:4' | odd n, 11 <= n <= 401; odd s, 1 <= s <= k-3 | two blocks: R_s < (1/2) binom(d,d/2)   (B'' = binom(n,k)+binom(n,k-2); d = n-s even) | 776-778 | none |
| B4.C4 | supplementary | Lemma 'B4', step 'B4:5' | even n, 16 <= n <= 400; even s, 2 <= s <= k-2 | two blocks: R_s < (1/2) binom(d,d/2)   (B* = binom(n,k)+2 binom(n,k-1); d = n-s even) | 848-851 | none |
| B4odd.C4 | supplementary | Lemma 'B4odd', step 'B4o:4' | odd n, 17 <= n <= 401; odd s, 1 <= s <= k-3 | two blocks: R_s < (1/2) binom(d,d/2)   (B*odd = binom(n,k)+binom(n,k-1)+binom(n,k-2); d = n-s even) | 897-899 | none |
| iiL.C4 | supplementary | Lemma 'iiL', step 'iiL:2' | odd n, 17 <= n <= 401; odd s, 1 <= s <= k-3 | two blocks: R_s < (1/2) binom(d,d/2)   (L = 2 binom(n,k)+binom(n,k-1); d = n-s even) | 976-977 | none |
| IMPR.ge | computed | Lemma 'imprim' (imprimitive count), statement | 8 <= d <= 400 | P(d;r,l) >= binom(d, floor(d/2)) for every r>=3, l>=2 with r*l = d >= 8 | 559 | none |
| IMPR.two | computed | Lemma 'imprim', statement (r=2) | even d, 2 <= d <= 400 | P(d;2,d/2) = (1/2) binom(d,d/2) | 559-560 | none |
| IMPR.I4 | computed | Lemma 'imprim', step 'I:4' (the finite cases) | 3 <= r <= 8, 2 <= l <= 9, d = r*l >= 8 (so 8 <= d <= 72, inside [8,400]) | P(d;r,l) >= binom(d, floor(d/2)) | 578-579 | none |
| IMPR.I1a | supplementary | Lemma 'imprim', step 'I:1' | 8 <= d <= 400, r>=3, l>=2 | P(d;r,l) = prod_{i=1..r} binom(i*l-1, l-1) | 564 | none |
| IMPR.I1b | supplementary | Lemma 'imprim', step 'I:1' | 8 <= d <= 400, r>=3, l>=2, 1 <= i <= r | binom(i*l-1, l-1) >= i^(l-1) | 564-565 | none |
| IMPR.I2fact | supplementary | Lemma 'imprim', step 'I:2' | 9 <= m <= 400 | m! >= 4^m (for m >= 9) | 567-568 | none |
| IMPR.I2a | supplementary | Lemma 'imprim', step 'I:2' | r>=9, l>=2, 18 <= d = r*l <= 400 | P(d;r,l) >= (r!)^(l-1) | 567 | none |
| IMPR.I2b | supplementary | Lemma 'imprim', step 'I:2' | r>=9, l>=2, 18 <= d = r*l <= 400 | (r!)^(l-1) >= 4^(r(l-1)) | 567 | none |
| IMPR.I2c | supplementary | Lemma 'imprim', step 'I:2' | r>=9, l>=2, 18 <= d = r*l <= 400 | 4^(r(l-1)) >= 2^(r*l) | 567 | none |
| IMPR.I2d | supplementary | Lemma 'imprim', step 'I:2' | r>=9, l>=2, 18 <= d = r*l <= 400 | 2^(r*l) >= binom(d, floor(d/2)) | 567 | none |
| IMPR.I3central | supplementary | Lemma 'central' (central binomial) | 1 <= l <= 400 | binom(2l,l) >= 4^l/(2 sqrt(l))   (squared: 4 l binom(2l,l)^2 >= 16^l) | 529-531 | none |
| IMPR.I3a | supplementary | Lemma 'imprim', step 'I:3' | 3 <= r <= 8, 10 <= l <= 400 | P(r*l;r,l) >= (1/2) binom(2l,l) 3^((l-1)(r-2)) | 570-571 | none |
| IMPR.I3b | supplementary | Lemma 'imprim', step 'I:3' | 3 <= r <= 8, 10 <= l <= 400 | (1/2) binom(2l,l) 3^((l-1)(r-2)) >= 2^(r*l) | 571 | none |
| IMPR.I3c | supplementary | Lemma 'imprim', step 'I:3' | 3 <= r <= 8, 10 <= l <= 400 | (4^l/(4 sqrt(l))) 3^((l-1)(r-2)) >= 2^(r*l)   (squared: 16^l 9^((l-1)(r-2)) >= 16 l 4^(r*l)) | 571-577 | none |
| M4.id | supplementary | Lemma 'M' (restriction), step 'M:4' | 6 <= n <= 401, 0 <= s <= k | binom(n,k)/binom(n,s) = binom(d,k-s)/binom(k,s), d = n-s | 548-549 | none |
| B3.S1 | supplementary | Lemma 'B3', B3:1 and step 'B3:1' | even n, 10 <= n <= 400 | B' = binom(n,k)(2k+1)/(k+1) < 2 binom(n,k) | 653-659 | none |
| B3.S1b | supplementary | Lemma 'B3', step 'B3:1' | even n, 10 <= n <= 400 | B' < 2 binom(n,k) | 653-659 | none |
| B3.S2 | supplementary | Lemma 'B3', step 'B3:2' | even n, 10 <= n <= 400 | B'/binom(n,k+1) = (2k+1)/k < 3 | 661-662 | none |
| B3.S3a | supplementary | Lemma 'B3', step 'B3:3' | even n, 10 <= n <= 400 | (k+1)! >= 4! (k-2)! | 675 | none |
| B3.S3b | supplementary | Lemma 'B3', step 'B3:3' | even n, 10 <= n <= 400 | (k-1) binom(n,k+1) >= B'   (and (k-1)k >= 2k+1) | 676-677 | none |
| B3.S3c | supplementary | Lemma 'B3', step 'B3:3' | even n, 10 <= n <= 400 | (k-1) k >= 2k+1 | 676-677 | none |
| B3.S4 | supplementary | Lemma 'B3', step 'B3:52' | even n, 10 <= n <= 400; even s, 2 <= s <= k-2 | binom(k,s) > 4 | 689 | none |
| B3.S5 | supplementary | Lemma 'B3', step 'B3:53' | even n, 10 <= n <= 400 | B'/((1/2) binom(n,k)) < 4 | 695 | none |
| B3.S5b | supplementary | Lemma 'B3', step 'B3:53' | even n, 10 <= n <= 400 | k! > 6 | 697-699 | none |
| B3.tailB | supplementary | Lemma 'B3', step 'B3:7' (estimate for n > 400, premise tested for n <= 400) | even n, 10 <= n <= 400 | B' <= 2^n | 721 | none |
| B3odd.S1 | supplementary | Lemma 'B3odd' | odd n, 11 <= n <= 401 | B'' < 2 binom(n,k) | 743 | none |
| B3odd.S2a | supplementary | Lemma 'B3odd' | odd n, 11 <= n <= 401 | binom(n,k-1) = binom(n,k) k/(k+2) | 744 | none |
| B3odd.S2b | supplementary | Lemma 'B3odd' | odd n, 11 <= n <= 401 | binom(n,k-2) = binom(n,k) k(k-1)/((k+2)(k+3)) | 744 | none |
| B3odd.S3a | supplementary | Lemma 'B3odd', step 'B3o:2' | odd n, 11 <= n <= 401 | B''/binom(n,k-1) < 2(k+2)/k | 750-753 | none |
| B3odd.S3b | supplementary | Lemma 'B3odd', step 'B3o:2' | odd n, 11 <= n <= 401 | 2(k+2)/k <= 14/5 | 751 | none |
| B3odd.S3c | supplementary | Lemma 'B3odd', step 'B3o:2' | odd n, 11 <= n <= 401 | B''/binom(n,k-2) = 1 + (k+2)(k+3)/(k(k-1)) | 751-752 | none |
| B3odd.S3d | supplementary | Lemma 'B3odd', step 'B3o:2' | odd n, 11 <= n <= 401 | 1 + (k+2)(k+3)/(k(k-1)) <= 19/5 | 752 | none |
| B3odd.S3e | supplementary | Lemma 'B3odd', step 'B3o:2' | odd n, 11 <= n <= 401; j = k-1, k-2 | B''/binom(n,j) < k+2 (the index is less than \|A\| >= k+2) | 750-753 | none |
| B3odd.S4a | supplementary | Lemma 'B3odd', step 'B3o:32' | odd n, 13 <= n <= 401 (k >= 6) | (k+3)! >= 7! (k-3)! | 769 | none |
| B3odd.S4b | supplementary | Lemma 'B3odd', step 'B3o:32' | odd n, 13 <= n <= 401 (k >= 6) | (k-2) binom(n,k-2) >= B'' | 769-771 | none |
| B3odd.S4c | supplementary | Lemma 'B3odd', step 'B3o:32' | odd n, 13 <= n <= 401 (k >= 6) | (k-3) k (k-1) >= (k+2)(k+3) | 770-771 | none |
| B3odd.S5 | supplementary | Lemma 'B3odd', step 'B3o:4' | odd n, 11 <= n <= 401; odd s, 1 <= s <= k-3 | binom(k,s) >= k > 4 | 777 | none |
| B3odd.tailB | supplementary | Lemma 'B3odd', step 'B3o:4' (estimate for n > 401, premise tested for n <= 401) | odd n, 11 <= n <= 401 | B'' <= 2^n | 780-781 | none |
| B4.S1 | supplementary | Lemma 'B4' | even n, 16 <= n <= 400 | B*/binom(n,k) = 1 + 2k/(k+1) | 826 | none |
| B4.S1b | supplementary | Lemma 'B4' | even n, 16 <= n <= 400 | B*/binom(n,k) < 3 | 826 | none |
| B4.S2a | supplementary | Lemma 'B4', step 'B4:2' | even n, 16 <= n <= 400 | B*/binom(n,k+1) = (k+1)/k + 2 | 835 | none |
| B4.S2b | supplementary | Lemma 'B4', step 'B4:2' | even n, 16 <= n <= 400 | B*/binom(n,k+1) < 4 | 835 | none |
| B4.S3a | supplementary | Lemma 'B4', step 'B4:3' | even n, 16 <= n <= 400 | (k-1) binom(n,k+1) >= B* | 840 | none |
| B4.S3b | supplementary | Lemma 'B4', step 'B4:3' | even n, 16 <= n <= 400 | k^2 - 4k - 1 >= 0, i.e. k^2 >= 4k+1 | 841 | none |
| B4.S4a | supplementary | Lemma 'B4', step 'B4:5' | even n, 16 <= n <= 400 | binom(k,2) >= 28 | 849 | none |
| B4.S4b | supplementary | Lemma 'B4', step 'B4:5' | even n, 16 <= n <= 400; even s, 2 <= s <= k-2 | binom(k,s) >= 28 | 849 | none |
| B4.S4c | supplementary | Lemma 'B4', step 'B4:5' | even n, 16 <= n <= 400 | B*/((1/2) binom(n,k)) < 6 | 851 | none |
| B4.S4d | supplementary | Lemma 'B4', step 'B4:5' | even n, 16 <= n <= 400 | k! > 120 = 5! | 853-855 | none |
| B4.tailB | supplementary | Lemma 'B4', step 'B4:7' (estimate for n > 400, premise tested for n <= 400) | even n, 16 <= n <= 400 | B* <= 3 binom(n,k) <= 2^n | 865 | none |
| B4.tailB2 | supplementary | Lemma 'B4', step 'B4:7' | even n, 16 <= n <= 400 | B* <= 3 binom(n,k) | 865 | none |
| B4odd.S1 | supplementary | Lemma 'B4odd', step 'B4o:1' | odd n, 17 <= n <= 401 | B*odd/binom(n,k) < 3 | 883 | none |
| B4odd.S2a | supplementary | Lemma 'B4odd', step 'B4o:2' | odd n, 17 <= n <= 401 | B*odd/binom(n,k-1) = (k+2)/k + 1 + (k-1)/(k+3) | 886 | none |
| B4odd.S2b | supplementary | Lemma 'B4odd', step 'B4o:2' | odd n, 17 <= n <= 401 | B*odd/binom(n,k-1) < 4 | 886 | none |
| B4odd.S2c | supplementary | Lemma 'B4odd', step 'B4o:2' | odd n, 17 <= n <= 401 | B*odd/binom(n,k-2) = (k+2)(k+3)/(k(k-1)) + (k+3)/(k-1) + 1 | 887 | none |
| B4odd.S2d | supplementary | Lemma 'B4odd', step 'B4o:2' | odd n, 17 <= n <= 401 | B*odd/binom(n,k-2) < 5 | 887 | none |
| B4odd.S2e | supplementary | Lemma 'B4odd', step 'B4o:2' | odd n, 17 <= n <= 401; j = k-1, k-2 | B*odd/binom(n,j) < k+2 (the index is less than \|A\| >= k+2) | 887-888 | none |
| B4odd.S2f | supplementary | Lemma 'B4odd', step 'B4o:2' (values at k=8) | n = 17; j = k-1, k-2 | at k=8 the two ratios B*odd/binom(n,k-1) and B*odd/binom(n,k-2) are below 2.89 and 4.54 | 888 | none |
| B4odd.S3a | supplementary | Lemma 'B4odd', step 'B4o:3' | odd n, 17 <= n <= 401 | (k-3) binom(n,k-2) >= binom(n,k) + binom(n,k-1) | 892 | none |
| B4odd.S3b | supplementary | Lemma 'B4odd', step 'B4o:3' | odd n, 17 <= n <= 401 | (k-2) binom(n,k-2) >= B*odd | 892 | none |
| B4odd.S3c | supplementary | Lemma 'B4odd', step 'B4o:3' (values at k=8) | n = 17 | at k=8: k-3 = 5 against binom(n,k)/binom(n,k-2) + binom(n,k-1)/binom(n,k-2) = 110/56 + 11/7 < 3.6 | 892-893 | none |
| B4odd.S3d | supplementary | Lemma 'B4odd', step 'B4o:3' (values at k=8) | n = 17 | k-3 = 5 at k = 8 | 892-893 | none |
| B4odd.S4 | supplementary | Lemma 'B4odd', step 'B4o:4' | odd n, 17 <= n <= 401; odd s, 1 <= s <= k-3 | binom(k,s) >= k >= 8 | 897 | none |
| B4odd.tailB | supplementary | Lemma 'B4odd', step 'B4o:4' (estimate for n > 401, premise tested for n <= 401) | odd n, 17 <= n <= 401 | B*odd <= 2^n | 900 | none |
| iiL.S1 | supplementary | Lemma 'iiL', step 'iiL:2' | odd n, 17 <= n <= 401 | L/binom(n,k) = 2 + k/(k+2) < 3 | 971 | none |
| iiL.S1b | supplementary | Lemma 'iiL', step 'iiL:2' | odd n, 17 <= n <= 401 | L/binom(n,k) < 3 | 971 | none |
| iiL.S2a | supplementary | Lemma 'iiL', step 'iiL:2' | odd n, 17 <= n <= 401 | L/binom(n,k-1) = 3 + 4/k | 972 | none |
| iiL.S2b | supplementary | Lemma 'iiL', step 'iiL:2' | odd n, 17 <= n <= 401 | L/binom(n,k-2) = 2(k+2)(k+3)/(k(k-1)) + (k+3)/(k-1) | 972-973 | none |
| iiL.S2c | supplementary | Lemma 'iiL', step 'iiL:2' | odd n, 17 <= n <= 401; j = k-1, k-2 | L/binom(n,j) < k+2 | 972-973 | none |
| iiL.S2d | supplementary | Lemma 'iiL', step 'iiL:2' | n = 17 | L/binom(n,k-2) = 11/2 at k = 8 | 973 | none |
| iiL.S3 | supplementary | Lemma 'iiL', step 'iiL:2' | odd n, 17 <= n <= 401 | (k-2) binom(n,k-2) >= L | 973-974 | none |
| iiL.tailB | supplementary | Lemma 'iiL', step 'iiL:2' (estimate for n > 401, premise tested for n <= 401) | odd n, 17 <= n <= 401 | L < 3 binom(n,k) <= 2^n | 977 | none |
| tail.binom | supplementary | Lemma 'B3', step 'B3:7' (estimate for n > 400, premise tested for n <= 401) | 6 <= n <= 401, 0 <= s <= k | binom(n,s) >= 2^s | 721 | none |
| B4T.lt | supplementary | Lemma 'B4T', step 'B4T:1' | even n, 16 <= n <= 400 | T_e = binom(n,k)+binom(n,k-1)+binom(n,k-3) <= B* | 920-921 | none |
| B4T.lt2 | supplementary | Lemma 'B4T', step 'B4T:1' | odd n, 17 <= n <= 401 | T_o = binom(n,k)+binom(n,k-2)+binom(n,k-4) <= B*odd | 920-921 | none |
| B4T.b.C1 | computed | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15}; 0 <= s <= k-3 | d!/R_s >= 2   (B = T_o = binom(n,k)+binom(n,k-2)+binom(n,k-4)) | 927-929 | none |
| B4T.b.C2 | computed | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15}; 0 <= s <= k-3 | P(d;r,l) >= R_s for r>=3, l>=2, r*l=d   (B = T_o = binom(n,k)+binom(n,k-2)+binom(n,k-4)) | 927-929 | none |
| B4T.b.C4 | computed | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15}; 0 <= s <= k-3; d even | (1/2) binom(d,d/2) >= R_s for even d   (B = T_o = binom(n,k)+binom(n,k-2)+binom(n,k-4)) | 927-929 | none |
| B4T.b.C3 | computed | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15}; 0 <= s <= k-3 | ceil(d/2)! >= R_s   (B = T_o = binom(n,k)+binom(n,k-2)+binom(n,k-4)) | 927-931 | none |
| B4T.b.S1 | supplementary | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15} | T_o/binom(n,k) < 2 | 924 | none |
| B4T.b.S1v | supplementary | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15} | T_o/binom(n,k) < 1.39, 1.47, 1.54 respectively | 924-925 | none |
| B4T.b.S2 | supplementary | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15}; j = k-1, k-2 | T_o/binom(n,k-1) < 2 and T_o/binom(n,k-2) < 4, both < 7 | 925-926 | none |
| B4T.b.S2b | supplementary | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15}; j = k-1, k-2 | T_o/binom(n,j) < 7 = least \|A\| | 926 | none |
| B4T.b.val1 | supplementary | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15} | (k+1)! = 720, 5040, 40320 respectively | 930-931 | none |
| B4T.b.val2 | supplementary | Lemma 'B4T'(b), step 'B4T:2' | n in {11, 13, 15} | T_o = 638, 2509, 9893 respectively | 930-931 | none |
| B4T.a.C1 | computed | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14}; 1 <= s <= k-2 | d!/R_s >= 2   (B = T_e = binom(n,k)+binom(n,k-1)+binom(n,k-3)) | 938-940 | none |
| B4T.a.C2 | computed | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14}; 1 <= s <= k-2 | P(d;r,l) >= R_s for r>=3, l>=2, r*l=d   (B = T_e = binom(n,k)+binom(n,k-1)+binom(n,k-3)) | 938-940 | none |
| B4T.a.C4 | computed | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14}; 1 <= s <= k-2; d even | (1/2) binom(d,d/2) >= R_s for even d (two blocks)   (B = T_e = binom(n,k)+binom(n,k-1)+binom(n,k-3)) | 938-940 | none |
| B4T.a.C3 | computed | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14}; 1 <= s <= k-2 | ceil(d/2)! >= R_s   (B = T_e = binom(n,k)+binom(n,k-1)+binom(n,k-3)) | 938-940 | none |
| B4T.a.s0C1 | computed | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14}; s = 0 | d!/R_0 >= 2   (B = T_e = binom(n,k)+binom(n,k-1)+binom(n,k-3)) | 940 | none |
| B4T.a.s0C2 | computed | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14}; s = 0 | P(n;r,l) >= R_0 for r>=3, l>=2, r*l=n   (B = T_e = binom(n,k)+binom(n,k-1)+binom(n,k-3)) | 940 | none |
| B4T.a.val | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | T_e = 1936 (n=12), 7436 (n=14) | 933 | none |
| B4T.a.S1 | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | T_e/binom(n,k) < 3, and below 2.10, 2.17 respectively | 934-935 | none |
| B4T.a.S1b | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | T_e/binom(n,k) < 3 | 934 | none |
| B4T.a.S2 | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | T_e/binom(n,k+1) < 3, and below 2.45, 2.48 respectively | 935-936 | none |
| B4T.a.S2b | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | T_e/binom(n,k+1) < 3 | 935-936 | none |
| B4T.a.S3 | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | (k-1) binom(n,k+1) >= T_e, namely 3960 >= 1936 and 18018 >= 7436 | 936-937 | none |
| B4T.a.S3b | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | (k-1) binom(n,k+1) >= T_e | 936-937 | none |
| B4T.a.S4 | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | T_e/((1/2) binom(n,k)) < 4.2, 4.4 respectively (so the index is at most 4) | 941-942 | none |
| B4T.a.S4b | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | T_e/((1/2) binom(n,k)) < 5 | 941-942 | none |
| B4T.a.S4c | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | k! > 4! = 24 | 942 | none |
| B4T.a.S5 | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14}; s = 0, primitive case | (product of the primes below n) >= T_e: 2310 >= 1936 and 30030 >= 7436 | 943-946 | none |
| B4T.a.S5b | supplementary | Lemma 'B4T'(a), step 'B4T:3' | n in {12, 14} | product of primes below n: 2310 (n=12), 30030 (n=14) | 944-946 | none |
| C.prim1 | supplementary | Lemma 'prim1012', last step | single case | 2*5*7*9 = 630 | 636-638 | none |
| C.prim2 | supplementary | Lemma 'prim1012', step 'pr:5' | single case | 2*3*5*7*11 = 2310 | 614 | none |
| C.prim3 | supplementary | Lemma 'prim1012', last step | single case | 630 > binom(10,5) = 252 | 638 | none |
| C.prim3b | supplementary | Lemma 'prim1012', last step | single case | binom(10,5) = 252 | 638 | none |
| C.prim4 | supplementary | Lemma 'prim1012', last step | single case | 2310 > binom(12,6) = 924 | 638 | none |
| C.prim4b | supplementary | Lemma 'prim1012', last step | single case | binom(12,6) = 924 | 638 | none |
| C.prim5 | supplementary | Lemma 'prim1012', step 'pr:6' | single case | 10! = 2^8 3^4 5^2 7 | 617 | none |
| C.prim6 | supplementary | Lemma 'prim1012', step 'pr:6' | single case | 3-part of 10! is 3^4, so \|H\| has 3-part 3^4/3 = 27 | 616-618 | none |
| C.B3a | supplementary | Lemma 'B3', step 'B3:6' | single case | 630 > 462 = binom(11,5) | 712 | none |
| C.B3a2 | supplementary | Lemma 'B3', step 'B3:6' | single case | binom(11,5) = 462 | 712 | none |
| C.B3b | supplementary | Lemma 'B3', step 'B3:6' | single case | 2310 > 1716 = binom(13,6) | 713 | none |
| C.B3b2 | supplementary | Lemma 'B3', step 'B3:6' | single case | binom(13,6) = 1716 | 713 | none |
| C.B3c | supplementary | Lemma 'B3', step 'B3:6' | single case | 30030 > 6435 = binom(15,7) | 713-714 | none |
| C.B3c2 | supplementary | Lemma 'B3', step 'B3:6' | single case | binom(15,7) = 6435 | 714 | none |
| C.B3c3 | supplementary | Lemma 'B3', step 'B3:6' | single case | 2*3*5*7*11*13 = 30030 | 713-714 | none |
| C.B3d | supplementary | Remark after Lemma 'B3' | single case | 7! = 5040 < binom(15,7) = 6435 (Bochert alone fails at n=14, s=0) | 732-734 | none |
| C.B3d2 | supplementary | Remark after Lemma 'B3' | single case | 7! = 5040 | 732-733 | none |
| B4n10.val | supplementary | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10 | B* = binom(10,5)+2 binom(10,4) = 672 | 1305 | none |
| B4n10.C1 | computed | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10; 0 <= s <= 3 | d!/R_s >= 2   (B = 672) | 1305 | none |
| B4n10.C2 | computed | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10; 0 <= s <= 3 | P(d;r,l) >= R_s for r>=3, l>=2, r*l=d   (B = 672) | 1305 | none |
| B4n10.C3 | computed | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10; 0 <= s <= 3 | ceil(d/2)! >= R_s   (B = 672); fails at s=0 (a) | 1305-1307 | (n=10,s=0) |
| B4n10.kfact | computed | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10 | k! > 120 (step 'B4:5'); fails at k=5 (b) | 1307-1308 | (n=10) |
| B4n10.binomk2 | computed | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10; even s, 2 <= s <= k-2 | binom(k,s) >= 28 (step 'B4:5'); fails at s=2 (c) | 1322-1323 | (n=10,s=2) |
| B4n10.b1 | supplementary | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10 | other conditions of step 'B4:3' hold: k^2 >= 4k+1 | 1307-1309 | none |
| B4n10.c1 | supplementary | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10 | R_2 = 672/45 < 15 | 1323-1324 | none |
| B4n10.c2 | supplementary | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10 | 15 < 35 = (1/2) binom(8,4) | 1324 | none |
| B4n10.c3 | supplementary | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10 | (1/2) binom(8,4) = 35 | 1324 | none |
| B4n10.c4 | supplementary | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10 | [W_Y:H] < B*/((1/2) binom(10,5)) < 6 | 1305, 1308-1309 | none |
| B4n10.c5 | supplementary | Lemma 'B4' run at n=10, k=5, B*=672 (used in the proof of Proposition 'G410', step 'G10:5') | n = 10 | (5!)^2/5 = 2880 (the order of K when [P:K] = 5) | 1314-1316 | none |
