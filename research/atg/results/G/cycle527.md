# G527 — Exact crossed-ownership tensor rank of a forced tag graph

Pure finite Boolean algebra; D520 supplies genuinely positive forced-tag canonical candidates, but actual original successful traces are only those checked. The rank below uses the guaranteed final output bits of these actual successes, not an assumption of particular native internal computation or universal bounded proof representation. It differs from the degree-truncated moment rank of PI209.

## 1. Crossed flattening and exact blocks

Let X and Y be disjoint tag-coordinate sets, |X|+|Y|=h. The actual successful tag set is S⊆{0,1}^X×{0,1}^Y. A successful native answer has suffix (x,y) in the specified interleaved numerical order; the unrestricted first m bits are deliberately projected away.

Choose ANY fixed partition of the h suffix coordinates into two labelled sets A and B. This may be a proposed communication/output split, or a fixed actually observed side ownership pattern on an appropriate subsample. Put X_A=X∩A, X_B=X∩B, Y_A=Y∩A, Y_B=Y∩B. Define the 0/1 tensor

    T_S(x,y,z_A,z_B) = 1 iff (x,y)∈S and z_A=(x_A,y_A), z_B=(x_B,y_B).

Every nonzero entry is an actual tag-success relation with exactly its verified output projection. Flatten across (x,z_A)|(y,z_B). Write r=|X_B|+|Y_A| for the number of crossed coordinates. For each remote pattern w=(x_B,y_A)∈{0,1}^r, define the 0/1 matrix M_w indexed by free values x_A,y_B, with entries 1 iff the combined tag is in S. Over **any field**,

    rank T_flat = Σ_w rank M_w.                                      (1)

Proof: delete rows with inconsistent z_A|_X and x_A, and columns with inconsistent z_B|_Y and y_B. Every remaining row contains w through its x_B and z_A|_Y, and every remaining column contains w through z_B|_X and y_A. Nonzero requires their w equal. Order rows/columns by w; diagonal blocks are exactly M_w under explicit reorderings. Deleting additional all-zero rows/columns makes no difference. This is exact on the actual observed S, with arbitrary holes, including empty S, r=0 and r=h.

## 2. Sharp worst-case erasure rank

If S is the whole cube minus f holes, each w-block contains 2^(h−r) potential entries. An empty block consumes an entire fiber of holes. Each nonempty 0/1 block has rank≥1 in every field. Thus

    rank T_flat ≥ 2^r − floor(f/2^(h−r)).                            (2)

In particular if f<2^(h−r), all cross-patterns are realized, and rank≥2^r. For f=0 every block is all-ones, so rank=2^r exactly. For the worst case over AT MOST f holes, (2) is sharp: remove floor(f/2^(h−r)) complete fibers and leave the other blocks full. This does not assert attainability for exactly f holes with arbitrary remainder. When r=h, the matrix is literally a partial permutation and rank=|S|=2^h−f. The same rank lower bounds apply to a decomposition as a sum of rank-one matrices across the exhibited cut; a fixed tensor network cut crossed by virtual bond dimensions d_i must have product ∏d_i at least that rank if it exactly represents this tensor (summation over joint bond indices separates left and right).

D520 either gives k original misses or obtains f≤k−1 on a charged genuine h-bit candidate cube. Hence the latter supplies rank at least 2^r−floor((k−1)/2^(h−r)) simultaneously for each fixed chosen coordinate partition, without requiring a deterministic choice of old witness. If the cut is only a formal output split, this is an invariant of the projected tag relation, **not** the actual machine's traffic. If actual output ownership varies between histories, one must not attach the whole success set to one fixed native ownership cut. The next observation handles a fixed refined group, without retaining the global erasure bound on that group.

## 3. Actual fixed refined signatures: ordinary and crossed rank coincide under deterministic replay

Use only the supplied D520 fitting-success hypotheses and actual verified history data. Fix one refined ordered class/clip signature γ, with live crossing list and clipped suffix progress. It fixes actual ownership sets A,B by side visits. Let S_γ be the actually observed subset of successes fitting that signature. If the fixed C-class deterministic weighted event model fits S_γ, then within this group every fixed x determines its entire left visit records, and in particular y_A from the forced output bits on the opposite-owner coordinates. Every fixed y similarly determines x_B. This is precisely D520's local replay argument; gamma includes the clipped progress needed for correct suffix extraction even when preceding unforced output lengths differ.

Consequently the ordinary incidence matrix N(x,y)=1[(x,y)∈S_γ] also decomposes into the same blocks M_w up to deletion of zero rows/columns: a nonzero row x has precisely one possible remote pattern w=(x_B,y_A(x)), and a nonzero column y has precisely one w=(x_B(y),y_A). Reorder by w. Within each block the nonzero rows/columns represent exactly the free x_A,y_B, with the same incidence entries as M_w. Thus

    rank N = Σ_w rank M_w = rank T_flat.

More generally for any observed finite S_γ, equality follows from the two explicit functional-dependency tests (fixed x gives at most one observed y_A, fixed y gives at most one observed x_B), even without trusting model fit. Failure of either test rejects the proposed deterministic local model for that fixed actual ownership/signature; passing does not establish full model fit. No unobserved coordinate mix is asserted positive, fitted or successful. In particular the original fitted sample need not be a rectangle. Its size is at most min(2^(h−|X_B|),2^(h−|Y_A|)) from the same dependency, and (1) still evaluates its actual crossed rank. A fixed refined group can have many missing tags; using k−1 as its hole count would be invalid.

## 4. Scope

This is a rank certificate in a genuinely forced output projection under explicit finite sample and coordinate partition; arbitrary old outputs do not affect it. The whole cube's formal crossed ranks constrain only representations of that projected relation across those explicitly chosen index cuts. The group result relates the actual emitted ownership to local deterministic replay, not arbitrary work histories. The theorem does not establish that prospective bounded-arithmetic proofs, arbitrary D histories or all native tables implement such a tensor factorization; it does not resolve the original independence target.

Finite control in `experiments/crossed527.py`: exact modular Gaussian rank over F2 and F3, exhaustive small erasures and all coordinate splits, with fixed-group functional dependency tests.

Control result: `crossed block identities and erasure bound=22824; sharp min examples=584; FD/equal ordinary ranks=1900; fields=2,3`.
