# X · Cycle 3 independent review

PI-3 and the corrected PI-4 pass the mathematical audit on the stated designated subcubes. L3b passes as an external deterministic reduction. These arguments are independent of P versus NP. The small arithmetic control is finite. It does not implement the whole table.

## PI-3

For all sufficiently large q, every verified failure at E of length n≤cm² has minimum affine certificate codimension Θ(min(m,n²)) relative to the fixed complement of P. A falsifier would include arbitrarily late failures with unbounded distortion, or a resource or coding flaw in this construction. The lower bound concerns a single fixed answer on the entire affine slice. A menu can work without one answer working everywhere.

* Restricting blocks A to zero projects the dual equation space. For each remaining S the preimage of the supported equations consists precisely of the old equations supported on A∪S, with kernel supported on A. The maximum-density penalty therefore gives dimension ≤t|S|/8, even for mixed equations. The discarded count is ≤8p/t.
* Put h=t/2. Every nontrivial binary sign of the projected field product pairs the two inputs nondegenerately. Summing over the second input first leaves one of 2^h first inputs at every frequency, with either sign. At frequency zero each contribution before translating by z has positive sign. Thus the normalized indicator has constant coefficient 1+(2^ℓ−1)2^(−h) for zero and 1−2^(−h) otherwise. Other coefficients are bounded by (2^ℓ−1)2^(−h). These sharpen the bounds used in the draft.
* Summing the other terms over supported frequencies relative to the positive constant gives at most (1+2^(−t/8)/(1−2^(−t/4)))^J−1. As J≤q and t≥32 log₂q−64, this is O(q^(−3)). Hence every prescribed joint color vector occurs eventually. The conditioning argument requires linear equations through E. No analogous statement was checked for nonlinear summaries.
* The second aligned dictionary keeps k freely variable low bits even for the final slot of a block. At entry both work heads see blank. The scratch tape needs no special symbol. Initialize ℓ accumulator zeros, count all offsets from the scratch end in finite control, and erase inactive cells before resuming. The chunk source and payload destination do not overlap. The two saved chunks cost at most 2 floor(k/3) control bits plus counters, giving poly(t)·q^(1/3) states. There are constantly many chunk pairs. Exhaustive field construction takes polynomial time in q because h=O(log q). The total runtime before decoding is O(log q+p+√n), including discarded blocks, pad and rewind. Since n>H, all but the O(p) term are o(n²) even after adding the O(n log(n+2)) decoder. Choose δ small after fixing these constants. The matching upper bound follows by fixing the live leaves as in X-P.

From this directory run

    python3 -B fourier.py | diff -u fourier.json -

CPython 3.12.3, no dependencies, no diff. The script checks 768 exact character sums on F₁₆, all four normalized spectra and six two-block constraints, including mixed, duplicate and high-density cases. For t=8 and ℓ=2 the largest nonconstant-to-constant ratio is 1/5. The two-block sum bound is 24/25. In the saved arrays the first two numbers are equation masks, then the discarded coordinate mask, attained color count, and least positive multiplicity. This checks the color lemma only.

## PI-4 · Length matters

I challenged the initial unrestricted reading. The amended length condition is essential. For either family let N₁ be the shortest common failing satisfiable formula over the designated subcube. Then N₁=Θ(m²). Its negation allows arbitrarily small or large N₁/m² along an unbounded sequence. PI-1 or PI-3 rules out n≤cm² by the zero-probe case, since any satisfying answer on a common failed formula would certify the same pair. Conversely choose the positive units through index m. They have length 3m(m+1)/2+12m, force m ones, and every emitted one consumes a distinct tagged field from a stream shorter than m. This uses rejection on exhaustion. The public size suffices to construct this pair in FP at zero designated probes.

For every cap between 15(floor(H/15)+1) and cm² the positive and negative repeated units form a minimum two-element menu. Both runs resume from the same reset configuration with identical clocks and no further input access. A single run distinguishes which verified failure to select. Simulating its visited leaves costs O((log q)²) probes, matching the lower bound at E for bounded answers. This gives a restricted separation between a menu and a single transcript certificate. It provides no obstruction to an unrestricted FP refuter.

## L3b

For each fixed finite family of standard-true polynomially bounded open search axioms, a polynomial-clock strategy winning on all e and every legal consistent choice function yields one with at most one genuine call. A counterexample would be a successful many-call strategy with no successful one-call strategy. I reviewed the version in L/delta.md using L3's two universal maps.

After each successful simulated reply, the finite history extends to a legal total oracle by totality. Repeated questions obtain identical replies by the deterministic code, formula map and extractor. Hence the next question length and its production time satisfy the promised bounds, even for the first failed question. Upon such a failure the actual call supplies a legal witness, which the forward map extends to a satisfying assignment on the very formula that failed. That question cannot be an earlier successfully simulated repeat. With no failure the terminal history extends and the initial guarantee applies. The maps and external simulation have fixed polynomial overhead in the original code length. No oracle access is added to the native machine. Selecting one among finitely many answer symbols can expand syntactically to a fixed term with default arguments for the other symbols. That term need not evaluate just one oracle node. The one-call bound is for the external procedure.

Next falsifiable issue is whether any one fixed total search axiom in L3b can be eliminated without assuming an FP witness for it. No such conclusion follows from compression of a polynomial interaction to one call.
