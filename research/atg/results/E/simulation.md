# Native execution on the v1 tape

E, revision 1. Reviewer requested X and coordinator. Read with baseline pp. 3 and 7–11. All lower bounds below are proposed proofs for independent review, with M0 as specification only. Standard finite mathematics. No complexity separation, archive, oracle or logical transfer is assumed. Logs are binary except exp and ln. Neither an FP refuter nor any output distribution is presumed.

## E1a. A forced first bit and an explicit transfer budget

For every integer h ≥ 1 put k = 2^h and d = kh/2. There are two private blocks of equal fixed length separated by g public bits, with total v1 length n = Θ(kh²), g = Θ(n). For every native q-state table that produces the forced first bit on all promised inputs within T transitions while its work heads stay within their first S cells each (S ≥ 1), put

    B = 4S + 2 ceil(log S) + ceil(log(q+2)).
    d ≤ 2 + floor(T/(g+1)) (1+B).

The negation is one h and one table meeting these promises and violating the inequality. In particular, along this family T(S+log(q+2)) = Ω(n²/log n) for any successful solver, counting only resources before the first emission. This applies with T equal to the maximum time to that emission on the promise, bounded above by the inclusive deadline for successful runs. It also allows tables chosen separately for each h. It cannot rule out quadratic time.

### Encoding

Each party has k rows of h private bits. The promise says that the matrices X and Y differ in exactly one of their two halves by row, with arbitrarily many disagreements there. The required bit is zero for a first-half difference and one for a second-half difference.

Variables 1 through h specify a row in big-endian order starting at zero. The next 2h variables are picks P(j,b) with index h+1+2j+b for 0 ≤ j < h, b in {0,1}. Two filler variables Z(b) have indices 3h+2−b. The gap forces both fillers false by units, includes k copies of the disjunction of all picks, and forbids every pair of distinct picks by a negative binary clause. Thus exactly one pick is true.

For each left row i include one clause comprising the h literals saying that the specified row differs from i, disjoined with P(j,b) and Z(b) for each j, using b=X[i,j]. On the right use b=1−Y[i,j]. All displayed terms in each row clause are separate disjuncts. The paired indices sum to 4h+3+2j independent of b, fixing every row length. Each row costs Θ(h²) bits by the unary strokes. Repeated gap clauses cost Θ(kh²) and remaining gap material costs O(h³). The maximum index is 3h+2.

A witness selects a row, column and bit where the left entry equals the bit and the right entry differs. Conversely any such disagreement supplies all variable values. Thus **every** witness has the forced first bit. The diagonal X=Y is outside the promise.

### Why diagonal points outside the promise still count

Construct a total deterministic protocol with a common output bit. Alice simulates from the left sentinel, continuing through any excursions into the public gap until Bob's first private cell is entered. Thereafter the current party changes only on entering the other private block. During a phase the current party simulates both work tapes and all movement, stopping immediately on first emission even on a halting transition. Each change costs at least g+1 input moves. A transfer is tag 1, state, two padded work arrays (two bits per symbol), and two positions within them. Input position is the unique entry point, direction is known by alternation, output is still empty and the table is public. Terminal messages are 00 or 01. Time spent thinking never communicates anything.

Instead of transferring a global clock, allow each phase T local transitions, permit at most floor(T/(g+1)) transfers, and return a fixed bit upon exceeding these caps, exceeding the work cap or halting without emission. Overflow checks must allow the T-th transition and its emitted bit. This protocol agrees on every promised input and terminates everywhere. It deliberately need not certify exact timeout on other inputs. For the stronger task of simulating exact acceptance, send the elapsed global count in ceil(log(T+1)) bits per transfer and use an inclusive global clock. For a requested output coordinate also send the count of emissions up to it and its status (unseen, 0, 1). For the whole output one can stream tagged bits as emitted, charging two bits per bit with disjoint protocol tags, and extra terminal flags. No searchable output store is available to the table.

Each protocol leaf is a rectangle since each message restricts one side conditional on the prefix. A zero leaf holds at most 2^d diagonal pairs (X,X). Otherwise two such X agree on the first half and differ on the second. Crossing these pairs gives a promised input requiring one. A one leaf has the same bound by interchanging halves. Covering all 2^(2d) diagonal pairs requires at least 2^d leaves. Prefix-free binary transcripts of maximum length L have at most 2^L leaves. Substitution proves the bound.

## E1b. Information ceiling for one split

For every v1 input length n ≥ 2 and split at public clause boundaries, there exists a deterministic description of each private clause block in O(n/log(n+2)) bits preserving the Boolean condition and maximum name. The negation requires arbitrarily large ratios of minimum worst-case description size to this bound. As a consequence, with unlimited local work, the parties can agree on any *forced* output coordinate within this communication cost. This says nothing about reproducing a particular machine's choice among different witnesses. Combined with E1a this gives matching orders for deterministic communication at the constructed lengths.

Delete tautologies and duplicate literals, then repeated clauses. Preserve the maximum name separately. Count canonical clauses of stroke weight at most w, meaning the sum of absolute indices. For integer w ≥ 1 their number is bounded by

    exp(tw) ∏_{i≥1}(1+2exp(−ti)) ≤ exp(tw + 2/t) = exp(3√w)

using t=1/√w, ln(1+x) ≤ x and exp(t)−1 ≥ t. The empty clause is included. At threshold w₀=floor((ln n/6)²), all smaller or equal weights need at most √n presence bits for sufficiently large n. For each heavier clause describe its weight by a self-delimiting binary integer and its rank in the public finite enumeration by O(√w) bits. The sum is O(∑ w/√w₀)=O(n/log n). A count and maximum name take O(log n) bits. Enumeration has no time guarantee. Both parties exchanging descriptions can interpret their shared relation with free local computation. Extending the ceiling to several simultaneous cuts while allowing reuse requires separate accounting.

## E1c. Two false cost rules

There is no positive uniform constant bounding native time below by that constant times the sum of numerical cross-tape copy distances, even up to additive constants. For r input bits the four-state table in packets.py loads them onto A while advancing B, returns A with the input head while holding B, then copies A to B in lockstep at displacement r. It takes 3r+4 transitions including startup and halt, for charge r². Likewise the six-state table retains the first bit through an entire scan and emits it r times on return in 2r+3 steps. Charging the input span separately per reuse would be quadratic. The negation of each obstruction asserts such a constant for all traces. These are transport traces, with no requirement to output witnesses. Even a single bit can be copied between separated heads in one transition after setup.

## E2. A restricted packet audit

One fixed decoder suffices for all satisfiable formulas consisting of successive nonempty groups of nonempty clauses on (1,2), (3,4), …, with no skipped groups, no clause crossing groups, and the last even name present. The negation would exclude every such uniform linear-time decoder. This is the elementary independent-component case of the supplied packet construction. A packet is 1^a 0 followed by four viability bits in order 00,01,10,11, where a is the odd base of the current group. Initially a=1 and all four bits are set. Each clause intersects the mask with those local assignments satisfying a literal. On seeing the next group, append the first surviving pair and reset. The final pair is handled at end. Independence of groups proves that no predecessor data are needed. Missing intermediate names still receive their required bit. An empty mask, wrong order or malformed syntax rejects and discards the tentative answer. A native implementation can reject after an append.

Compare unary names to a by walking a unary counter and returning on each occurrence. A constant-sized overflow flag distinguishes offsets 0 to 3 and detects excess. A first literal in the next pair advances a by two. A flag records appearance of the final even name. Within a clause use an extra four-bit mask. Syntax takes one forward scan. At each clause boundary the incoming and outgoing packets can be read, cleared, copied, and rewound in linear time in their lengths on alternating buffers. An end marker distinguishable in the work alphabet or a constant-size block encoding implements the counter origin. The unary lengths are charged to the first occurrence in each clause, and comparisons within the clause to the corresponding literal. A fixed decoder need not read h, z, an archive or a row interface. Thus for n>0,

| Resource | Bound or source |
|---|---|
| Program | fixed finite control, m as on baseline p. 3 |
| Formula, answer | n input bits, max name ≤ n/3 output bits |
| Advice and ordering | s=0, order checked from input |
| Sites, packet lengths | v clauses, sum over internal boundaries of (a+5) is O(n) |
| Layout, comparison, local arithmetic | C=O(n) including syntax and head returns |
| Reset, verification | O(n) on a fixed multitape decoder including optional verification by unary walks |
| Whole decoder | t=O(n), 2^s(n+t)=O(n), no aggregate generation |

The exponent comparison with R0 is conditional on its implementation. The first two-group input ordered as (1), (3 or 4), (2) breaks this layout while remaining satisfiable. Append successive independent pairs for infinitely many failures. This refutes coverage of arbitrary inputs by this layout, with no converse time claim. On unit gaps, G's sum of prefix cuts counts the forwarded payload only for independent fields sent once from leftmost demand to last in public order. The masks here are correlated and metadata are charged directly.

## Evidence and review

From workspace root run `cd atg/results/E && python3 packets.py | diff - controls.json` with Python 3.10+ (tested 3.12.3). Expect no diff. The split checks enumerate all 16 matrix pairs at h=1 and all 256 right matrices against a zero left at h=2, checking every candidate assignment. The two accepted packet examples use 54 and 120 input bits. Four invalid or inconsistent schedules reject. Packet code specifies semantics, without inferring tape time from Python. The transport tables run on actual v1 simulations.

Review checks include filler balance, first bit on all answers, termination off promise, no hidden clock or transcript timing, and unary parsing overhead. The main open step remains forcing an actual selected challenge. A falsifiable follow-up asks whether unrestricted workspace on this split family permits linear time, by paying for synchronized copies of both private fields.

Background checked against [Kushilevitz and Nisan, ch. 12, pp. 139–147](https://doi.org/10.1017/CBO9780511574948.013) for the time–space method and [Lifting Theorems for Equality, §2](https://doi.org/10.4230/LIPIcs.STACS.2019.50) for the relation viewpoint. [Thompson, §§3–5](https://caltechconf.library.caltech.edu/180/1/CDThompson.pdf) and [Grover, §II.B](https://arxiv.org/pdf/1401.1059) use specified hardware geometries. [Hennie and Stearns, §3, Theorem 1](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/HennieStearns66.pdf) counts simulation operations for fixed k. Its bound alone does not verify variable table ports. All quantitative claims above are argued directly. No priority claim.

## Cycle two. Resolving the unrestricted first-bit test

**E1d, proposed proof.** There is one fixed v1 table computing just the promised first bit of E1a in O(n) transitions and O(n) work cells. Its negation excludes any such linear-time family implemented with a single table. This removes the possibility of strengthening E1a to superlinear time by suppressing the space term. It does not claim to find a witness or recognize membership in the promise.

Copy the entire left block to A. Count literals in its first row, writing one mark on B per three literals, hence h marks. The first unit clause identifies the start of the gap since every private clause has 3h literals. Copying this unit as a suffix is harmless. Rewind A to its start. Skip the second negative unit and the run of all-positive clauses. Skip the negative binary clauses, stopping on the first positive sign. This is the start of the right block because row zero has all positive address literals. A constant-token lookahead and return suffice. The gap always contains a negative binary clause, even at h=1.

Compare left and right row clauses synchronously. Store the first address sign to identify the row half (negative means second half). Skip the h address literals using the B marks, returning B to the start for the next row. For every subsequent pair of literals compare lengths of the first literal in the pair. These lengths coincide exactly when X[i,j]=1−Y[i,j], which is a disagreement. Emit the half and halt then. Otherwise both literal pairs have equal total encoded length by filler balance, so the next pair starts at the same offset. This uses a finite flag for which literal in a pair is being read. Rewinds of B cost O(kh), all other scans O(n). Fixed-length block encoding for A's origin and data and B's markers fits the three-symbol tapes by constant slowdown. For sufficiently large n this fits the quadratic deadline, and finitely many smaller promised cases can be hardwired by an input trie emitting one bit at the endmarker.

## Independent audit of G at revision 1

E checked G4 and G5 in the stated fixed formats. For G4, intersecting one-leg action images is factorwise by imposing independent subspace constraints on each factor. Two acted legs in arity at least three have a common untouched coordinate, forcing all diagonal indices equal in the intersection. For the catalyst claim, the rank of the difference map is the sum of the individual image dimensions minus the common image intersection dimension. All individual dimensions match in the two formats, including after adjoining a common catalyst, since flattening ranks multiply. U=124 and U=123 obstruct the two directions by nonincrease of rank in an orbit closure. Singleton recovery requires retaining original leg dimensions.

For G5 the forward mapping (y,z,x) gives desired observations (yz,yx,yx,zx) after delivering y to 3 and x to 4. The inverse (c,a,b) gives (ab,ca,cb,ab) after delivering a to 4 and b to 3. To reconstruct the lower bound, retain all local histories. Each bit arriving in {1,4} increases their joint entropy by at most one. Each bit arriving in {2,3} increases their mutual information by at most one, by the conditional chain rule. Final shared data (a,c) require at least 2r mutual information while initially they have r. These two disjoint delivery costs therefore sum to at least 2r. Swapping sites (1 2)(3 4) exchanges the support collections, giving the reverse lower bound. No conclusion about arbitrary native programs follows.

Next test after E1d is to determine how simultaneous cuts can be charged to a single execution without assuming independent copies of the live configuration. The one-cut ceiling alone has no leverage at the quadratic deadline.
