# L516 — biclique width obstruction and streamed resources for multipoint congruence certificates

Cycle 516. Dependencies L492/E493 exact sorted congruence, L500 bitonic width minor, L508 explicit dictionary tradeoff, PI207/E509 exact big-base fingerprint, G511 cut-signature rank. PI208 separately proves the exact multiset criterion by several small integer evaluation points. This note concerns the **literal expanded graph and arithmetic register resources** of that alternate encoding, not the multiset theorem itself. Actual PV ground stage, original W and original marked native clocks unchanged. No stage SAT or lower bound on all equivalent encodings.

## 1. Isolate the actual one-symbol evaluation graph

Fix an actual symbol group of m distinct syntactic application/atom records, faithfully encoded into complete r-bit codes X_i (original records) and Y_i (guessed sorted records), including actual key fields, payload and fixed ID. Colors are abstract finite class labels. Sorted-by-(key,ID) and adjacent equal-key payload conditions remain as in PI207; every genuine ground formula remains. Let T_1,...,T_s be distinct fixed evaluation integers at least R=2^r. For each j compute the two actual products

    A_(j,i) = A_(j,i−1) (T_j−X_i),  A_(j,0)=1,
    B_(j,i) = B_(j,i−1) (T_j−Y_i),  B_(j,0)=1,

through i=m, and require A_(j,m)=B_(j,m). Under PI208's exact criterion s=m suffices for equality of the complete size-m multisets (monic difference degree≤m−1). This note does not assume fewer points suffice or replace a required point by a probabilistic test.

For small points T_j=R+j−1, 1≤j≤m, each factor positive≤R+m, every product prefix≤(R+m)^m. A full untruncated word width

    W = 1 + m ceil(log₂(R+m+1))

suffices for every product and ordinary intermediate nonnegative computation, with a conventional larger temporary if chosen. Hence W=O(m(r+log(m+1)+1)), in contrast to the PI207 full single large-base product width O(m²(r+1)). The new encoding has s separate evaluations, so this is a **peak accumulator word size**, not the total bit count or a circuit graph-width conclusion.

We first take a high-level explicit arithmetic factorization: each record code is a named r-bit integer variable (or a distinct named variable attached through its genuine field-concatenation definition), each factor U_(j,i)=T_j−X_i is a distinct variable, and each pair of adjoining accumulators is linked by the literal factor relation A_(j,i)=A_(j,i−1)U_(j,i). Use ordinary primal graph on named variables with each factor scope a clique. All evaluation arrays are unrolled, regardless of the order in which one physically computes evaluations. The same construction for Y only adds vertices/edges; structural lower bound already holds in the original-input X side.

## 2. Exact complete bipartite minor in the high-level evaluation graph

For each evaluation j, take a branch set

    P_j = { A_(j,i):0≤i≤m } ∪ { U_(j,i):1≤i≤m }.

Include any explicit local arithmetic helper names belonging only to that chain if needed. The set is connected: successive accumulator variables and corresponding U occur in the same multiplication factor. These P_j are disjoint because the actual evaluation arrays are freshly named for every j; X variables are not included. Take m more singleton branch sets Q_i={X_i}. The subtraction factor U_(j,i)=T_j−X_i gives an edge between P_j and Q_i for every pair i,j. Contract each P_j and delete surplus vertices/edges. Thus the isolated explicit multipoint arithmetic graph contains K_(m,s) as a minor.

For m≥s, the complete bipartite graph contains a K_(s+1) minor by matching s−1 disjoint left/right pairs into connected branch sets then retaining one unmatched left and one unmatched right vertex. All chosen sets pairwise adjacent. Symmetric when s>m. A clique of h vertices requires bag size≥h (connected vertex-occurrence subtrees pairwise intersect and finite tree subtrees have the Helly property). Treewidth monotone under minors by the ordinary bag replacement argument of L500. Consequently

    tw(explicit high-level evaluation graph) ≥ min(m,s).

For the actual exact s=m scheme, this is a **linear width obstruction in the same-symbol record count** even at the high-level scalar-word graph. It does not require large multiplier bit scopes or any proof of syntactic record value independence. Named records are distinct vertices even if a proposed diagram later forces some keys or payloads equal. Conversely if one soundly merges proved-identical record fields or computes evaluations using a different joint arithmetic algorithm, this explicit branch-set argument may not apply. We have not established a lower bound for optimized multipoint evaluation, symbolic coefficient compression or arbitrary equivalent arithmetic encodings.

Sequentially computing evaluation 1, then 2, etc. does not magically remove these dependencies from the actual unfolded circuit graph: every chain still has a factor reading every fixed input record. Similarly computing record-by-record while retaining all s accumulators has the same explicit minor. Packing all s registers into one giant high-level vector variable changes this graph but its numeric alphabet and bit width grow; it is not evidence of small finite-domain dynamic programming cost.

## 3. A bit-level minor in one explicit exact implementation

The following stronger result uses a specific faithful complete record layout and standard low-bit gates; it is not claimed for every possible bit serialization or optimized multiplier.

Choose the code's least significant bit to be one designated actual payload bit (e.g. the low bit of the result-color encoding for a function record, or the actual relation atom bit). All other key/payload/ID bits can be placed arbitrarily in the remaining fixed positions, retaining faithful decoding. Sorting compares the actual semantic key and ID fields separately, so this layout does not change its meaning. The integer multiset criterion uses only distinct faithful codes and is unaffected by such bit permutation. Record result term names are distinct syntactic application terms within the symbol group; relation atoms likewise distinct. Thus the designated original payload-bit variables x_i are distinct named vertices, even where their values could coincide or be forced constant by further genuine constraints. Use the explicit unsimplified literal circuit with dedicated record/evaluation wire variables, and do not eliminate range-proved constant low bits.

The low bit u_(j,i) of T_j−X_i is the parity of T_j xor x_i (ordinary unsigned subtraction, no negative result because T_j≥R). Implement this low-bit operation as its own local XOR or literal identity/negation gate with explicit output variable, not silently aliasing outputs across evaluations. The low product bit satisfies the exact elementary equation

    a_(j,i) = a_(j,i−1) AND u_(j,i),

because any higher multiplication terms are divisible by 2. Implement the schoolbook exact multiplier with this explicit low gate, ordinary higher-bit arithmetic, and fixed-width full output. Keep a_(j,0) as a dedicated initialized variable with a unit constraint. These low gates are part of the actual multiplication, not independent unchecked surrogates. Their full Tseitin definitions give primal edges x_i−u_(j,i), u_(j,i)−a_(j,i), and a_(j,i−1)−a_(j,i) (and others). Higher bit-gate wiring cannot remove them.

For each evaluation j take the branch set of its own low accumulator bits and factor low bits, plus any dedicated local helper wire needed for a parity gate. Consecutive accumulator bits connected; every u attaches to its local a. Each branch set disjoint from other evaluations by fresh dedicated naming and disjoint from original x_i. For every i,j the low-subtraction gate has an edge to x_i. Contract these disjoint low chains to get K_(m,s) in the actual bit-level CNF primal graph. Therefore its width is also ≥min(m,s), i.e. ≥m for this explicit unsimplified exact s=m implementation.

If an implementation shares parity gates across evaluation points, substitutes constant bits, folds products known even via arithmetic identities, aliases outputs instead of this dedicated wiring, or uses a different serialization (e.g. fixed ID as lowest bits), this particular bit-level branch proof need not apply. The high-level direct-chain theorem of §2 does not use the low-bit layout. We are not claiming a bit-level lower bound based solely on equivalence with multiset equality. The code placement and dedicated gate condition are both genuine choices allowed by exact fingerprint semantics; they make this a concrete explicit family, just as L500 did for bitonic routing.

## 4. Streamed explicit upper resource bound for an isolated list

The smaller W really can improve a **constructive upper workspace/graph resource bound** despite the linear biclique lower obstruction. Consider an eval-major schedule for one symbol group. Keep all m input and m guessed sorted-record bits (2mr), perform actual adjacent sorted-key/payload checks with O(r) local scratch, then for j=1,...,s evaluate the X product and Y product sequentially. While computing Y keep the one completed X product of width W; assert equality and drop both finished products before the next point. Thus no need to maintain s full numeric products simultaneously.

For each exact bounded multiplication use one valid schoolbook shift-add implementation: keep the two operands (zero-extended to width W), previous and next partial sum W-bit words; for each multiplier bit conditionally AND the shifted multiplicand bits and add to partial sum by one ripple carry chain, then forget that stage except its output sum. Because all values are nonnegative and the full product is within W, every partial sum also fits W, with exact overflow convention checked by the existing gate argument (or wider temporary as needed). Low output parity can remain a dedicated explicit gate as §3, connected to the genuine product; all gate relations are full definitions. Every multiplication stage has O(W) active operand/accumulator/gate bits, although the total number of gates over W multiplier bits is O(W²). Similarly fixed subtraction uses a local ripple borrow chain and O(W) scratch. Give a path bag for each successive arithmetic stage containing retained record bits, any saved X product, both current operands, local partial-sum input/output and carry/conditional gates; connect successive output/input register bags. Every clause scope fits its stage, all retained variables occur over their actual contiguous lifetime. The same applies to each local record check and final product equality. This is an explicit path decomposition of the **isolated per-symbol bit encoding using this sequential gate construction**, with

    bag width+1 = O(mr+W) = O(m(r+log(m+1)+1)).

It respects one unrolled circuit (no destructive reuse of a Boolean variable across unrelated times). The s=m biclique lower is compatible with this bound; it leaves a logarithmic/field-width gap. Total gate count remains polynomial O(s m W² + m r), so short memory does not mean cheap total arithmetic. For the high-level scalar graph holding all record variables plus current factors/accumulators gives O(m) width (for two lists still O(m)), matching its linear lower in the s=m case. The scalar alphabet can be exponentially large, so this high-level upper is not a bounded-color orbit width algorithm.

The analogous isolated sequential upper for PI207's one huge-base product is O(mr+W_big) with W_big=Θ(m²(r+1)) in its explicit full-bound design. Thus the new smaller evaluation points really reduce the represented peak word/path-bag upper for that particular arithmetic implementation, at the cost of s=m chains and their unavoidable direct biclique. This is a comparison of explicit construction bounds, **not** a claim every big-base circuit needs the larger graph width or every optimized multipoint circuit obeys the lower bound. The alternative record-major schedule retains s full accumulator words while scanning one record, costing O(sW+r) memory; it is not the eval-major bound.

In the combined actual stage, other genuine quantified-instance ground formulas and record groups share original term/atom fields. A complete schedule must retain their actual occurrence frontier, as L508. The upper above applies only to an isolated symbol's fingerprint/sorted check with all its record input bits available. External original term wiring, optional canonical numeric constraints and formula factors can require additional bag width; no actual full-stage decomposition or positivity invariant follows.

## 5. Scope of the structural result

The arithmetic factorization is exact theorematically by PI208, not a probabilistic fingerprint, and this note leaves all genuine ground axioms/type clauses untouched. In the actual full enumerated stage, growing same-symbol record lists do occur (L484); for this explicit direct multipoint design their high-level biclique, and under the stated low-bit implementation their bit-level biclique, rule out a uniform fixed graph width across all stages. No rate relative to arbitrary enumeration-stage index asserted. Proving exact multiset equality via smaller numeric evaluation points is a meaningful arithmetic improvement but cannot alone establish a useful treewidth or tensor-state bound, or solve the original finite-stage nonzero problem. A different simultaneous/coefficient evaluation DAG with verified proof and width resources may avoid this literal construction. No general lower bound on such alternatives, arbitrary EF proof size, semantic NoRef₂ or original bare PV₁ nonproof is obtained.

[Finite controls](../../experiments/biclique516.py) explicitly construct direct evaluation-chain graphs, the dedicated low-bit parity/AND branch sets, check disjoint connected contractions and complete bipartite edges, and verify actual eval-major shift-add product semantics and width bookkeeping on finite records. They are structural/arithmetic controls, not a solve of any actual full bad-type stage.
