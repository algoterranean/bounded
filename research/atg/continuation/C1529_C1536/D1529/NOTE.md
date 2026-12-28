# D1529 — Proof-syntactic finite interface and exact dynamic witness degree

## D1529.1 Actual raw append cut; derive old atoms BEFORE source evaluation

Take D1513's cofactor leaves, with static defined relative to code and all fresh s terms, but allowing fixed public p-dependent data. A syntactically checkable class of remaining leaves is a literal raw formula constructor with the following data:

* A standard finite list of static legal old CNF words B_i(p), disjoint renamed variable blocks (offsets computed from actual raw widths).
* A static list I_i of distinct existing variable positions in each block, whose TOTAL cardinal k is externally standard finite. The positions themselves may be nonstandard represented integers.
* A dynamic clause-list term T(e,u,earlier source values), whose literals refer only to the k interface wire ordinals. It may have nonstandard length, repeated clauses, arbitrary polarities, or an arbitrary generating FP algorithm.

Compile raw F as concatenation of the shifted full B_i clause words followed by T with literal variable indices renamed to actual interface positions. There are no added private variables. A checked total constructor may return a fixed false formula on invalid T, or retain a source guard showing legality before first occurrence. Source can equivalently use shifts, raw concatenation, and fixed layout equality identities to this term; a literal constructor or a verified equality/root shape supplies the syntax certificate. Purely arbitrary FP leaves are not covered simply because they have an FP implementation.

The exact decoder in the physical solver recomputes the fixed prefix, checks original raw grammar and equality of that prefix, then verifies that every tail literal is an actual interface position and converts it back to a wire ordinal. No metadata, hidden witness, actual source trace, or knowledge of T's producer is needed. This is stronger than requiring an assumed degree-equivalence annotation. The proof compiler can derive the candidate old key list just from the static layout at the constructor occurrence, independently of evaluating the dynamic T. If the old data are legal but malformed tail is possible, use the total checked constructor and include its fixed-false default as one additional static key.

Construct the refined old keys

    B_(i,s) = B_i AND (each interface variable j equals s_j)

for every i and every standard bit pattern s of length |I_i|. Their physical representation is the old B_i word plus the indicated unit clauses; no additional witness variables are required. This finite family is selected *before* e,u and before new positive witness revelation, even if F itself depends on them.

For any actual generated F, enumerate 2^k interface tuples t (fixed standard constant number), and keep exactly those satisfying the decoded dynamic tail T. Define the exact endpoint

    L_F = OR_{t satisfies T} AND_i B_(i,t|I_i).

The endpoint is an actual finite positive witness-lattice expression, although the tail relation on raw witness coordinates can be arbitrary NONMONOTONE. The refined atoms absorb all variable negations; no negative existential or UNSAT certificate is required. No expansion of T to a huge circuit, and no requirement that the syntax of T itself be bounded.

## D1529.2 Explicit exact witness transport

Projection: given a represented genuine valid marked assignment w of F, read its k interface positions t and split w into the disjoint original private blocks. Each block is a genuine marked witness of B_(i,t|I_i) and t satisfies all tail clauses. Insert the finite branch tag and disjoint conjunction witnesses to obtain a genuine witness of L_F.

Section: from a represented marked witness of L_F select its tagged branch t, extract each refined witness, and concatenate the original private blocks. The appended unit clauses ensure the interface values are precisely t; because t satisfies the decoded T, the concatenated vector verifies against the full literal raw F. Both maps are uniform FP for this fixed external layout size, including nonstandard explicit raw input/assignment length. Each formula parse and tail check needs polynomial time in explicit size, as does unit-clause refinement and actual marked witness slicing. All branch tags are standard finite. These constructive maps are true guarded FP implications in the original verifier semantics and therefore available in actual U hulls. For proof-relative T0 include these exact identities or derive them from its axioms; they do not follow from syntax of arbitrary proof alone.

This gives a fresh nonmonotone source closure of G1523's monotone finite-basis theorem: conjunctions of private old witness blocks can interact through arbitrary Boolean constraints on finitely many exposed witness bits. E.g. XOR of two such bits can eliminate combinations even when both old keys have witnesses. Knowing only whole-block SAT statuses is insufficient; the static refined-key family supplies precisely the missing joint information.

## D1529.3 First occurrence without assuming endpoints or witness words in code

Apply D1524.1 to the refined family from every recognized ground cofactor layout in a finite ordinary E proof, plus any static dependent keys needed for coverage. Alternatively G1523.1 repairs the anchor by finite meet in the already fixed actual U hull. All layouts must be fixed p-terms independent of the eventual code and external positive witness words; only T is unrestricted code/history-dependent. In the D1524 variant choose the finite compatible mask before e, then realize positive witnesses and preserve negative omissions in K. In G1523 variant choose A* before e and use phase solver; no change to p needed.

Solver can decide recognized F by scanning the tail on each of its standard 2^k possible tuples, returning YES iff at least one accepted tuple has all required refined atoms marked present. It need not reconstruct the external witnesses or run a general search for them. For each positive outcome the section gives the separate YES assignment in K. For a negative outcome every hypothetical genuine assignment to F projects to an omitted refined atom, hence contradicts the fixed mask or guarded anchor. This is safe at FIRST occurrence: decoder uses actual F and static layout/mask only, not current or future Q. A dynamic tail may even use the preceding separate YES witness words as data.

If several recognized layouts match the raw word, use any fixed ordering; each certified interpretation classifies true represented witness existence in K, so cannot give conflicting verdicts on that K. For arbitrary off-family queries define s by defaults exactly as before. With all actual ground Q obligations covered by these finite layouts or other established source classes, get a finite ordinary E noncollapse via D1513 and actual native-record interfaces. This is not a freshly compiled generic physical variable-code solver, nor an unconditional ordinary PV1 independence proof. An actual FP decoder and bounded record interface are the mathematical construction inherited from previous roles; this cycle checks the raw formula, exact decoder and marked witness transfers.

## D1529.4 Source proof recognition and strict limitation

The derived atom list is mechanical *on recognized syntax*: traverse the actual cofactor expression DAG, detect a declared raw checked append compiler (or prior verified source identity to that compiler), inspect staticness of layouts, generate refinements, and retain the arbitrary data-producing tail as a black box. The endpoint menu then needs only the evaluated raw F. Unlike D1524's merely assumed sandwich certificates, no independent proof is needed for each possible tail value of the recognized constructor. A later proof equation that identifies an arbitrary raw term with this constructor may be used only if established by old guards/earlier verified obligations; no circular appeal to future Q. The current artifact implements exact raw parsing/prefix recognition and family-specific compiler; it does not implement a universal scanner of actual ordinary E proof ASTs, which may use arbitrary opaque FP functions.

There is a precise barrier to dropping the externally finite interface hypothesis. Give each of n one-bit private blocks a tautology. Permit arbitrary dynamic CNF tail over the n exposed wires. All two refined keys per block are easy genuine positives with known witnesses; the full query is satisfiable iff an arbitrary n-variable input CNF is satisfiable. Any uniformly polynomial-time exact mask-only classifier for this unbounded-interface family would decide SAT (under standard P≠NP impossible), even with all independent refined witnesses disclosed. Hence the cut certificate is not a general proof from finite source term count or uniform local summaries; cross-interface width, not number of source terms nor individual block status, matters. More generally dynamic private literals, arbitrary source-generated atom bodies, and nonuniform shifting/transformation of the layout are genuine gaps. Bounded frontier-width tail compatibility via G1523.4 is a possible broader specialized interface, but not established here for arbitrary formulas or all ordinary E proofs.

## D1529.5 Fresh verification

Python uses the pinned original raw grammar and physical raw verifier through native_wrapper1130. In 256 compiled actual formulas, all 16 arbitrary truth tables of two interface bits are tested across 16 old-block pairs (unrestricted, two-variable disequality, a fixed bit, and impossible). Checks: 126 positive mask decisions with external marked-witness section, 130 negative decisions, 512 genuine projection witnesses, 16 exact raw noninterface-literal rejection cases. Every decision crosschecked by exhaustive genuine assignment verification. Tests are finite, not a complexity or model-theoretic proof.

FiniteCut.lean checks the general semantic cut equivalence (arbitrary relation on signatures), positive and negative mask rules. The abstract reverse direction uses classical choice over arbitrary I, whereas the actual finite block section above is explicit and FP; no claim of choice-free abstract theorem or verified raw compiler in Lean. Replay using Lean 4.26.0; no commit/push.
