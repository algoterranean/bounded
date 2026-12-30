# G1449 — Exact source pullback lattice transport; local-to-global complementary-slot obstruction

This cycle tests the proposed route from ROOT1447's two-prime exclusivity to actual neutral-case exclusion. It gives an exact arithmetic transport for the **positive** source pullback, identifies a precise obstruction to obtaining its complementary negative slot from lattice operations alone, and isolates an unconditional formal gcd-witnessing theorem that does not achieve exclusion. It does not establish neutral exclusion, ordinary PV independence or a new accepted computational premise.

## 1. Actual source chart and its exact arithmetic positive transport

Fix the actual hypothetical W_s and the canonical pullback on the fixed genuinely physically total early-YES native solver from R1436.1. For arbitrary target A, call P_A(Z)=Canon(A,Z) its full canonical original-Q transcript predicate, with all length and physical-record checks. Sec(A,a) and Ret(A,Z) are FP maps, inverse on valid canonical assignments/transcripts. Thus

    ∃Z P_A(Z) iff ∃a Val(A,a), with explicit witness maps both ways.

For arbitrary bounded input framing, define the reduced positive lattice ideal

    I_A = (36, {36−18 Val(A,a) : all padded a}) ⊂ Z,
    I_P = (36, {36−18 P_A(Z) : all padded Z}) ⊂ Z.

Both are literally 36 Z if A UNSAT and 18 Z if A SAT. The equalities have a source-specific witness-preserving proof, not just an abstract count comparison. A nonbaseline row of I_A lifts by Sec to the equal coefficient in I_P; a nonbaseline row of I_P retracts by Ret to the equal coefficient in I_A. Baseline 36 maps to the public anchor; total row maps extend by testing each supplied row and using the anchor when invalid. They are FP on given row labels without any hidden witness search. The uncontracted two-column matrices ([1,1],[1,37] anchors and rows [1,1+d]) therefore admit explicit integral restriction maps in both directions: each target row copies one source row, either its Sec/Ret image or the fixed baseline. The common column map is identity. Even with rectangular or exponentially many succinct row descriptions, the witness-preserving row selectors are FP; no dense tabulation is asserted. Tensor powers use componentwise maps, preserve all p-power rank approximation profiles, and yield relative exact copy cost 1 in both directions. This is an actual source chart that preserves positive verifier arithmetic and witness recovery.

If a certified actual terminal negative G (R1427) is supplied and the disjunctive source key is B=G∨A, its legal branch encoding also admits FP maps between B witnesses and A witnesses: the A branch lifts every A witness; every B witness MUST select A because G is genuinely certified negative by the actual source. Then the same positive ideal/matrix transport works B↔A by explicit branch maps. It does not prove B negative merely from G negative: B's positive slot is exactly A's positive slot.

## 2. Prime-local invariant obstruction for the complementary negative slot

For the actual two-prime ROOT1447 target, A's negative certificate slot is

    J_W(A) = (36, {36−24 N_W(q,A,h) : admissible q,h in declared caps}).

Assume W correctness and independently total admissible compiler family as in ROOT1447. Then J_W=12 Z if some genuine negative prefix is certified, 36 Z otherwise. No claim complete coverage. To exclude neutral for all A, the necessarily correct complete negative-slot target would be

    J_*(A) = 12 Z if A UNSAT, 36 Z if A SAT.

In particular at R=Z_(3), J_* R=3 R if A UNSAT and 9 R if A SAT. But the known positive lattice I_A R=9 R in BOTH cases (2 is a unit). Even the transported I_P, or I_B for certified negative G and real disjunction B, is 9 R in both. The known negative G gives its own negative ideal 12 Z, which localizes to 3 R independently of A. Anchors and any A-independent constants likewise do not distinguish the status. This remains true for every tensor power per copy; e.g. (I_A)^N localizes to 3^{2N} R regardless of A.

**Obstruction.** Consider a proposed construction from these reduced integral lattices, fixed public input lattices, and fixed maps whose localizations are independent of the unknown verifier status. Allow finite sums, intersections, products of ideals, tensor products of modules, images and kernels of fixed integral maps, and ideal colons by finitely generated ideals (ordinary integral module and ideal operations), combined any finite number of times at each fixed input size. Each commutes with localization at 3 in these finitely generated modules over Z. For sums, kernels, images, finite intersections and finite tensor products this follows from exactness and tensor compatibility of localization; for colons use finitely many generators of the denominator ideal and intersect preimages under their multiplication maps. Therefore if all primitive inputs and maps have the same localized values in two cases, every output has the same localized value, by structural induction. In particular these operations on the reduced positive ideals alone, with fixed known-negative lattice input G, cannot produce J_*(A) or its required 3-adic profile. The same statement holds for any fixed finite sequence of local chart compositions and products satisfying the indicated invariance; taking tensor powers and dividing logs by N retains the invariant.

This is a precise limited obstruction: it concerns reduced lattices (actual Smith/gcd summary) and localization-compatible operations whose input maps do not encode additional status. It does NOT say the two original row tables have identical labeled 3-adic entries, nor does it forbid a construction inspecting their Boolean verifier circuits, computing an exact nonlocal global SNF, choosing maps depending on a new proof certificate, or applying a genuine proof-derived arithmetic relation between the primes. Those would go beyond the known lattice signatures. In fact 36/9 and18/9 are different mod3, so row labels retain positive witness information lost by the local *span*. One must not assert a stronger labeled-array indistinguishability. Computing the positive integer gcd of the entire succinct row family already decides SAT; no FP algorithm for arbitrary A under P≠NP follows from the existence of such gcd. ROOT1447's exact determinant global budget is true, but logically only constrains active slots to be disjoint, not complementary.

## 3. A genuine row-aware global complement transform — exact but requires universal negative verification

The above restriction points to an exact operation that could actually produce the complementary arithmetic value without any multiplicity or large scalar weights. For each canonical actual source transcript candidate Z put

    K_Z = (3^{1+P_A(Z)}) ⊂ Z.

Every K_Z is 3 Z or 9 Z; the correct complementary local ideal is

    K = ⋂_Z K_Z = 3^{1+b} Z,   b=1 iff some P_A(Z)=1.

Multiplying by 4 gives 4K=J_*(A), i.e. 12 Z or36 Z exactly. This is a finite intersection over the explicitly bounded padded transcript alphabet, hence commutes with localization (but depends on the entire labeled verifier row family, not just I_P). It gives an exact complementary prime-power slot, tensor powers scale all valuations, and there is no hidden witness multiplicity. It uses the actual R1436 source verifier P_A and genuine native witness transport. It is not yet ROOT1447's genuine negative certificate lattice J_W(A): its membership is universal, not generated by an actual short negative prefix.

Indeed, to exhibit K=9 Z (positive) one actual accepted transcript suffices; to show 3∈K (negative) one must show every P_A(Z)=0. An independent sound verifiable proof of that inclusion, complete with polynomial length for all A UNSAT, would give UNSAT∈NP by the genuine canonical retraction/section. A polynomial advice version gives coNP⊆NP/poly and the stated PH-collapse consequence. An FP exact calculation of K would decide SAT. The intersection is an elementary logical dual of existential-generated ideals: it consumes the exact negative information sought, with no gain from amplification unless an ordinary-source proof makes that information compactly verifiable.

Finite support certificate caution: an intersection over just a sample of valid *candidate indices* can always be too large to represent the full intersection. In the underlying assignment-index toy model a unique positive assignment outside the sample is realized by a raw conjunction of unit clauses, so all sampled per-row ideals equal3 Z while the true global intersection is9 Z. This is only a sample-oracle obstruction, not a lower bound against a procedure inspecting the actual raw syntax. Its role is to show why the positive-direction small generator lemma for integer lattice row spans does not have a symmetric universal **negative** certificate by taking a few actual rows. In the source transcript model Sec maps that unique assignment to its genuine actual full transcript, so the global intersection really changes for an actual source-defined relation, not a fabricated coefficient table. An EF-derived global identity (ROOT1439/ROOT1447 trace/lattice split) could in principle establish the universal membership, but no compact source-wide representation has been derived.

## 4. Exact Smith/lattice existence does not force a nonneutral source chart

Let S(A,a) and N(q,A,h) be the two explicit FP verifiers, assuming the true universal source-correctness law

    S(A,a) AND N(q,A,h) implies false.

In any ordinary classical theory that admits these formulas and elementary numerals, the following bounded-code gcd existence is just a finite logical case split. Define Good(d,w) to mean d=36 and w is the fixed anchor, or d=18 and w is a genuine positive witness, or d=12 and w is a genuine negative certificate. Define common-divisor test Div(d,r) to mean d divides the reduced actual row r, where r is either anchor36, 36−18 S or36−24 N (all tags/values legal). Then

    ∃(d,w) [Good(d,w) AND ∀r Div(d,r)].

Proof: if a genuine S witness exists, use d=18 and that witness; all N false by the law. Else if a genuine N witness exists, use d=12 and that witness; all S false. Else use d=36 and anchor, all rows baseline. The tiny arithmetic checks are on known constants and require no large matrices. In each case d is itself an actual row difference (up to normalization), so Good+universal divisibility certifies the exact ideal, not just some proper divisor. This proof is formal in ordinary classical logic over the stated law; whether the law is available in ordinary PV itself depends on the exact internal native/source compiler theorem, not shown here, and we do not silently import true universal statements into ordinary PV.

Moreover a direct two-proposal KPT-style FP learner on this very ∃∀ arithmetic assertion always works: propose d=36, w=anchor initially. If given a genuine violating row label, d(r)=18 or12. Propose that d and the supplied row's actual positive or negative witness. Source disjointness then implies all rows divisible and Good true, so there is no second genuine counterexample. No witness search occurs; the first hypothetical counterexample itself supplies the witness. If neutral is true, the very first proposal is already the correct complete answer and cannot be challenged. If neither certificate exists within bounds this conclusion remains true even if A is UNSAT. This is a correct arithmetic learning strategy even on the actual genuine verifier family, not a proof of total polynomial-time extraction of d without adversarial witnesses. For powers, use the same witness-derived base d and the known multiplicativity of the Smith determinant profile; again neutral is consistent. Thus a source proof of exact gcd existence, even with a short adaptive arithmetic learner and faithful witness rows, does not itself supply an active slot.

The precise missing lemma is not another arithmetic totality theorem. It is either a source-derived complete actual negative witness transport to arbitrary A (ROOT1447 neutral exclusion), or a polynomial-size sound certificate establishing full rowwise complementary membership in §3 from the alleged ordinary W proof without first certifying A negative. The former directly yields coNP⊆NP, the latter does too by the canonical genuine transcript equivalence. The local and logical obstructions above identify where the new arithmetic technique must contribute; they are not impossibility results for all nonrelativizing proof methods.

No Lean/native compiler changes. Finite checks test localized span equality, rowwise intersection and source-like Boolean witness transport/learning on explicit disjoint verifier arrays. They do not simulate a hypothetical winning W. No push/commit.

## 5. Actual coverage-defect quotient and exact power calibration

Soundness gives J_W(A)⊆J_*(A)=4K without assuming coverage. Let D(A)=J_*(A)/J_W(A). Then D=0 on positive inputs and on genuinely certified negatives; D≅Z/3Z exactly on genuinely negative but uncertified (neutral) inputs. Indeed if A positive both ideals are36 Z; if certified negative both12 Z; otherwise A negative gives 12 Z/36 Z. For products of N independent repeated copies, the quotient of **ideal products**

    D_N(A) = J_*(A)^N / J_W(A)^N

is zero in the covered cases and is isomorphic to Z/3^N Z in the defect case, by cancelling the common12^N factor. This is not the tensor power of the quotient module (which would remain Z/3); the distinction is important. Thus log |D_N|/N is precisely log3 for a genuinely uncovered negative and zero otherwise; at every other prime the quotient vanishes. This is an exact dimension-independent local/global arithmetic measure of actual coverage failure, not of witness multiplicity. The requested neutral-exclusion step can now be formulated as actual generating-map surjectivity J_W→J_*, equivalently saturation of the one possible missing 3-direction relative to the universal rowwise ideal. Proving that surjectivity from the original W source is exactly the missing implication, not a consequence of soundness, finite ring comparison, or the existence of the formal gcd learner. No quotient generator can be assumed to supply a genuine prefix: an element of J_* may owe its membership exclusively to absence of all full passing transcripts.
