# L1297 — Causal affine-rank certificates for exact delayed-witness normalization

**Status:** A sufficient proof-local normalization criterion for the actual repeated-key failure, using the unmodified old Q and no materialization of the delayed physical record. This is not a claimed normalization theorem for arbitrary PV proofs. Both a general directed feedback-bit criterion and a stronger conditional-affine block criterion are given, including an exact branching bound depending on the free bits along one genuine delayed witness, not on the largest nullity on spurious branches. This directly ties algebraic rank to the amount of causal witness information that must be recovered.

## L1297.1 — Source proof target

Fix any finite Herbrand learner from a hypothetical ordinary PV1 proof of the old negative. Use the exact same-code self-machine, genuine first-terminal records, original unary degree u and old literal clock of L1233/ROOT1264/L1265. Let s be the genuine causal input available at the first occurrence of one raw legal marked key F(s). Let U(s,Z) be the open condition on a proposed later tuple Z (including whatever actual history records are needed by the source term) identifying a failed Q at an exact repeat of F(s), whose first occurrence returned genuine NO. For the actual failure, all old checker conditions other than exclusion of the supplied candidate were true, so the actual later candidate V(s,Z) satisfies Val(F(s),V(s,Z)). This conclusion uses the actual old Boolean skeleton, not any added stored-witness guard.

We seek a fixed family of ordinary PV1 derivations, one per fixed proof position, of implications of the following shape:

    B(s,Z) -> [Val(F(s),W(s,Z)) and C(s,W(s,Z))].

Here B is a source antecedent known to hold on the actual late failed Q; it can contain the full late physical record, and need not be decidable at the earlier stage. W can be the actual delayed candidate V or another genuinely valid candidate obtained by an FP term in the fully explicit s,Z. C must be a compressed relation in **only** prior causal s and candidate witness bits (plus auxiliary bits of size polynomial in s, if supplied via W); its coefficients, structure and bounds must be deterministically generated from s alone. No prior provability of B, existential continuation, SAT or antecedent guard is required.

Precisely, take an open PV antecedent covering actual late failures and verify the source implication by ordinary PV substitution/local proof. It is sufficient to have one such implication on each retained late-failure position, and all its coefficient generators and program descriptions must be fixed before specializing the new self-machine. Proving the implication by invoking a late trace computation to *construct* the coefficients is not allowed. One may include a canonical encoding map depositing auxiliary bits, with a causal FP projection recovering a genuine original marked assignment from the compressed candidate. Verifier validity must apply to this exact raw key, not to an equisatisfiable circuit with no witnessed projection.

In contrast with L1289.1, C need not imply the existence of any satisfying witness in PV, and B need not be expressible as an open guard on s. Indeed the source implication could be vacuous for most s. The algorithm only has to recover a genuine witness on s for which the actual delayed failed Q exists. The next two theorems give concrete forms of C for which this is enough.

## L1297.2 — Causal feedback bits: exact candidate normalization

Let C(s,y) impose Boolean bit equations y_v = f_v(s, y_{N(v)}) for a causally known directed dependency graph, with y encoding a candidate witness (and optional auxiliary bits). All equations and their evaluation on supplied bits are FP in |s|. Assume a causally generated vertex set H(s) such that deleting H leaves a DAG. No uniqueness of the actual SAT witness is assumed. Let b=|H(s)|.

Enumerate the 2^b assignments of H. On each, topologically evaluate the remaining equations (direction v depends on its incoming N(v)); equations at vertices in H can also be checked, but this may be omitted safely if each completed candidate is projected and verified by the literal raw Val. For every solution of C, one enumerated assignment is its own restriction to H, and induction over the topological order recovers precisely all its other bits. Thus the list contains every C solution. It returns a verifying candidate whenever C has a solution that projects to one, with runtime 2^b poly(|s|). O(log |s|) causally bounded feedback gives FP; fixed polylog feedback gives QP. This includes a full polynomial number of bit-dependent equations and arbitrary cyclic interactions through the small feedback set, not merely independent bit certificates.

For a source proof of the implication in L1297.1, its actual late W(s,Z) thus guarantees successful verification at the earlier stage s. The delayed record itself is not required as input. No false witness is accepted even if the source antecedent is false or the equations are inconsistent.

The following affine refinement can handle components whose ordinary dependency feedback number is as large as the entire witness, so the graph-only width criterion is not essential.

## L1297.3 — Conditional affine blocks; variable rank and one-path nullity suffice

Fix unary causal encoding s of length N (use explicit s, not a shorthand for a huge future record). The compressed candidate y is divided into q(N) blocks y_1,...,y_q, with total number of bits and q bounded by a fixed polynomial in N, and a deterministic FP causal layout. For each block j there is a fixed FP generator which, given s and preceding blocks h=(y_1,...,y_{j-1}), constructs a matrix A_j(s,h) and vector b_j(s,h) over F2 of dimensions polynomial in N. The relation is

    C(s,y) := AND_j [ A_j(s,y_{<j}) y_j = b_j(s,y_{<j}) ].

Coefficients can depend arbitrarily on preceding blocks, including nonlinear FP transformations; the affine restriction is only within the current block. A block can have arbitrarily dense dependency cycles and arbitrarily many variables. Assume a causal FP verifier for projecting y to legal original raw witness, with actual Val check. Empty blocks and inconsistent linear systems are allowed.

For a complete consistent path y, define its cumulative free-bit budget

    L(s,y) := sum_j (dim(y_j) - rank A_j(s,y_{<j})).

For bound B(N) that is computable at the earlier budget (it can be fixed O(log N) or polylog N), the following deterministic algorithm finds a genuine verified witness whenever there exists *one* C solution y projecting to a verified witness with L(s,y) <= B(N). It does not need every consistent solution to have small nullity.

Start from empty prefix, spent budget 0. At each node, compute A_j,b_j using current prefix. Gaussian elimination either shows inconsistency, or computes particular solution and basis of solution space of dimension t. If inconsistent or spent+t>B(N), prune. Otherwise enumerate all 2^t affine solutions, creating children with increased spent budget. At complete candidates project and verify, returning first actual Val success or a fixed dummy if none.

**Proof of recovery.** Induct over the particular low-budget valid y. Its preceding prefix is generated by hypothesis; consistency holds with y_j as a solution. Its t is exactly the nullity at that prefix, so cumulative spent+t<=L(s,y)<=B. The algorithm does not prune this branch and enumerates y_j. Ultimately it generates the whole y and genuine verification succeeds. No dependence on its provenance or how long a source term took to produce it.

**Proof of runtime.** Assign a prefix of spent budget c weight 2^{-c}. A node with t free bits has 2^t children of weight 2^{-(c+t)}, preserving total weight; a pruned node has zero children. Root weight is 1. Consequently total weight per level is at most 1. Each generated node has c<=B and weight at least 2^{-B}, hence at most 2^B nodes per level. There are q+1 levels, so at most (q+1)2^B processed nodes. Each node invokes Gaussian elimination, affine basis generation and projections costing poly(N) per node or child. Thus total time <=2^B poly(N). This remains valid if many spurious branches encounter huge nullity: their affine solutions are never enumerated when budget exceeded. For B=O(log N) the algorithm is FP; B=polylog N gives QP, included in fixed-level T_iter. For B=0 it is just deterministic elimination of full-column-rank blocks, however densely coupled within a block. The number of bits output and all coefficient work are charged; no full future tableau is presumed small.

More generally each block may be over a fixed finite field q0, with actual invalid binary encodings projected/filtered; replace 2^t by q0^t, weight q0^{-c}, and time q0^B poly(N). F2 avoids having to convert witness bits or verify a field-to-Boolean encoding. This is the algebraic witness-information profile in the exact prior causal data, as opposed to ATG rank on an unrelated SAT encoding.

A fixed PV source proof may certify both the equations and the claimed actual-path rank bound, provided all ranks are defined by feasible standard matrix-elimination symbols or explicit certificates. It could instead provide only the equations while a separate mathematical audit gives a low-budget bound on actual W; the resource proof above still applies externally. An ordinary PV proof of uniqueness of satisfying assignment alone does NOT give these equations, rank bounds or coefficient generation.

## L1297.4 — Apply to literal old Q and ordinary PV proof extraction

Suppose every hypothetical ordinary-PV winning proof admits L1297.1 source implications for all possible actual late-failure positions of an actual self-machine, with either L1297.2 FP-size feedback, or L1297.3 O(log N) cumulative nullity. Then no such proof exists. Indeed fix the finite programs and derivations before selecting code. In the L1233 canonical recursive-prefix self-machine, at first occurrence of each raw key, run all the fixed certified candidate-recovery algorithms on the actual prior s and test their outputs. All costs are uniformly FP in actual first-prefix lengths, and original exact native record construction and old-clock bound remain polynomial in unary d (fixed number of rounds). If a later actual repeated same-key failure occurs, its covered source antecedent is true; the equation theorem and valid projection ensure that some earlier candidate check succeeded, so the machine returned YES on that exact raw key. Its later actual repeated record is identical, contradiction. The construction neither alters original Q nor post-hoc changes an earlier NO.

A QP version can instead be inserted as a T_iter finder into ROOT1256/L1265 stage schedule. For that application, causal s is computed on padded unary m_i by actual prefix replay (including earlier masks and fresh legal raw key), and has size poly(m_i). If on infinitely many relevant late-bad degrees a fixed certificate yields low polylog cumulative nullity at actual witness, the deterministic recovery succeeds infinitely often. The finder is fixed QP on ordinary unary m_i, hence its short wrapper fits earlier stage cutoff T_i for sufficiently large d. The verified-success mask, not the unknown late-bad subset or candidate source antecedent, is used for thinning. Finite late-bad sets are trimmed just as in L1265. Consequently if these source equations cover each infinite late-bad key family, they replace HALF-GAP for that finite proof, without assuming an arbitrary SAT search upper bound. No claim arbitrary PV proofs admit such properties.

The criterion is genuinely proof-local. It can be checked when a proof's delayed candidate comes with identities in its output bits, where only prior s controls coefficient generation. A proof may have no efficiently decidable causal positive guard, and its actual delayed output algorithm may run for a polynomial in a huge future record; neither fact prevents these identities supplying the earlier witness. Conversely no amount of proof complexity of B(s,Z) alone gives C in this form. A certificate that uses future physical data in coefficients, or auxiliary vector y of length polynomial in the future record rather than s, is not usable. Equations must hold on a genuine valid delayed witness, not just on a mutually inconsistent alternate pair of guesses.

## L1297.5 — Why the proof-sensitive restriction is necessary

L1289.2 constructs a fixed brute-force legal native machine M, always genuine NO, that stores a satisfying assignment when one exists. The unmodified old-Q, same-record implication

    Q(M,u(F),F,w0,z) and not Q(M,u(F),F,Out(z),z)
         -> Val(F,Out(z))

has an ordinary PV propositional proof by expanding the original checker Boolean skeleton. Its antecedent has an actual genuine z exactly on satisfiable marked raw F. The earlier causal data s=(F,M,u(F),w0) has size polynomial in |F|, but z can be exponentially long. If a generic ordinary-PV local-proof normalization could supply causal equations plus O(log |s|) feedback or cumulative nullity for the valid candidates of that implication, independent of z, the algorithm above would recover a genuine witness for every satisfiable F, and verification would decide raw SAT in FP. Under P≠NP such a generic transformation is impossible. A polylog bound would similarly imply SAT in QP (not ruled out by P≠NP alone).

This local barrier again uses the exact original old Q, not the altered stored-witness guard Q*. It does not rule out identifying special equation certificates in the actual global winning negation proof on the special self-machine; M is not that machine. It explains why a proof-sensitive source certificate is indispensable. The unresolved step is deriving such a certificate from a particular global hypothetical proof rather than postulating it. No new unconditional independence claim.

## Validation
Fresh Python controls compare exact Gaussian-elimination enumeration with exhaustive enumeration for 250 seeded random prefix-dependent affine block systems, including inconsistent, zero-row and rank-deficient blocks. For every tested budget, they verify equality of all low-budget complete paths as well as the exact per-level integer weight bound. See affine_controls.py and controls.log. These finite controls are not native Lean/PV verification, proof-source extraction, or evidence an arbitrary actual winning proof satisfies the coefficient condition.
