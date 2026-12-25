# Paper I POW2: actual literal grammar and complete CYK certificate

Pinned Lean 4.26.0/Mathlib. GrammarRecords.lean (22 theorems), GrammarCut.lean
(9), GrammarCYK.lean (11). All compiled, full axiom outputs recorded;
foundational dependencies only, minor simp lint warnings, no custom axioms.

G_J has variables S=0, A_i=i+1, ordinary rule list count 2J+1, exact
terminal/binary rule membership. Actual ordinary derivation trees on
full words yield exactly replicate(2^k,false) for k≤J. MSB bit fields at
width log2(q)+1; tag, three fields with unused fields zero, terminal bit,
unary q header+delimiter+epsilon flag, flattened records and final marker.
Actual decodeRule and decodeGrammar parse this convention. Verified
whole G_J encode/decode with exact listed rules and exact code length.

Choose J_i=(i+2)^2. The genuine literal grammar quotient is canonical
and retained in the actual polynomial cut via explicit polynomial bound.
grammar_recognition verifies actual decoded-rule membership of marked input
iff standard truncated numeric powers and zero data predicate.
actual_code_horizon proves literal P2Raw truth in canonicalCut iff
ultrafilter-large coordinate genuine recognition by those literal codes.

Complete CYK: prove standard proper child splits and actual polynomial-size
canonical Boolean table at nested CN pair address a,i,j. Every in-range
entry iff actual ordinary derivation of span. Full standard local OR
recurrence is verified with exact listed binary/terminal rules. Constructor
uses classical finite truth tests, not a claimed executable FP checker;
the record is a genuine complete array, not an accepting-only witness.
Actual quotient of full tables for every represented input length is
retained, including NO instances. Coordinate complete local checks and
P2Raw/root agreement proved; empty input false by positive length.

Remaining exact flagship: translate record/header/field/layout and full
CYK checks into old-language bounded syntax and prove correspondence,
transfer using actual bounded Los/initiality. Prove uniqueness if required
for arbitrary supplied N_fail arrays, full serialized tree checker for
N_tree, and standard general non-context-freeness via genuine pumping
theorem/translation. Current model proves coordinate semantic language
and full recurrence, not yet exact four full proof-calculus lower sentences.
No manuscript POW2 independence completion or single-sorted PV1 claim.

Compile core GrammarRecords.lean; GrammarCut and GrammarCYK through pinned
Mathlib lake env with GrammarRecords, PowerGrammarHorizon, GrammarCut and
previous TV0 dependency oleans on isolated LEAN_PATH.
