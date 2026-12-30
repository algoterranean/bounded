# L2677 — actual full-candidate proof checking, natural codes, and scope

## What is checked

The L2669 candidate syntax includes all six literal PA axioms, full formula induction, propositional rules, unrestricted theorem generalization, capture-avoiding quantified instantiation and equality substitution. This cycle adds a deterministic untyped proof checker, not an oracle. Each proof line is a natural rule tag plus a list of natural operands, either prior reverse-order line indices or the actual historical Gödel number of a formula/term. The code decoder is the historical `decodeDF/decodeTerm`, and schema instantiation uses exactly `instAny`, `inductionSentence`, and `liftFormula` from L2669. Wrong tags, lengths, invalid operands, unavailable line references and mismatched modus ponens premises return none.

* `ProofCode2677`: checkLine_sound, runLines_sound, checkProof_sound.
* `ProofComplete2677`: run_append, complete_proof, checkProof_iff. Every actual candidate PAProof serializes to an accepted line list, with exact final formula.
* `NumericChecker2677`: codeStep operates on natural numbers only, including reconstruction of exact prior formulas; runNumeric agrees with typed runLines; numericProof_iff proves existence of one accepted natural proof code iff Nonempty PAProof f. The actual encoding uses Mathlib's Encodable (List (Nat × List Nat)). Kernel-level PR closure for the aggregate: if exact codeStep is primitive recursive, then numericAdvance, runNumeric, finalCheck and checkNumeric are PR. The final natural-number decoder/closure is routine standard PR but the `numericProof_PR` wrapper is not a kernel endpoint in this cycle.
* `PairPR2677`: historical squared-displacement pairing, actual intSqrt and partial unpair primitive recursive, with Mathlib.Primrec proofs.
* `SubstitutionDepth2677`: discharges exact under-binder transformations of the actual instantiation, shift and successor maps. underN_below and underN_at prove that after d binders, bound indices <d are unchanged and index d+j maps to lift^d of original map j. Specialized:
    * instantiated term map: i<d then var(i); i=d then lift^d(t); i>d then var(i−1).
    * induction successor map: i=d then succ(var(d)); otherwise var(i).
    * lift map: i<d then var(i); otherwise var(i+1).
  These are statements about exact historical capture-avoiding `substF`, not replacement by a syntactic proxy.

## External primitive-recursion argument for the local checker (not claimed as a kernel proof)

For all raw numbers n, historical term and formula validation/decoding use fixed mod-5 tags and PR partial unpair. Every recursive child has smaller raw code, by actual `unpair_lt` and division by five. Thus one can construct a primitive-recursive stack traversal of depth at most n+1; for arbitrary malformed numbers default to invalid, never need unbounded search. Alternatively use Mathlib.nat_omega_rec on call graph with input code as measure. Build a table bottom-up of validated canonical term or formula codes, and carry a Boolean validity flag. Codes of parent formulas and terms are fixed multiplication/addition and pair; no unbounded minimization. Exact decodeDF and decodeTerm are inverses on valid codes (old replay), and malformed tags can be rejected by the same deterministic parsing.

For actual capture-avoiding substitution, recursively traverse the original code with parameters mode (instantiate, induction, shift), depth d and term code t. At any binder increase d; term constructors recurse with the same d; formula binary constructors recurse on both children. The call graph measure is the original code n (NOT the output code), so varying depth and term parameters do not break PR recursion. The initial formula input bounds d≤n. For instantiated variables at d, lift the original term's variables by d by a separate smaller-code recursion on the original term. This is equivalent to lift^d; no need to expand an arbitrary functional substitution environment. The checked SubstitutionDepth formulas supply the exact variable case. Use primitive-recursive tuple and list encodings; checked PairPR supplies pair/unpair. All other one-instruction operations are fixed finite Boolean branches, membership in a fixed six-element list, list indexing and equality of faithful natural formula codes. Therefore the actual local checker is PR by standard closure under course-of-values/primitive recursion. Remaining **Lean** obligation: implement these direct numeric local functions (validity and substitution), prove code-level commuting squares on all valid/malformed codes and obtain `Primrec₂ codeStep`; this is not yet discharged by the source. The above is a constructive paper proof roadmap, not an arbitrary assumption that the desired graph is PR.

The full list fold and natural decoding can then be represented by a literal Σ1 arithmetic computation graph via beta-coded finite histories and the standard representability theorem. However no such **actual full candidate graph**, internal PA totality/proof of correctness, HBL derivability or completeness w.r.t. standard textbook PA is produced here. In particular the external consistency of ordinary finite checked proofs is not a PA-internal proof of Con(PA). Gödel II cannot be cited for something whose full PA proof correspondence and derivability are not yet justified.

## Relevance to PA vs conventional P=NP

The old fragment's inadequate consistency predicate is now replaced with an actual deterministic coded proof checker for the much stronger candidate (all literal PA axioms including induction). This is necessary for an honest proposed separator, but does not establish `¬D → Con(PA)`. No positive PA model or independence breakthrough. Need independently credible proof-sensitive reduction from historical ordinary SAT D to actual full arithmetic proof search, plus genuine PA theorem of the reduction, not merely standard interpretation.

C2669 prospective anchor is copied to UnsatAnchor2677 for independent current replay; no result from it enters the proof-checking chain.

## Replay

From bounded-repro, Lean 4.26.0, historical archive at ../recovered-cache/unpacked/seven-2417/olean, previous verified Narrow2645 and FullPAKernel2669. Mathlib official pinned dependencies in .replication/mathlib4/.lake build/lib/lean paths. The new module order is PairPR2677 (also possible directly against historical object archive), ProofCode2677, ProofComplete2677, NumericChecker2677, SubstitutionDepth2677, CodeConsistency2677. See final logs below and manifest. No repo push.

Final verified count: **21 endpoint audits**, 5 modules (3+3+7+3+5). All final proofcode, complete, numeric, pairpr and depth audit lines contain only ordinary Lean axioms, no sorryAx. CodeConsistency2677 and UnsatAnchor2677 remain prospective / not counted at seal. Earlier failed attempts retained separately; do not interpret earlier sorryAx as checked. The prospective anchor copy is not necessary for reproduction.
