# Z3323 — actual raw prefix restriction and greedy SAT-witness transport

The fixed universal positive solver O needs trustworthy self-reduction from a candidate decision program, without trusting its returned sign on arbitrary bad candidates. Here is the actual historical unary-name raw restriction and correctness/size bounds, not a new SAT problem or ordinary independence result.

## Exact finite executable/compiler kernel

For historical marked raw F=encodeCNF(f), width w=formulaWidth(f), and prefix p of length r≤w, define unitsFrom(0,p) as the r singleton clauses [literal(i,p_i)], and rawQuery(F,p)=encodeCNF(f ++ unitsFrom(0,p)). The malformed or overlong-prefix case outputs the fixed empty-clause formula. Direct implementation removes the original marker, writes the units, then replaces the marker. A unary-name unit at zero-based i costs exactly 3(i+1)+12 bits. Original formula unchanged, including clauses and names; not substitution that could lose a highest-name variable or alter the assignment width. Legal restriction has exactly the original width (even skipped variable names). Therefore for every assignment body a of arbitrary length:

    Val(rawQuery(F,p), a++[1]) iff Val(F,a++[1]) and a[0:r]=p.

The same actual historical parser is used on both sides. Guard r≤w is explicit. For n=|F| including marker, w+1≤n, hence

    |rawQuery(F,p)| ≤ n+n(3n+12);
    |rawQuery(F,p)|+2 ≤ (n+2)^3.

For arbitrary malformed F or out-of-range p the fixed reject has length 7, and the unconditional budget n+n(3n+12)+7 also checked. The direct parser, unit emitter and marker replacement are ordinary deterministic polynomial-time algorithms (uniform fixed polynomial, no degree or candidate-dependent compiler); bit-level serialization into the complete native O transition table is not built here.

On actual satisfiable F, for each i=0,...,w−1 invoke candidate D on rawQuery(F,p++[0]); choose 0 if YES, otherwise 1. The witness-preserving invariant is existential, not a simultaneous list of witnesses. Correct candidate replies preserve existence by splitting on the next actual bit. After w steps the marked assignment is itself Val accepted. Lean greedy_correct and greedy_marked use actual RawParser.verify and actual encoded restricted formula. Incorrect candidate replies are harmless to soundness ONLY because O independently Val-checks the final assignment and abandons unfinished trials. At most n−1 calls, on length base ≤(n+2)^3, so a correct internally degree-d decider needs cap ≤(n+2)^(3d) per query. Scheduling, interpreter overhead and exhaustive fall-back separately ROOT/L/A.

## Arbitrary PA models

PAPrefix3323 builds a literal arithmetic invariant with the actual historical rawCheckD (not an abstract validity predicate) and actual PA model bit relation. There exists a genuine marked valid assignment agreeing with the final candidate word on its first i bits. If each bit is 1 iff no genuine zero-child exists, the current prefix can extend: if zero-child exists use it, otherwise every prior witness has next bit 1. Expanded PA induction on the literal invariant handles internal nonstandard widths. At completed width actual marker and exact payload uniqueness recover genuine original rawCheckD judgment for candidate itself, given explicit common assignment-width premise.

Important boundary: ZeroChild3323 is the semantic all-model zero-child predicate on actual rawCheckD, not itself a raw query word. The finite PaperII serializer is exact in standard words; a full arbitrary-model proof identifying the physical emitted marked word via GlobalRawGrammar/GlobalRawVerifier and its old clause owners plus the new unit-clause owners is still required. Not building actual native O or hardcoded degree clock. All-model induction theorem conditional on actual bit choices implementing the zero-child test; final endpoint also needs correct candidate width and common width for actual original Val. Latter follows mathematically from historical max-name grammar but is explicit premise. No unjustified transfer of standard finite truth to bare PA. Over true universal FP expansion, once conventional query, prefix and checker functions are named, the open Val transport identities and bound are true universal equations; actual named identity transport and weak-theory induction require their own work.

No BRCP, PaidEscape, ordinary unary-hull D. Concerns one fixed ordinary total solver O (ROOT3319), not its nonproof.

## Verification

Prefix3323: 17 principal checks, actual historical PaperII imports, ordinary Lean axioms only. Native controls archived native_wrapper1130 raw parser/Val through packed_q. 444 prefix queries, 2547 exact Val comparisons, 46 validated greedy positives, 71 malformed or overlong rejections. Native raw bodies unmarked in Python as prescribed by archive; Lean raw includes one end marker. Empty CNF, empty clause, repeated/both-sign/skipped names and width-zero included. No native full O compiler run.

Replay from checkout root: bash research/atg/continuation/C3321_C3328/Z3323/replay.sh.

PAPrefix3323: five additional principal checks passed, including literal prefix invariant exactness, one-step preservation, bounded invariant exactness, arbitrary PA model induction, and actual marked Val endpoint. Total 22 clean checks, zero axiom-free, no sorryAx.
