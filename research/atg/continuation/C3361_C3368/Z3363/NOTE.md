# Z3363 — actual historical fixed-degree hard-pair checker

For each fixed exterior positive integer d, a legal original deterministic code A, original raw input F and represented positive assignment w, form the actual canonical timed reply:

* B=(raw length F+2)^d;
* first terminal time t from the historical boundedTime at B, default 0 on timeout;
* original traceWord A F t and clockWord (raw length+2) t d;
* actual final sign of the historical first-terminal records, and exactly the supplied assignment w.

At fixed exterior d, all this is polynomial time in the total input size, including the legal machine's explicit table when A varies. The cap B is physically polynomial; the first-terminal simulation iterates at most B, each configuration is a polynomial-sized finite tape rectangle, and original trace/clock serialization is polynomial in B, d, raw input length and explicit code size. There is no variable-exponent power-totality assumption. For t=0 there is no accepted original terminal receipt even if the time-zero trace is valid.

## Exact hard-pair equivalence

The supplied w avoids the hidden task of finding a SAT witness. On a genuine Val(F,w), any accepted historical Q(E,F,degreeWord d,w,z) must be positive: the negative branch explicitly checks that the very same challenge w is invalid. Original trace and packed-clock soundness extract the unique actual first terminal t≤B; canonical reconstruction returns the identical terminal and sign, with the actual packed trace and clock, using w as the assignment. This canonical reply therefore also passes original nativeQ. The converse (canonical accepted reply implies some accepted reply) is immediate.

Consequently the Boolean HardCheck (actual Val, cutoff≤raw input length, and rejection of the deterministic canonical reply) is equivalent to Val and cutoff and **every** original physical Q reply on that same positive challenge being rejected. This is a polynomial-time checked matrix for fixed d, not a general SAT/UNSAT decision checker. On arbitrary deterministic machines a wrong NO on a genuine positive challenge is also hard; for the fixed globally correct O used in the research plan that alternative does not occur in standard semantics.

## True universal open transfer

Fix the standard legal O and d. The implication

    Val(mark(F),w) && Q(E,mark(F),degreeWord(d),w,z)
      -> Q(E,mark(F),degreeWord(d),w,canonicalReply(F,w))

is a true universally quantified open identity between actual FP numerical functions (canonical bit-word encoding, guarded decoding on malformed inputs, the fixed cap simulation, and original checker). The definition of HardCheck is likewise true open. With the actual standard FP symbol realizations as in Z3355, both belong to U_FP; therefore the existential/forall Q alias follows in each such model by first-order logic, with no internal induction. This external formal-language interpretation and the subsequent Herbrand cofinal-selector equivalence are G3366's separate role. The result here does not infer ordinary independence from P≠NP alone, nor imply arbitrary machine positive witnesses are FP-computable: the genuine witness is supplied to the checker.

Native controls on literal historical packing: 48 checks, 22 timely YES, 4 timeout, 22 NO blocked by actual Val. Tampered positive assignments rejected. Test code uses physical trace and clock from original pinned G2004 Python check; the Lean endpoint instead uses original nativeQ including actual six-field packing. 

Timely3363 proves the direct iff between the actual original Q of the canonical supplied-witness reply and a genuinely positive first terminal within the bounded simulation. hardCheck_timely consequently identifies HardCheck with Val, cutoff, and failure of that genuine timely positive event. The first-terminal comparison uses old horizon padding (same actual state at every shared prefix) and exact published row and clock builder, not only simulation's standard intuitiveness.

Numeric3363 supplies the exact canonical numeric aliases: total replyNum (guarded actual mark parsing, malformed input maps to 0), qNum and hardNum use the literal old checker and physical canonical bit lists. The six-field reply is canonically marked, hence decoding its binary integer and reading bits recovers the exact reply, not a truncated version. The two explicit arithmetic-open endpoints numeric_Q_rebuild and numeric_Hard_noQ prove for actual standard natural-number input words that valid positive challenge plus accepted Q gives accepted numeric canonical reply, and HardNum implies every numeric Q is rejected. This is the concrete standard-open validity needed in true U_FP (names supplied by classical FP/Cobham completeness); their universal closures transfer by definition. Final 15 audited Lean outputs (8 FixedReply, 3 Timely, 4 Numeric), zero axiom-free, only standard foundational axioms, no sorryAx. Native controls exact exit zero.
