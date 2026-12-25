# Cycle 1062: actual initialized conventional single-tape simulation

## Main endpoint

`PaperI.ConventionalInit.single_tape_simulation_exact : singleTapeSimulation`
closes the explicit physical simulation premise of Cycle 1058. It proves
the conventional PNP `inP` predicate for any language decided by a
legal, fixed native decision machine with polynomially bounded first
terminal row histories and correct accept/reject bit on *all* input words.
In particular `native_polySAT_in_PNP_P : NativePolySAT → inP nativeSATLanguage`.

The compiled machine is an actual finite deterministic one-tape PNP TM:
(1) original polynomial budgeting on fresh binary init tape;
(2) exact prelude gathering origin, raw word and unary budget marks;
(3) physical insertion of the twelve-symbol origin column;
(4) repeated physical replacement of raw bits and budget marks by the
appropriate twelve-symbol grid columns;
(5) physical reverse rewind to the first column;
(6) exact Cycle1060 fullMachine native simulation followed by terminal dispatch.
No pre-initialized work tapes or oracle steps are assumed. Every phase is
linked by the actual TM sequential composition theorem and whole tape equivalence.
The grid has H = |F|+(|F|+2)^d+1 available logical columns plus the origin column;
the relevant native history has t ≤ (|F|+2)^d and all tape sensor
and clamp conditions are those of the prior verified grid proof.
The physical time bound is the polynomial capacity machine time plus
initializerTime(n,b) + (n+2)^d*(48*(n+b+1)+12)+1 with b=(n+2)^d+1.
The PNP actual polynomial majorant is constructed, not hypothesized.

## New exact owner-checked declarations

- PaperIConventionalInitPrelude.lean: 4.
- PaperIConventionalInitHome.lean: 4.
- PaperIConventionalInitializer.lean: 2.
- PaperIConventionalSimulation.lean: 6.
- PaperIConventionalCorollaries.lean: 3.

Total 19. Prior checked sources unchanged. The previous InitPrelude and
InitHome .lean.draft copies are superseded. All exact #print axioms
are in the same-cycle audit file; no sorryAx or custom axiom.

## Conventional formulation scope

Corollaries now conclude conventional separation and two-sided original
fixed-degree L_j+ independence (d≥2), both full proper subpower theory and
bare proper union, conditional on the exact conventional PNP PneqNP
and *only* the still-unclosed actual sourceTransducer premise and the
frozen PNP original SAT NP-completeness proposition. The latter theorem
exists in original PNP sources but its large closure has not been
rebuilt/imported here. Cycle1058 already checked the semantic raw
translation on every input including malformed words and its linear length
bound. A physical polynomial-time implementation of that translation
is distinct, and not yet completed. No claim that conventional PneqNP
alone is a fully discharged Lean premise in this cycle.

The previous exact native conditional independence of the original
Theta -> OriginalLower implication, and conditional independence
of OriginalLower under native separation, are unaffected.

## Source transducer next step

Frozen PNP raw source tags 01/10 encode positive/negative literals followed
by 1^j 0 for zero-based j. The parser requires j≤seen, introducing name j
at j=seen. Actual native two-work-head first-occurrence guard scans a marked
prefix of length seen, with a separate true-origin marker at work B0.
A unary jump over the introduced-name prefix is physically rejected.
The native compiler may then consume the old grammar tags, emit raw CNF
tokens, and use a valid unsatisfiable fallback on malformed words.
The semantic translation originally reverses list order; a physical
forward translation needs its own checked SAT invariant. The local guard
does not itself implement full parsing/emission/closure.

## Additional frozen source guard (16 declarations)

PaperIConventionalSourceGuard.lean (10) and
PaperIConventionalSourceGuardFinish.lean (6) both passed pinned Lean.
The actual native controller on input substring 1^j 0 (including j=0)
at the first unary stroke, with matching already-prepared A/B work tapes,
rejects jumping names j>seen in seen+1 exact native transitions.
For j≤seen<T+1, it accepts in 2*j+2 exact transitions, updates seen to
seen+1 precisely when j=seen, rewinds to true origin, and leaves the input
at the next tag. Both controllers are the same two-live-state code,
and the two outcomes use actual terminal states. This is still only
the local guard primitive, not the complete source transducer.
Total Cycle1062 checked owner additions: 35 declarations in seven modules.
