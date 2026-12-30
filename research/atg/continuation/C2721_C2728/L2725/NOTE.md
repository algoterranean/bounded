# L2725 — Nonstandard numeral construction and literal proof synthesis

**Scope.** Direct PA proof-theoretic route, no BRCP assumptions. No new independence theorem, no HBL3 claim. All checks use the actual historical PA Gödel coding and literal arbitrary-model PA induction. NewProvTrace is a new arithmetic predicate, deliberately extending the L2717 leaf relation; its standard agreement with the corrected classical Hilbert checker is proved independently. No claim of arbitrary nonstandard agreement with the old PR-choice graph.

## Main advance

1. Numeral2725: actual historical code recurrence code(0)=1, code(S t)=5 code(t)+2 is a literal Sigma1 β history. Existence and uniqueness of code for every value in an arbitrary PA carrier, and the exact arbitrary-carrier successor law, follow from literal induction and the existing CRT β singleton/append theorem. numeralRel_standard proves exact agreement with gnumTerm (PATerm.numeral n) on ordinary N. Nonstandard numeral code here means internal arithmetical code, never an externally infinite Lean syntax tree.
2. ArithLeaves2725: direct literal Sigma1 guarded arithmetic leaf relation accepts reflexivity, all six Peano axiom instances, and the reverse successor-nonzero inequality at arbitrary internal numeral codes. All guards require the code to come from the actual internal numeral recurrence. The leaf relation is expressed by polynomial historical Gödel constructors and a finite disjunction. Each standard accepted additional leaf is a theorem of the existing corrected HilbertPA (two-argument Peano instances use actual capture-avoiding quantifier elimination; reverse nonzero uses actual equality substitution, local discharge and contraposition).
3. NewTrace2725, NewConcat2725, NewClosure2725: new literal relational proof predicate admits old leaves or these additional direct guarded leaves. Actual arbitrary-model nonstandard concatenation, MP, generalization, contraposition and semantic HBL2 continue to hold. No assumption equating chosen PR functions internally.
4. NewStandard2725: old proof traces embed; reverse induction on actual standard trace reconstructs valid actual corrected proof at each coordinate, including each new leaf. Hence the new predicate is *exactly* standard-equivalent to accepted numeric corrected checker and actual HilbertPA.
5. DirectProv2725: constructs actual internal one-line β proofs of all eight accepted arithmetic instances; includes literal uniform reflexivity truth-to-proof theorem over arbitrary internal numeral values, not only standard numerals.
6. Distinct2725: uses literal PA induction over arbitrary carrier values to construct an internal proof of disequality when one numeral value exceeds another. The zero case uses guarded Peano nonzero leaf; successor case uses actual direct successor injectivity, genuine internal contraposition and genuine internal MP. This is not a standard sigma1 upward transfer. Both numeral values and the produced proof codes can be nonstandard.

7. FullEq2725: also handles reverse disequality using the reverse successor-zero leaf. Literal all-model `internal_equality_semantic` constructs an actual internal proof of equality for equal arbitrary-carrier values and of negated equality for distinct values, for *both* orientations. This is complete atomic equality truth-to-proof for internal numerals. Both proof constructions use actual nonstandard numerical induction and exact β traces.

## Why this matters / what is still missing

This directly removes the previous obstacle for a *specific arithmetic formula family*: chosen PR graph totality was insufficient to synthesize a newly instantiated nonstandard Hilbert theorem. Now actual semantic uniform provability of atomic numeral equality and disequality in both orientations is achieved using literal schema guards, genuine arithmetic operations and literal induction.

For HBL3, still need (i) general closed term arithmetic evaluation (add/mul code induction plus congruence, transitivity and actual term/formula-code validity guards), (ii) compositional bounded truth-to-proof for all boolean connectives and bounded quantifiers (including internal finite enumeration of arbitrarily long bounded universals), (iii) existential witness introduction with arbitrary nonstandard numeral substitution in the actual fixed ProvTrace syntax, and (iv) precise proof-theoretic textbook correspondence as distinguished from standard semantic equivalence. The present result does **not** establish these or prove ¬D→Con(PA) or PA independence. It is a concrete lower-level advance in the direct proof-sensitive route.

Replay from bounded-repro:

    research/atg/continuation/C2721_C2728/L2725/replay.sh Numeral2725 ArithLeaves2725 NewTrace2725 NewConcat2725 NewClosure2725 NewStandard2725 DirectProv2725 Distinct2725 FullEq2725

Prior verified L2717 and earlier native dependencies are required (see replay path). Kernel logs and hashes in this directory; OLean archive is only a cache, not the research record.
