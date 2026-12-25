# Cycle1033 — literal whole grammar parser and arbitrary CYK recurrence

Five new modules compiled under the existing pinned Lean 4.26.0 and
Mathlib v4.26.0 official toolchain, all exit 0. Audit
GRAMMAR_WHOLE_AXIOMS.txt contains all 33 theorem lines, foundation-only
or axiom-free; no sorryAx or custom axioms.

## Checked coverage

- GrammarListCheck (4 theorems): exact arbitrary actual decoded grammar
  header and all certified rule records, not merely code J. Converse of
  unary readHeader, exact row count and size, decodeRows_iff and
  decodeGrammar_certificate account for the final true marker and optional
  epsilon/start-symbol restriction.
- GrammarArbitraryCYK (2): literal old-language complete CYK checker for
  arbitrary ordinary finite grammar rule relation arrays T (terminal) and B
  (binary), standard equivalence to actual semantic Check whenever
  RuleRelation q rs T B. Both valid and invalid entry bits checked.
- GrammarPackedFields (5): literal field-prefix constraints can share
  a single polynomial-sized array keyed by physical substring offset,
  prefix position, and prefix numerical value. Packed array construction
  allows all valid in-range fields simultaneously, with actual length
  at most pair(pair(|G|,w),q)+1. Proof of exact numeric decoding from any
  supplied valid packed array and complete canonical witness construction.
- GrammarWholeFormula (4): capture-avoiding substitution of literal
  field formulas, literal marked header checks, every physical row's
  binary or terminal tag and prescribed unused bits, all names in range,
  epsilon/no-start-RHS restriction. Single bounded grammarMatrix over
  q,w,m,e and raw grammar G, shared D; exact standard semantics checked.
- GrammarPhysicalRows (18): exact physical row offsets/slices, record
  decoder soundness and completeness, arbitrary row-list extraction,
  header marker decomposition, whole parser soundness and completeness.
  In particular fullGrammarMatrix adds the real exact width certificate W
  to grammarMatrix. The literal complete bounded body at numeric
  q,w,m,e,z and string D,G,W has:
  * fullGrammarMatrix_sound: any supplied witness yields successful
    actual decodeGrammar G = some (q, decide(e=1), rs).
  * fullGrammarMatrix_complete: for any actual successful decoding
    with e≤1, actual canonical shared arrays D,W and numbers w,m,z
    satisfy the literal full grammar formula, with explicit length
    bounds D ≤ pair(pair(|G|,w),q)+1 and W ≤ (w+1)(2q+1).

## Remaining exact manuscript step

The field width, physical header and all arbitrary records are now literally
validated, not merely their abstract semantics. The arbitrary literal
CYK formula separately uses T,B rule relations. Need a bounded conjunction
asserting exactly that T,B are the rule-existence projection of the
checked physical rows (name values read from the final shared D prefix
bits), and its exact semantic proof, plus actual retained quotient
witnesses at the G_J specialization. Then assemble literal closed
N_total/N_fail and use standard lower + cut countermodel + actual
TV0 proof soundness. Positive parse trees and genuine FP cykMember
term semantics remain separate. No claim of full manuscript
independence or PV1 lifting in this cycle.

Reproduce after prior GrammarRecordCheck chain by pinned PATH, LEAN_PATH=BUILD
from the separate Mathlib checkout:

    for m in GrammarListCheck GrammarArbitraryCYK GrammarPackedFields GrammarWholeFormula GrammarPhysicalRows; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done

a2e57a09aacb4269966580f4a7b05c8dd97ad6b677b4fc48ae6536e4b8491750  research/atg/formalization/GrammarListCheck.lean
2a62a07926dd24cda7514b3df03fbca3d137d294678cd360404f25f9583a13f2  research/atg/formalization/GrammarArbitraryCYK.lean
36de469cde70b943419f0b12f1ea177531f99fce24997d1547d3c7d94736321f  research/atg/formalization/GrammarPackedFields.lean
d779361a9d93b879c18271f54d4dc9a4dc262894e168ff9065735b9e6afdb311  research/atg/formalization/GrammarWholeFormula.lean
70ce071f6c8ccdc7d28afa6b148c58d0f4521a0346889be5d0660d4846947919  research/atg/formalization/GrammarPhysicalRows.lean
