# Cycle1031: literal bounded CYK matrix for the exact doubling grammar

Pinned Lean 4.26.0 + official Mathlib v4.26.0, clean restored dependency build.
Source GrammarBounded.lean SHA-256: f00f4f9964127c5962c2eb09ebfab95a2c6685c5804a593d2cf8c3c0ae90a594. Final command exit 0,
9 theorem axiom audit, foundation axioms only (propext, Classical.choice,
Quot.sound); no sorry, custom axioms, or admitted declarations. Minor simp lint
recorded in GRAMMAR_BOUNDED_AXIOMS.txt.

## Checked theorems and boundaries

* matrix is a literal old-language ATG.TwoSorted.Formula with only bounded
  number quantifiers, old +/×/≤/=/length/bit operations, and free parameters
  J,n,C,F. It checks every in-range nonempty CYK span; terminal branches
  require zero input bit and start or A0; binary branches test exactly the
  indexed doubling grammar rule membership, b>0,b≤J with parent S or A_(b).
  Both children use b, proper split, and pair-polynomial positions.
* singleton_false_iff, matrix_standard: exact equivalence to the full
  standard complete CYK recurrence Check (J+1) n (gRules J) F C for n≤|F|.
* Check.unique: arbitrary supplied valid C,D have equal all in-range bits.
  A proper-span strong induction checks both directions, not just positive
  certificates. supplied_root links any valid complete supplied array to
  genuine ordinary finite Derive of the full data word.
* formula_cut_coordinates: general actual bounded-formula Łoś transfer for
  indexed parameter J=[(i+2)^2], arbitrary actual represented n,F,C.
  matrix_cut_exists supplies an actual retained complete check array for
  every represented input whose data length fits, using earlier certified
  polynomial table bound (complete arrays, including NO).
* accept_standard: complete matrix plus nonempty start root equivalent to
  standard recognition by the literal encoded grammar code J, under
  marked-word layout. No accepting root can be fabricated by a supplied
  arbitrary table.
* cut_accept_iff: in the actual canonical polynomial cut, complete CYK
  acceptance iff P2Raw for every represented marked word. Existence and
  all-supplied-array soundness are both verified through actual U-large
  coordinate grammar recognition.
* cut_literal_P2: no external coordinate hypotheses; the literal acceptance
  body acceptsMarked checks marker/length internally and existential C is
  equivalent to P2Raw at every actual cut n,F. This is a genuine model
  statement for the arithmetic-indexed doubling grammar.

## Remaining manuscript obligations (not claimed)

The bounded matrix uses direct arithmetic membership of gRules J, which has
already been checked exactly against its actual finite standard rule list
and its encoded code J. It is not a bounded decoder for arbitrary MSB
grammar-record strings; that decoder, and its auxiliary binary field
recurrences and uniqueness, still need literal formulas and standard
correspondence. Nor is there a general standard context-free pumping proof
or the exact manuscript N_total/N_fail four-statement theorem yet.
The canonical V0+MCVP TV0 model is previously kernel checked. This new
result makes the specialized grammar CYK entirely old-language and exact,
not the full manuscript POW2 independence.

## Reproduction

Build earlier GrammarCYK dependency chain as in GRAMMAR_RECORDS_CYK_STATUS.md,
then from the separate Mathlib checkout run

    lake env lean --root="FORMALIZATION" -o "BUILD/GrammarBounded.olean" "FORMALIZATION/GrammarBounded.lean"

with the pinned executable path and LEAN_PATH=BUILD.
