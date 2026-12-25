# Cycle1032: exact standard CNF lower and literal MSB decoding kernels

Pinned Lean 4.26.0 and Mathlib v4.26.0. All five new files compiled in the
listed order (after GrammarBounded), exit 0 each. No custom axioms, sorry or
admissions. The complete 39 theorem axiom audit is in
GRAMMAR_PUMP_DECODER_AXIOMS.txt: 35 use only standard Lean foundations
propext, Quot.sound, Classical.choice (or subsets), 4 have no axioms.
Minor lint warnings remain; they do not change theorem statements.

## Standard non-context-freeness

GrammarPumping.lean (12 theorems):
Actual typed finite CNF parse trees carry ordinary rule membership, actual
word output, size and longest root-to-leaf variable path. A path's no-repeat
condition bounds its length by q via actual Finset cardinality. Any repeated
variable permits a real context substitution whose additive length cost
lies below the old subtree size. Inductive pumping produces a genuine
derivation of size strictly between n and 2n whenever n>2^q. Hence for every
valid finite CNF rule list a word has membership different from the unary
powers-of-two language; the error can be chosen nonempty, making optional
start epsilon irrelevant. This proves the exact standard lower for ordinary
CNF grammars used in the manuscript rather than relying on a black-box
classical pumping theorem. It is not yet the full five-part threshold
pumping assertion with explicit u,v,x,y,z and |vxy|≤p.

GrammarLowerStandard.lean (7 theorems):
Successful actual binary rule/row/grammar decoding entails valid names and
positive q. Every arbitrary decoded ordinary grammar has a genuine canonical
nonempty marked input, and an actual complete canonical CYK array with
root different from literal P2Raw. Uniqueness precludes a total family of
correct arrays. These are the standard semantic N_fail and N_total lower
statements over the actual decoder, not yet the full literal closed
old-language sentences. Coverage is every successfully decoded arbitrary
grammar, not merely our constructed doubling grammar.

## Literal old-language decoder kernels

GrammarField.lean (11 theorems):
The literal bounded-number formula fieldMatrix checks one-hot prefix-values
for an arbitrary MSB bit substring at arbitrary offset o and width w.
Each prefix uses integer value ≤q, initial value 0, and exact recurrence
x' = 2x + parsed bit. Proven standard equivalence to FieldLocal, and any
supplied certificate's final value equals the original GrammarRecords.value
of that substring. Complete canonical witnesses of length ≤(w+1)(q+1)
exist iff the field is in range and equals the stated value. Every formula
uses only ordinary TwoSorted bounded syntax, no variable power oracle.

GrammarWidth.lean (6 theorems):
Literal widthMatrix certifies the exact record name width
w = floor(log2 q)+1 by the usual doubling recurrence, with all values at
most 2q and final z satisfying q<z≤2q. Any valid supplied witness has
q>0, w=width q and z=2^w. Canonical witnesses of length ≤(w+1)(2q+1)
exist precisely under that condition.

GrammarRecordCheck.lean (3 theorems):
For every arbitrary literal rule record R, not just G_J outputs, the actual
decodeRule result equals the tag + ordinary pval decisions at correct MSB
offsets. The exact successful decoding of any terminal or binary Rule is
equivalent to its literal length/tag/terminal bit, prescribed zero unused
fields, in-range variable indices, and three checked fieldMatrix
certificates at offsets 1, 1+w, 1+2w. This assembles certified field
semantics for arbitrary rule records; the conjunction remains a Lean
semantic Predicate over the three separate literal matrices.

## Remaining precise gap

Still need the single old-language bounded grammar-header/list validator
with packed shared width and per-row field traces, and exact arbitrary
record membership relation integrated into a literal CYK matrix. This
requires composing record-local certificates over all rows and showing a
single polynomial bound on the packed array. The earlier GrammarBounded
cut theorem uses arithmetic-indexed G_J rule membership; it does not by
itself certify arbitrary byte-string syntax in the cut. After those
bridges, form closed N_total/N_fail sentences and derive two-sided
V0/TV0 nonproof by the checked standard and cut semantics. N_tree and
N_term further require full packed positive tree and genuine FP evaluator
formalization. No PV1 or all finite bounded-arithmetic-level lifting is
claimed here.

## Reproduction

Build prior GrammarBounded chain, then run in the official separate
Mathlib checkout, with pinned Lean PATH and LEAN_PATH=BUILD:

    for m in GrammarPumping GrammarLowerStandard GrammarField GrammarWidth GrammarRecordCheck; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done

0d1abe9dcde449b3f99ce8f014048fbac88093a4e2f7621fc5b5a0c0a2c2cb09  research/atg/formalization/GrammarPumping.lean
06074fa2669502de9d12b901b4c17959b2d6ee9e56175f36b153de37cd7ba8c6  research/atg/formalization/GrammarLowerStandard.lean
6d4ca6a948ea24e16eba62b27c6f1c8378adbc853883c018fb9344fbaa43a4f0  research/atg/formalization/GrammarField.lean
619d248fb91e36345f02b3bb6c6e0f0d207bf87cc41042f6ed8c9ed171fcd787  research/atg/formalization/GrammarWidth.lean
df0c3f0c360eecd689447c565e03c96bc2d468381e165b2e8c5b5cbdf51b2557  research/atg/formalization/GrammarRecordCheck.lean
