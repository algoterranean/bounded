# Cycle1040 — actual formed raw grammar validator and CYK core

Six new verified Lean source modules, pinned Lean 4.26.0 and Mathlib
v4.26.0. Each finished individually with exit0, 52 audited theorems
(9+14+11+6+5+7) with standard foundations only, no sorryAx.
Final replay audit GRAMMAR_VPV_ALGORITHMS_AXIOMS.txt.

## Generic bounded-number formation compiler

GrammarVPVBoundedCompiler (9): actual Base syntax compiled into
well-typed intrinsic CN CTerm, including dependent numeric/string
size selection. Typed bounded-number formulas (arbitrary nesting of
strictly base-bounded quantifiers) compile to genuine open CMatrix
via formed minimization. compile_correct proves exact ordinary
truth, bcomp_bit and bcomp_length compile canonical comprehension
with checked source semantics. No opaque semantic function leaf.

## Actual formed CYK core

GrammarVPVFormedCYK (14): concrete intrinsic limited-recursion
formation code recCode, with a complete Boolean staged table
stored in a canonical string of length <= idx(q,n,n)+1, exact pair
addresses and explicit finite quantifier loops for a,i,j,b,c,k.
Base is the empty table; every next stage computes the full
terminal/binary OR recurrence using only previous-stage child bits.
The step truncation is proved inactive under its exact bound.
stage_correct_formed proves the actual produced bit iff ordinary
Derive whenever the positive span length is at most stage y.
full_root gives exact ordinary recognition root at stage n for
arbitrary q, arbitrary valid ordinary rule list, and its supplied
terminal/binary relation arrays T,B, n<=|F|. This is a real
finite formation code for the CYK DP (not a witness-only verifier
or arbitrary semantic decision).

## Actual formed raw grammar decoder/validator

GrammarVPVFormedField (11): genuine limited-recursion reader of
physical MSB fields. Unary canonical-string state stores min(cap,
prefix value) at every step. read_correct proves exact equality
to min(cap,pval of actual physical substring) under its literal
in-range guard; read_exact_of_below and overflow equivalence
verified. No exponential encoded integer storage.

GrammarVPVFormedWidth (6): genuine limited recursion capped
doubling from length one, exact length min(cap,2^y) for positive
cap. widthCode is a concrete bounded minimum for first saturated
power at cap=q+1; exact widthCode_correct proves equality to
actual floor(log2 q)+1 for every positive q.

GrammarVPVFormedRow (5): actual literal physical row validity
formation driven by the field-width and saturated readers at
start/offset positions. Checks a<q and exact terminal/binary tag,
zero unused fields, binary zero terminal bit, and epsilon rule's
no-start-RHS restriction. rowCode_correct and rowGood_decoder
connect to exact original ordinary decodeRule and noStartRhs
under the literal header guard and physical record index range.

GrammarVPVFormedValid (7): actual finite formation code validCode
for the COMPLETE raw marked grammar validity algorithm. Bounded
search over q,width,m,epsilon, checks exact unary header, length,
marker, formed width, and every physical formed row. The two
directions of validity_standard use actual header_split, indexed
decodeRows, GramCert and converse from ordinary parser,
with exact physical offsets. validCode_correct proves pointwise
equality to the actual executable valid decision, i.e.
decodeGrammar.isSome, for EVERY canonical raw input string.
No external existence premise for this code.

## Exact scope and next remaining work

Three of the four named decision symbols now have actual concrete
intrinsic formation codes with checked equality (marked, power2Raw,
valid). The complete formed CYK table computation is also checked
on actual rule relations. For full raw cyk name, still needed:
form the actual T/B projection from the successfully decoded physical
rows and form q/n/epsilon parameters and final root read as terms,
prove pointwise equality of the composed raw-word decision
(including empty/malformed branches) with actual cykMember.
The prior projected-array correctness theorem is NOT yet the
whole raw-formula composition. Neither binary PV1 nor any
P≠NP claim follows from these modules.

Reproduce after GrammarVPVCodedLK in the same pinned environment:
    for m in GrammarVPVBoundedCompiler GrammarVPVFormedCYK GrammarVPVFormedField GrammarVPVFormedWidth GrammarVPVFormedRow GrammarVPVFormedValid; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done
02adb9ca5f9c29740506766d8eb6676b3008c43b2963a373933026e946524f55  research/atg/formalization/GrammarVPVBoundedCompiler.lean
88b3acf3914166996bd90c50dc55afe66fc19ec05662843549c912cbe89ab69a  research/atg/formalization/GrammarVPVFormedCYK.lean
cf792f80e559938348afd92cb29b2656543c6482244ddc67733a40590f5de44d  research/atg/formalization/GrammarVPVFormedField.lean
c1c872bcc1938ef44b7eb5fb8ac1bbff3a88f1786c8004bdbc23caff52bbb0f4  research/atg/formalization/GrammarVPVFormedWidth.lean
fd05f32817c629ac6ed0b0ed369d71a71abce2b1c966593de5f9d72508fdd1ff  research/atg/formalization/GrammarVPVFormedRow.lean
86b5c355b04c477a5dec25f626c630f5fd6b38818d2e3d7bb81ae61d7694e047  research/atg/formalization/GrammarVPVFormedValid.lean
