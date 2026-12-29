# R2169 — Actual archived D2034 comparator and paid recurrence equivalence

## Main advance

D2154/D2162/D2170 established major object arithmetic for a different formed capped recurrence using the G2036 strict comparison and arithmetic selector. Historical D2034 paidCode instead uses its own notation-selector, non-strict bit scan and bit-length-addition clock. R2153 showed their standard evaluators agree, but the actual object identity was missing. **The precise original paidCode equals D2154 cappedCode in the archived printed object calculus for B≥1**, now without an assumed comparator identity. This transfers the earlier actual arithmetic endpoint, internal degree and saturation lemmas back to the unchanged historical D2034 intrinsic recurrence.

## What is checked

1. Original BinaryPVSelect.chooseCode is actual notation with constant zero and nonzero selectors and cap a+b. The original notation matrices with their cap guards are derived for selector 0/1 and arbitrary numeric outputs a,b; guard discharge uses actual sum bounds. No replacement selector oracle. The original LSB and NOT Code constructors coincide definitionally with earlier object-verified bit0 and zcheck. The actual bit accessor composition is derived. The original equality-of-bits polynomial obtains its truth table by actual grounded Boolean arithmetic.
2. Original BinaryPVCompare.leLoop really contains the nested stepCode wrapper changing paid prefix p to |p|. The explicit formed term axioms unfold both compositions. The actual four possible digit pairs return the prior flag when equal, otherwise the new flag equals the second digit (equivalent here to NOT of first). With actual prior ≤1 this discharges the notation cap guard. The exact old loop has base 1, not 0. Its guarded even and odd equations and actual nonzero-half step are established.
3. Reuse the historical D2098 lex digit proof bodies with the original old step and a corrected non-strict initial assertion. The exact old invariant at every paid prefix q is a≤b iff the remaining higher tails are strictly ordered, or are equal and the old scan flag equals one. Proved by actual open PIND, not importing standard evaluator correctness. The initial state flag one is essential.
4. Old clockAdd is literally half of smash(a,1)·smash(b,1). Import the exact Z2163 combined-carrier proof; its length equals |a|+|b| and smash equals this product. Its exact top tail is one. Self-saturation/zero persistence show the top is below actual product length; the exact tail-length equation then gives product length |a|+|b|+1. Actual half-length and successor injectivity establish the old clockAdd length |a|+|b|, even for both zero inputs. Actual zero persistence saturates both inputs at this paid width. Therefore the actual historical leCode is Boolean and object-provably equals one iff a≤b. This is not just a new equivalent comparator.
5. Old cap choice select(oldLe(v,B),v,B) equals D2154 capT(B,v), by actual total order, Boolean case split, and both exact cap branch laws. Under B≥1 old paidCode zero is 1; under nonzero degree carrier q it has exactly the D2154 actual half recurrence, after deriving the original guard and exposing the nested paidStep wrapper. Actual open PIND on q proves

   B≥1 ⇒ paidCode(q,b,B)=cappedCode(q,b,B).

   The original archived closed implication is printed in archived_recurrence_equivalence; archived_oldComparator separately establishes the old non-strict comparator. These are actual object derivations with no extra semantic premise.

## Remaining scope

This closes the old-vs-new arithmetic recurrence identity, not full object serialization of original one-hot clock rectangles or five-frame Q. R2161 already builds and verifies exact original packing in the ordinary standard evaluator. The remaining bridge must prove the actual marked packet row bits/serialization and physical Q checker relation in the historical object calculus. D2170 supplies the marked unary degree conversion and cap endpoint invariance in that same calculus; the present recurrence now makes its arithmetic applicable to the old D2034 code. No claim native Q transport or ordinary PV independence. The archive is the faithfully reconstructed primitive-L IND and open PIND calculus, not an Ax-only assertion.

## Verification

Pinned Lean 4.26.0, against exact prior verified Z2163 Product module and archived D2154/Z2155 baseline. 34 named new proof prints, 2 axiom-free; no sorryAx. The source includes the historical D2098 and D2154 proof structure adapted to the actual old functions, retaining literal original Code definitions and guards. Controls use the actual eager historical AST evaluator, not a shadow implementation: 144 comparator/length pairs and 100 old/new paid recurrence cases. Run replay.sh; it reuses the verified prior module or invokes exact prior Z2163 replay to rebuild it. No commit/push.
