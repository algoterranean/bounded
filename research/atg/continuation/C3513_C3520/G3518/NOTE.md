# G3518 — actual formed physical clock prefix in true-open models

This loop recovers and completes the checked parts of G3510's draft. The original ordinary SAT decision statement is not replaced by an unclocked sentence. No new P≠NP-side independence theorem is claimed.

## Actual producer, not an oracle or a standard-only existential

`CapSelect3518` proves length-image closure `UOpen_smallFacts` in **every arbitrary UOpen structure** from the genuine formed language: 0/1, addition and multiplication of represented lengths (actual clockAdd/clockMul symbols), and downward closure by actual formed monus followed by msp. `shortCarrier_exact` uses the standard size identity |msp(a,k)|=|a|−k and real bounded binary bisection arithmetic. Hence the canonical length model/bridge is now available without assuming abstract length closure.

The archived genuine CN recursor `CanonicalClockFormed.clockCode` computes capped multiplication in unary length representation; `capAt_exact` translates it with the genuine formed binary compiler `compileCode_rep`. Given a requested row magnitude i and represented length carriers B,T,D, its result is exactly capped(|B|,|T|,min(i,|D|)). No power term is materialized, even on standard inputs. The constructed code actually uses a truncation of D to obtain the clock of length min(i,|D|).

`ClockOutput3518`: for the 3 physical carriers B,T,D, the single finite formed term `prefixWord` outputs the entire marked one-hot rectangle of dimensions (|D|+1)(|T|+1)+1. It uses real bounded bit comprehension and the checked division/remainder address functions, with the actual final marker at the exact area index. The row predicate divides the flat bit address by |T|+1, computes the capped recurrence value by the compiled recursor, and returns the one matching column in each valid row. `prefixWord_bit`, `prefixWord_length`, `prefixWord_row` are checked exact standard statements for that code, not merely existence of an abstract algorithm. They also expose the exact proof dependencies needed for arbitrary-model transfer.

`ModelTerms3518` proves the elementary interpretation of the actual finite-context formed terms (zero, one, +, ×, length, BIT) and tuple evaluation in arbitrary structures. No axiom is postulated for these identities.

Finite independent Python differential controls mirror the checked division-address rule and compare with direct sequential clipped recurrence. 7,150 input cases, 1,344,200 exact physical bit comparisons, 39,325 one-hot rows, and 32,175 adjacent clipped transitions passed. This is regression evidence, not an extracted Lean evaluator; the universal model results use Lean.


## Universal open transfer of physical output

`ClockLaws3518.shape_sem/shape_standard/shape_model` prove exactly the marked word length and final marker in any UOpen structure, using the checked standard formed producer and true universally closed open laws. In particular the actual output's model length is the literal polynomial term (d+1)(t+1)+1. The row law addresses actual bit i(t+1)+j, not a new predicate symbol. `row_sem` checks the exact de Bruijn substitutions into formed term prefixWord and capAt for i,j,B,T,D. `row_standard` proves the open row law for all standard inputs, and `row_model` proves in **every** UOpen structure, for all internal i≤|D| and j≤|T|, that the bit at that physical address is present iff j equals the actual formed clipped row value. No induction, V0, standard degree, or previously existing full clock is assumed in these shape/row transfer results.

## Sealed scope and remaining source

Final checkpoint: four verified modules, 23 principal Lean outputs (1 axiom-free), no errors or sorryAx in sealed modules. The full physical output is genuine formed code and its exact marker/length/row identities transport to arbitrary UOpen structures. All length-image closure SmallFacts are also checked. The adjacent recurrence and bounded-row-value transfer, assembled canonical PrefixClock existence, and final BinaryOffset3 transfer are in the merged **unverified** sibling source G3518-unverified-drafts/TruePhysical3518.lean. Earlier merged replay was blocked only by standardStructure.Carrier arithmetic elaboration and final notation/variable scope, not an observed missing mathematical lemma in the prefix-total proof. Corrected final attempt was still compiling at checkpoint; none of its results are counted. Its source and diagnostics are separate and not in sealed manifest. No complete true-U original-D clock equivalence is claimed yet. A future replay can check the merged last module and, if successful, eliminate G3502's SigmaOneInd (still explicit canonical V0 premise for the old comparison proof). No push.
