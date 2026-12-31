# L3346 — actual internally long O restore phase in literal PA

Priority ordinary D/PosFast all-model compiler, not a replacement architecture or weaker independence target. This cycle proves the complete rightward fallback restoration phase of actual integrated O A3329, including its exit to the rewind state, within a genuine packed native history in arbitrary PA models. Earlier L3338 proved individual overwrite and marker growth rows; here no induction over external Nat stage length and no assumption of selected phase rows, final state/head, or final restored tape.

## Exact native phase and all-model proof

A3329's actual O has state15 fb_restore and state17 fb_backmeta. Stage tape4 begins at physical head1, left sentinel2 at 0, stage slots 1..s each 0 or 1 (trit encoding), right sentinel2 at s+1. In state15, any non-marker slot is written1 and head moves right; on marker2 the state becomes17, head moves left, and marker is preserved. This table is independent of input scan, other work-tape trits, and previous consumed prefix pattern.

RestoreSyntax3346 constructs actual pure PA formula in k,s,q,b,n,T,start,W. It checks at physical history row start+k:
* state bit15 and actual head4=k+1;
* every slot p+1, p<k, has trit1;
* every unvisited p+1, k≤p<s, has high bit zero (no trit2/invalid);
* both sentinels0,s+1 have trit2.

Exact head/cell/state addresses use the historical packed-grid layout rowBaseI, headAtI, cellAtI, stateAtI; marked word bit membership translated by the existing actual arithmetic bit graph. Invariant syntax guard k≤s allows literal unbounded PA induction even when stage length is nonstandard.

RestorePhase3346 derives each live row from actual PrefixGood3253 (full historical native prefix record in one represented W), not from a separately selected row witness. dynStepExact extracts the live state and all five actual scanned trits. One-hot shape uniqueness identifies the source state15 and tape4 scanned head. The unvisited high-bit condition rules out scan2, using actual pairAtI. RestoreTable3346 is **only** the fixed finite code-row truth table law for scan state15 (destRel3229 and two actual code action pairs). Destination equality follows from actual rank injectivity/codeDestCopies; overwriteRight3338 then changes exactly current slot, moves head, preserves others. We prove prefix restoration, untouched non-marker property, sentinel persistence and next state15. The literal object formula is induced to stage s through expanded_induction, yielding actual state15 at row start+s, head s+1 and every slot1. The marker case uses actual read and pair uniqueness to select scan2; row law and physical overwriteLeft give state17, head s, all slots1 and both markers at row start+s+1. Thus exact duration s+1; no assuming the macro postcondition.

Scope of the finite table law: FiniteRestore3346 reduces its arbitrary internal scan quantification to 4×3^5=972 standard numeral cases via finiteIndex2973 and numInj2981. In particular no hidden nonstandard scan restriction is needed. These cases assert actual represented native code/rank-bit identities, not abstract correctness. Native controls exercise every one of the 972 actual concrete rows of A3329 Full(), compare dest/actions, and perform 707 complete rightward phase runs and 21,939 intermediate invariant rows (all original binary slot configurations through width6, then deterministic random widths to64; other tape values and head positions vary, exact unchanged guards). Actual row constants are not yet embedded into Lean as entire 72,773,900-bit numeral; finite represented-code table equality to this fixed O remains a premise, and native tests are independent standard evidence only. No all-model global O totality/release or reverse cap proof inferred. The rewind state17 phase and other candidate/fallback/Val phases remain work. Stage timeline arithmetic L3338 can now consume a literal internally long restored-phase lemma once full schedule is assembled.

No independence theorem claimed; no BRCP/PaidEscape/unary-hull D. No public push.

## Verification

Lean 4.26.0, 13 clean printed axiom audits, 0free, ordinary axioms only, no sorryAx. Syntax (5), phase (6), finite scan reduction (1), finite rank/destination reduction (1). FiniteRank3346 additionally proves at exterior rank width B that destRel requires only B standard numeral bit obligations. Thus literal fixed-row proof can use only 972 finite scan cases with B rank bits and selected action pairs; no arbitrary trace or quantified stage assumption in the table law. Replay from repository root: bash research/atg/continuation/C3345_C3352/L3346/replay.sh RestoreSyntax3346 RestorePhase3346 FiniteRestore3346 FiniteRank3346; python research/atg/continuation/C3345_C3352/L3346/controls.py. Source/log and checked object SHA manifests separate.
