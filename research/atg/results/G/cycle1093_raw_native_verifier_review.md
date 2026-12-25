# Cycle 1093: native counted parser totality and conventional verifier boundary

## New result (four frozen compiling Lean modules)

The previously verified C1092 22-state physical rowLoop now has exact total decision on every arbitrary binary payload, including all underlength, correct length, overlength, and width-zero cases, for positive number n of words and width k.

Prepared tape, left to right: arbitrary retained outer prefix, mark, n true unary tally cells, mark, k true unary tally cells, mark, cursor mark, raw binary payload. The physical head starts at cursor mark. This is rowStart L n 0 k [] raw; no number-valued machine register or input-size-dependent state table. L is zipper left list nearest cell first. For every n>0, the same actual fixed rowLoop accepts at the following single explicit physical clock, otherwise rejects:

    theorem native_parser_total (L : List Symbol) (n k : Nat) (raw : List Bool)
        (hn:0<n) :
        (steps rowLoop (rowStart L n 0 k [] raw) (parserClock n k)).state=
          .halted (if raw.length=n*k then .accept else .reject)

Here parserClock n k = 100*(n*k+n+k+4)^3. Valid inputs preserve all literal payload bits and the physical final tape, via C1092 row_loop_polynomial. Overlength rejects via C1092 row_loop_trailing_polynomial; C1093 row_loop_short_polynomial propagates an actual state-5 blank reject through the sequential native body and the loop. All paths freeze at their halting configurations, hence the single uniform clock.

C1093 native_parser_rawWords is the exact crosswalk: the physical accept state at this clock iff C1088 (rawWords k n raw).1.isSome=true. This is syntax/length and retained bits, not padded arithmetic-register routing.

New files, all compiled successfully with Lean 4.26.0; no sorry/admit; print axioms only standard propext, Classical.choice, Quot.sound.
- PaperIVPhysicalWordShort1093: short word actual last running state 5 and actual rejection with arbitrary already retained prefix.
- PaperIVPhysicalMultiwordShort1093: propagation into the actual sequence and loop, rejecting at a current incomplete word with absence of premature exit proved.
- PaperIVPhysicalMultiwordShortMany1093: induction over all possible numbers of complete words before an incomplete word, polynomial bound.
- PaperIVPhysicalMultiwordTotal1093: all raw lengths, uniform clock, data width/word list decomposition and exact rawWords decision crosswalk.

## Native membership/completeness review, not a new class-transfer claim

The final conventional proof obligation is already explicit and fully Lean-checked as a conditional theorem in PaperIVClassBoundary1092:

    theorem hashP_of_exact_checker (triple : Bool) (V : ClockVerifier)
        (hw : ∀ k,eval V.width k=k)
        (hv : ∀ x w,w.length=x.length →
          clockAccept V x w=(fixedBitVerify triple x w).1) :
        InHashP (acceptedCount (radix triple))

Thus it is enough for membership to produce one actual finite PNP machine with polynomial clock, width polynomial identity, and acceptance correctness on all input-length witnesses (including malformed query bytes). No independent #P count semantics gap remains. fixedCount_exact already shows unique zero padding preserves counts.

Evidence for exact logical computation:
- PaperIVCoordinateFixedBitVerify1088.fixedBitVerify_exact: boolean equals fixedVerify for all raw input/witness and charged ≤180*(input.length+1)^2 bit-pass ticks, including mismatch rejection. This is explicitly not the physical PNP clock.
- PaperIVCoordinateRawVerify1088.verifyRaw_exact: all raw inputs exact C1087 verify, ≤140*(L+1)^2 bit-pass budget.
- PaperIVCoordinateParsedVerify1088.verifyParsed_exact: two logical weighted sums (total and selected), radix^depth bit passes, target/sum less-than comparisons and selected-target equality, logical weight/mask lengths. Exact width pad is 2L+1. C1091 native_masked_update verifies one physical mask-selected accumulator update on already interleaved equal-width registers, with an actual mask bit; 6w+4 steps. This is not the arbitrary multiweight physical accumulation loop.

Reusable already-existing concrete native outer input layer:
- PNP.Complexity.ForwardNP.Foundations.encodeSD doubles each input bit, then literal 01 delimiter, then raw certificate. This is not C1092 token syntax 00/01/11, whose role is different.
- PNP.TM.PairPack.raw_run is an existing actual 41-state native machine on standard initConfig (encodeSD input cert), leaving exact marked separated outputTape with input and cert unchanged and work blanks; transition bound 10*(|input|+1)*(|input|+|cert|+3). PairPack.raw_reject handles malformed pair input. Thus outer SD decoding need not be reimplemented.
- CertificateLengthGuard.total_raw checks cert.length≤input.length*(input.length+1), not identity length required by fixedVerify; cannot silently substitute. Existing UnaryLength, CertificateCopy/CountedBits, MarkedFieldCopy, UnaryHeader, CountedList, PairPack, and seq_bounded_runs are useful for exact pair-length and counted-layout initialization/routing, with their exact stated tape contracts.
- C1091 headerMachine scans exactly three unary headers, leaves tallies and literal separators, but raw standalone input only; C1093 rowLoop expects n=s+1 before width k in its counted layout, while the raw query serializes depth, width, s, then payload. The structural preparation must reorder/copy these actual tally fields, add one count unit, establish physical cursor and isolate the query's marked end from attached witness. Existing PairPack output uses mark boundary; current rowLoop expects actual blank at end. A fence-aware adaptation or exact isolated query copy is required.
- C1092 TokenExact.decode_exact / TokenReadback / TokenReject compile a different fixed two-bit token scheme for explicit mark input and can compose on that representation only. They do not prove the actual raw query creates required tokens nor supply a general program compiler. C1091 PackChain handles separated paired fields and C1091 PhysicalMaskedUpdate handles selected addition once prepared. Missing is generation of fixed 2L+1 width, physically padding/copying each raw word into accumulator lanes, constructing/retaining total and chosen accumulators across arbitrary many weights, consuming actual witness masked decisions and zero suffix, all while guaranteeing raw-input and query-end isolation.
- Radix power has exact C1088 powPass logical algorithm and arithmetic steps, but no native variable-depth recurrence linking real storage, both sum accumulators, two comparisons/equality and final decision. C1090 physical comparison handles already arranged pair and final head Boolean. These are real machine interface gaps, not missing ordinary arithmetic.
- PNP.TM.UnaryRegisterProgram compiles fixed add/offset/save programs over unary fields and compile-time positions; its bounds are in unary field sums, not binary encoded numeric magnitudes. Decoding C1087 binary weights to unary can incur exponential storage. It cannot serve as a blanket compiler for C1088 bit-pass algorithms or variable-length vector indexing. The PNP fixed-state loop, bounded composition and TapeEquiv libraries provide useful pieces but no general typed bit-pass execution to native-clock equivalence theorem was found in the frozen sources.

Separate hardness boundary: PaperIVClassBoundary1092.hashHard_of_exact_compiler assumes forall V, CleanPolyTimeFunction (nativeQuery V); native_query_count and native_full_oracle exact-count reductions already verified, measured PackRun/CRTState computations are not yet clean native transducers. This remains separate even if membership checker is completed. The proper statement is exact mathematical class completeness with ordinary complexity argument and a Lean conditional conventional native-class bridge, not unconditional Lean native completeness.

Recommendation: stop subdividing arithmetic primitives. Remaining worthwhile work requires a single exact shared physical multi-register layout and integrated native loop, followed by one whole-input ClockVerifier theorem; avoid further representation variants. Current theorem ledger establishes robust native parser semantics on actual prepared tape; no broader raw verifier closure is implied.

## Frozen source SHA-256
42ea1c29fd9aaa52d4e89a3a7718ae6bc9b1236688159bd268d103d3ac267578  PaperIVPhysicalWordShort1093.lean
911b2a9ec2b21170055a592e4c2ee05a93b8e8d90d1a42f63b4dd7e340ba17e2  PaperIVPhysicalMultiwordShort1093.lean
be108e7b986704beb81d6e274cc5cd10a32a968fa4d8a8ec746ce285da27401a  PaperIVPhysicalMultiwordShortMany1093.lean
28977f5cea51da9ef8b6a7a4323b609a275439e95c718cd49719b8521f5217f3  PaperIVPhysicalMultiwordTotal1093.lean
