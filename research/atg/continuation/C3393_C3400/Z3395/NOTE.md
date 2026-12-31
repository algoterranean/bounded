# Z3395 — actual packed wrapper entry in arbitrary PA models

## Result

Building on actual historical search frame/step/body Z3379–Z3387, the
previous unverified entry draft is now checked and strengthened. In any
arithmetic model satisfying the literal PA axioms, let `q,b,e` be the
state-count, rank width and physical marked search-machine code with
`q=wrapQ(q_original)`, width `b=length(succ q)`, and *actual* row-bit
relation `RowBits wrappedRowsD ρ q b e` from A3377 packedWrapped.
Let `W` be a genuine full historical dynamic search-body history with its
own rank table `RankLocal3229 A P q b W` at positive time T. Then
`actualPackedWidthEntry` establishes the actual frame at row1:
state1 (width scanner), input head1, work heads (0,1), tape0 blank,
tape1 origin trit2 and all other cells blank, output length0. Both full
work tapes' bits/cells are constrained for all internal positions <=T.
No assumed local row-0 certificate, no external standard-model argument,
and no global CoreReady premise in this entry theorem.

The actual original rectangle's row0 has destination1 and trits
[0,2,2,1,2,0] (write0,write1,input move,move0,move1,output).
`initRowLiteral` computes these from the real finite table StaticData3369,
not a retyped replacement. `wrapperWidthEntry` initially takes the
literal row certificate; `initPackedRow` derives it by applying the real
static row graph to the actual packed code bits and ruling out a dynamic
core ordinal at row0.

## Useful reusable lemmas

* `addrSearch`, `actionSearch` identify exact packer row addresses with
  old dynamic body addresses, including the successor low bit.
* `actionFromBits` converts any legal unique literal source row with
  actual bit graph and explicit trit to historical pairAtI. This is for
  arbitrary internal row ordinals, not a finite table lookup.
* `destFromBits` converts the actual row's numerical destination bits
  into a rank bit relation in the **same** physical trace. It constructs a
  genuine numeric-rank table at actual width via rankValidAll, then uses
  rankCopies3237 to transfer every relevant bit to W. No presumed identity
  of code-packer and history rank witnesses.
* `initPackedRow` uses only static uniqueness, `staticRowSmall` /
  `coreRowLarge` distinction, and the full row-bit graph. Consequently
  the entry theorem need not wait for CoreReady, although constructing
  the entire code via packedWrapped still needs that separate global
  legality result.

The native controls construct actual Rect/IndexedKernel with original
q=1,2,3 and six input raws per q. They decode row0, run actual N.Machine
one step, verify the exact frame above and then decode the next width
scanner row and run the second physical step (empty, 0 and 1 input
branches). 18 complete two-step checks. The second step native control
is not counted as an arbitrary-model Lean theorem.

## Verification and limits

Pinned Lean 4.26.0: five fresh WrapperEntry3395 theorem prints and six
fresh PackedEntry3395 prints, all only standard Lean axioms; zero
axiom-free, no sorryAx/error. Exact final logs and source manifest.
Replay script compiles prior SearchFrame3387 and FrameAdvance3387 into
a fresh temp directory before the new modules; their six old prints are
not counted. It relies on the exact retained historical and research
object caches for other imported modules, not a clean build of the whole
archive.

This is an actual all-model conditional physical entry theorem **about an
existing genuine body history and exact packed code**. It is not a
construction of such full search-body histories, subsequent arbitrary
width-loop termination, all-model witness projection for the complete
wrapper, a polynomial runtime bound, or a proof of ordinary D
independence in PA/PV. The next execution proof can reuse actionFromBits
and destFromBits for the actual width-scan states, with frame induction
over the represented raw input and common physical time.
