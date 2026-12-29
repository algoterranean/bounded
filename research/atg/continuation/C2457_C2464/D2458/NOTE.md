# D2458 — actual WRep → formed output and ROOT2463 physical Names closure

Four new Lean modules, 40 explicitly named theorem declarations, replayed
successfully against unchanged historical native machines and the actual
D2442/A2438/G2444 ordinary/formed compiler bridges.

## Actual native word function compiler

WRepWord2458.wrep_tuple_formed is the central result:

  ∀ {n} (f : Word → Word), WRep f →
    ∃ t : Term n, ∀ x,
      evalTerm t x = markNum (f (inputCode x)).

Here inputCode is exactly the historical CN ConePack of the canonical
numerical argument bits. It is not an assumed semantic FP evaluator.
Actual WRep f supplies a concrete clocked native search Routine.
The proof constructs actual native length-presence and bit query
deciders by exact total A2430 tuple decoding, native WRep f execution,
physical marking, and the original formed bit/length tests. The
already verified native→ordinary single-tape decision conversion
provides the ordinary P queries used by G2444 tuple_word_formed.
The output cap is an explicit ordinary polynomial derived from the
actual historical search clock and exact length relation between the
native CN input record and ordinary self-delimiting tuple input. This
discharges the separate bit/presence query and polynomial cap
assumptions. Trailing false payload bits are preserved by markNum.
Malformed tuple input uses the exact existing total decoder fallback.

## Represented full numerical-advice closure

WRepRepresented2458 supplies both marked and decoded output transfer
on actual represented numerical sequences. The rawFrame adapter
strips the *explicit numeric marker* of each arbitrary raw argument,
then assembles exactly the historical raw ConePack record; no literal
raw formula/receipt/witness marker is removed inadvertently.
wrep_raw_tuple_rep and wrep_raw_tuple_decoded_rep apply to arbitrary
raw words whose marked numerical names are represented, with no
formula legality premise. This was delivered to R safety/pack fields.
wrep_seed_decoded_rep and wrep_seed_marked_rep use the exact physical
unary seed (m ones) to represent any actual WRep output on that seed.

PaidUnary2458 proves actual marked unary output of any Small U number,
using a fixed exterior polynomial paid clock in the genuinely
represented unary seed. It does not allow an arbitrary exponential
output from an unbounded short numeric input. The exact paid term is
compiled by literal length-presence and constant-true bit queries;
the small bound applies U-largely.

## Discharged ROOT2463 Names

ActualNames2458.actual_names2458 proves without additional premises:

  ∀ {n} (body : TM n) (U : Ultrafilter Nat), Names body U.

All four fields of the exact ROOT2463 Names record are supplied:
codeSeq, rankSeq, traceSeq and clockSeq2463. The actual Z2451
solver_names_native, bounded_trace_WRep and bounded_clock_WRep
producers are used literally. Raw query payload is exact strip of
the represented canonical marked query, including the zero/default
case. Physical terminal time and internal degree fields use paid
small unary generation. No assumed history names, arbitrary chosen
bit strings, or closure over polynomial bit length is inserted.

This is the actual ROOT2463 Names obligation, not a substitute
standard-equivalent machine statement. It supports direct
nativeData_of_linked application once actual LinkedSound is supplied.
The final I3/U2 positive model still needs the actual linked runtime
correctness/body implementation, safety and final native ambient
assembly; no headline independence is inferred from name closure alone.

## Verification and handoff

All 40 named theorem declarations across the four modules checked
in Lean 4.26.0. Printed central axiom reports contain only
propext, Classical.choice, Quot.sound or their subsets. No sorryAx,
new axioms, or admitted premises. The exact WRep module, raw tuple
represented interfaces and actual Names closure were sent to root,
Z and R for their I3/U2 assembly. No archive source edits, no commit
or push.

Replay: ActualNames2458 used ROOT2463/check.sh with prior compiled
D2458 objects in .replication/alias2418/olean. Other modules used the
earlier exact archive, D2442, G2444, A2438/A2430, G2436/G2428,
seven-2439, seven-2447, and Z2443 paths. Final logs saved here.

## Additional actual packed-list bridge (L2462 integration)

PackedList2458.lean supplies actual_packed_length_formed,
actual_unary_lookup_formed, indexUnary_exact,
actual_packed_lookup_formed and actual_packed_lookup_decoded_formed.
The packed count and selected raw field use literal historical native
PCMListCountFull and PCMIndexFull routines. Numeric indices are
expanded to unary under the actual packed-word length, not by an
unbounded binary-to-unary conversion. For every in-range index i and
every native raw list L, the fixed formed lookup term on
[i, markNum (ConePack.encode L)] returns markNum L[i]; the decoded
version returns decodeBits L[i]. This preserves trailing zeros and
does not require L's entries to be legal formula words.

This additional module has six named theorem declarations,
including five explicit central #print axioms receipts. All checked
by ROOT2463/check.sh (packed-list.log), with no sorryAx or new
axioms. D2458's final total is 46 theorem declarations in five
checked modules. Exact API and olean supplied to L and root.
