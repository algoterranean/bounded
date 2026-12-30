# E1325 — Exact original status-aware terminal records and variable flagged wire

This cycle advances the E1317 actual native source-to-status-aware-SAT
positive controller in two separate ways. The original controller's
genuine terminal records are fully checked in Lean, and a direct
variable raw marked-code wire transform for the source flag table is
fully checked in Lean. Ordinary native WRep machine composition of
those variable code serializers remains a source-level integration
draft; it was not freshly elaborated.

## E1325.1 — Actual old record and exact sufficient budget

Let H be any legal original native search code. Let its original true
source first terminal at literal x and physical horizon T be t,
with t+1<T. Let c be that original native source endpoint, a=c.output
and b the actual originating acceptance bit c.state=H.q. Write
A=StatusSAT1317.originalCode H x, the actual E1317 status-aware native
positive decision controller. In particular A is constructed from H
and x, independent of the eventual assignment and raw external CNF F.

The checked `source_length` proves |a|<=t by the original native
source output invariant (at most one append bit per step).
The checked `original_report_bound` gives an explicit bound

```text
B(F,t) = 6*t+16+(1+|F|*(t+2)+t+|F|+4).
```

Explanation: actual flag append costs an extra source tick; normalized
flagged-source computation costs 4*(t+1)+7; the physical strip gate
costs 2*|a|+5; on true status the original actual native SAT verifier
costs at most 1+|F|*(|a|+2)+|a|+|F|+4. On false status it is skipped.
Substitute |a|<=t. This is the bound of the **actual original code
A** run, not the interpreter that emits code or records, and not a
fixed-degree bound on arbitrary source family members.

The new `ready_record` theorem converts any actual native
checkReady report r for legal decision code A into the exact old
canonical record interface, assuming r.ticks<=T, positive declared
degree d and r.ticks<=(|F|+2)^d. It proves:

- original `cutEvent A F T d = some r.ticks`;
- the actual original `checkPackedTrace` accepts the exact
  chronological canonical trace at r.ticks;
- the actual original `checkPackedClock` accepts the exact capped
  degree clock record at r.ticks;
- the original canonical three-way `cutVerdict` equals
  some (decide (checkOK A r)).

This is not obtained by guessing a semantic terminal label. The
actual Runs witness gives exact first-terminal time from live
predecessors, the previous E1284 theorem preserves the physical
smaller-horizon record, and terminal freeze preserves its real
endpoint through the larger horizon.

Finally checked `original_certified` specializes the adapter to
the entire E1317 physical source flag/normalization/strip/SAT path.
If T>=B(F,t), d>0 and B(F,t)<=(|F|+2)^d, then the exact original
packed terminal and clock checks both succeed and

```text
cutVerdict A F T d = some (b AND DynamicLCC.rawV F a).
```

This is the original literal old native code/record interface the
KPT term would consume if it were evaluating this specific controller.
It does not give a global polynomial t bound for a variable family
of H, does not assert SAT correctness beyond the raw witness
verification, and does not turn a timeout or rejected source into
a successful source proof.

All four principal StatusRecord.lean axiom probes are fresh passes
with no sorryAx. It uses the freshly checked E1317 StatusSAT and
E1284 CanonicalDeadline, with actual native code definitions.

## E1325.2 — Direct variable wire transform for arbitrary valid source code

E1300 checked that the flagged native search code has unchanged old
logical Row objects and two appended 36-row blocks, totaling q+2
live states. It did not construct a direct raw variable table wire
transform or a WRep serializer. The raw original encoded destination
fields use width q, and the new descriptor requires width q+2;
appending tail row bits directly to the old encoded body is therefore
incorrect when those widths differ.

New FlaggedWire.lean defines one ordinary word function wire(E):
read the actual original marker and unary state header using the
original native unmark/header functions, take each physical old
row chunk at its old row width, re-encode just its actual destination
value at the new width, and retain the old action-bit suffix
unchanged. Append the genuine 72 flag rows in their correct order
and new width, then use the original marked-code framing.

Checked `widenRow_exact` proves exact physical old row field
re-encoding for every legal old search row, including both terminal
destinations and unchanged action bits. Checked `widenBody_exact`
uses the original exact fixed-row slicing theorem and proves old
row order and all actual bits are preserved after widening.

Checked `wire_exact` proves exact transformation of the original
native marked descriptor to the new native marked flagged descriptor.
More strongly, `wire_parse_arbitrary` applies to **any** bit string
E that the original parser accepts as legal search code H:

```text
parseMarked .search E = some H
  implies wire E = markedCode .search (flagged H)
      and parseMarked .search (wire E) = some (flagged H).
```

The inverse canonical descriptor fact is freshly replayed using
the pinned fixed-width partition/re-encoding lemmas from
PCMCodeTable and ControllerPreCompose1068, recopied to avoid their
heavy import graph while retaining their actual original native
definitions. No mathematical property of a separately claimed
decoded row is assumed.

Eight actual variable raw-code wire controls passed for differing
old state counts, including real width changes and unchanged
widths, destination labels YES/NO and different output actions.
A ninth empty-malformed input control passed. Four principal
FlaggedWire.lean axiom probes are fresh passes with no sorryAx.
This is an exact executable **mathematical bit transformation**,
not yet an independently checked ordinary native WRep machine.

## E1325.3 — Source-level native WRep assembly

FlaggedWRepDraft.lean records the concrete existing-native-kernel
assembly, rather than replacing the desired WRep representation
with a hypothesis. Its relevant kernels are the pinned
PCMCodeShape.qWord, PCMCodeTable.rows .search, PCMIndexFull.lookup,
ControllerRelocateRow.relocateRow, ControllerWordOps.widthOf/binary,
actual tableOf/flatten, and the native branch linker.

For original physical row i, feed the existing generic native
relocation row kernel the exact original row record, old q, new
Q=q+2, offset 0, YES destination q, NO destination q+1. Its
mapped destination is identity for all old destinations. The
serialized *rowBits* definition ignores the kind parameter, so
the relocation row can emit the unchanged search row in the
larger actual width even though its pinned exact formula uses
decision notation. The native row kernel keeps all original
action fields. A bounded native table enumerates old rows in
exact original index order; tail uses a fixed list of 72 actual
row action suffixes with common new destination encoded by
the pinned variable-width binary emitter. New unary header
and outer marker complete the actual flagged code word.

The draft then composes variable flagged serialization with
the pinned exact variable normalizer
ControllerNormalizeTable1067.serialize on [flagged H,x],
and the existing actual native ControllerStageNative.link with
the constant marked E1317 StatusSAT.code. This gives the precise
intended original-code serializer statement:

```text
exists native WRep word function originalSerialize with
  originalSerialize(encode [markedCode .search H,x])
     = markedCode .decision (StatusSAT1317.originalCode H x)
  for all legal original H and literal x.
```

The actual draft supplies definitions and compositional proof
scripts for those kernels, not just the theorem statement. However,
the current fresh environment lacks the imported heavy compiled
modules. The inspected graph includes 725 pinned modules for the
native stage linker, 788 for the table normalizer, and 803 for the
existing stage compiler, with 38 external imports including
Mathlib modules. The attempted fresh draft elaboration failed
immediately at missing PaperIIControllerNormalizeTable1067.olean
(see FlaggedWRepDraft.log). The draft scripts remain subject to
full elaboration/audit. **No new WRep theorem is counted as
freshly checked.**

This scope distinction matters: E1317/E1325 have genuine physical
original-code runs and original canonical terminal records,
and have proven the exact variable marked descriptor
transformation, but the full ordinary variable native serializer
that emits those descriptors has not yet been freshly checked.
Even that next native WRep theorem would not itself settle a
bounded-arithmetic object theory nonproof. Resource constraints
on actual selected source families, proof-specific negative
behavior, and the original complete failure matrix remain separate.

## Reproduction

Current Lean 4.26.0 with existing E1308/E1317 freshly compiled
actual native modules is used to replay StatusRecord.lean and
FlaggedWire.lean. Logs StatusRecord.log, FlaggedWire.log and
FlaggedWire.replay.log record the actual passes. The separate
FlaggedWRepDraft.lean requires the pinned heavy WRep compiler
module build before it can elaborate. No remote changes.
