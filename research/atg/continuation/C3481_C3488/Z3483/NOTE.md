# Z3483 — actual greedy loop with both return branches and a paid invariant

This is an arbitrary-model theorem for the existing historical binary
search wrapper W_e, not a new solver encoding. All row data, raw query
grammar, witness checks and actual output-prefix semantics refer to the
same W. The sole execution bridge still missing from the full theorem
is extraction of a genuine source firstRecord from the physically
simulated source core and its signed return frame, within a uniform
bound. Correctness of the ordinary source is explicitly assumed.
No independence or unconditional total solver is claimed.

* FullNoGreedy3483: from actual state24 (not prepared state26), exact
  physical negative appended query, genuine original source NO
  firstRecord on that query, NumericBad exclusion, SAT parent and
  physical prefix agreement, actual fullReturnedChild3479 performs
  forward seek, reverse token/stroke scan, sign mutation, reverse
  sweep and emits 1. The next state13 query has exact grammar, same
  maximum name, SAT and actual physical extended-prefix equivalence.
  Time is 2K+6(v+1)+33 from the original state24.
* GreedyInvariant3483: GreedyPacket explicitly records row≤T, r≤T,
  row≤base+cost*r, K=3N≤K0+r*(3mx+12), actual state13 ReboundFrame
  with r metadata and r emitted bits, N>0, real marked raw head,
  grammar and MaxName cap (mx=cap+1), NumericSat and OutPrefixSem.
  greedyDExact checks the literal PA syntax for this packet.
* GreedyLoop3483: existential row,N,U packet has actual formula
  syntax, induction via expanded_induction on arbitrary internal r,
  and base from actual initial state13 raw SAT F. This is stronger
  than just the semantic invariant because it includes both paid
  potentials. Successor provider is still explicit.
* GreedyPaidReturn3483: prove actual append length relation and
  existence of the metadata gap. From a GreedyPacket at r<mx,
  global tape/horizon bounds pay the actual historical state13→67
  wrapper. The actual zero-child U0 has exact query readback,
  MarkedConcat, and UnitWord. CoreReply accepts only an actual
  historical firstRecord for this U0 together with either actual
  YES qrew-left state (before false emission) or actual NO state24.
  It includes actual spent+return elapsed ≤ other. It does not
  merely prescribe a Boolean answer. The complete physical YES
  and NO branches maintain old output bits by actual history
  induction and re-establish all packet fields for succ r. The
  per-round cost is wrapperCap+other, wrapperCap =
  2mx+2*(K0+mx*(3mx+12))+9mx+35; global horizon also pays final
  terminal metadata walk. There is no presumed globally short
  source trace.
* GreedyAll3483: combines exact initial state13, this checked
  successor, and literal PA induction to get all internal r≤mx,
  including final mx. Static source rows, source correctness,
  actual history, initial frame and globally paid horizon are
  explicit; the only remaining per-round hypothesis is CoreReply
  on the actual constructed zero-child entry. Root can combine
  final packet with paidEndReceipt3487 to obtain the literal first
  positive witness-search receipt.

Pinned Lean 4.26.0. Final checked module/log list and SHA256SUMS
identify authoritative artifacts; objects independently hashed.
No new axioms or sorryAx. The standard classical Lean axioms
are used; finite physical Python controls remain independent
of all-model formalization.

QrewBridge3483 closes the additional physical query rewind:
from genuine source sign/record and the actual cleaned qrew frame
at arbitrary internal query head L≤K+a, A3481 scans to the
marker. YES becomes exact qrew-left ReboundFrame before emission;
NO executes the marker step into state24. The correct other budget
includes spent+L+1 and (for NO) the entire flip time. This is the
CoreReply3483 contract, leaving only the source core execution
and scratch-cleanup bridge from actual source call entry to the
actual qrew frame. No substituted firstRecord or source code.
The uniform provider in GreedyAll3483 is stronger than needed:
it quantifies over all matching actual call-entry frames; the proof
only invokes it at the exact computed endpoint, for which the
global budget proves call+other≤T.

Native controls: five serialized original five-work source codes
scanning unary variable-name tokens, each correct on the actual
zero-child sequence of its chosen unit family. Full real W_e
machine runs (not reset round fixtures) yield 14 rounds, 7 YES,
7 NO; 1,276 standalone original source steps, 2,346,971 physical
wrapper steps, 128 exhaustive prefix valuation checks, 14 actual
source child answers checked, and 28 cumulative budget checks.
Observed per-family other costs were retrospectively bounded;
this is not a uniform asymptotic core bound or solver claim.

Twelve principal audited Lean endpoints across seven modules, zero
axiom-free; nextRoundGap3483 uses only propext. All normal axioms.

GreedyTight3483 supersedes the stronger-provider version: the
callback now receives the proved paid local horizon
call+other≤T. greedyPaidStepTight3483 obtains this using
globalCallFits3479 with spent=other; precisely the same real
call frame, query U0 and original W are supplied. The strengthened
actualPaidGreedyAllTight3483 uses literal PA induction and is
the preferred theorem for downstream assembly. Both checks
have normal classical axioms; no sorryAx. The prior stronger
provider theorem remains checked for comparison, not needed for
the strict scope. This weakens the theorem hypothesis, not the
actual execution claim.
