# Z3443 — actual numeric query readback on a freely paid genuine horizon

The prior grammar state13 existed at a fixed setup horizon. A later
physical call can require a larger horizon, and changing the horizon
changes the historical row addresses. We now choose **one larger internal
T before construction** and prove the grammar query handoff on the same
genuine compiled physical history W, with the state13 row still bounded by
the old setup polynomial. No new static code or replay oracle is assumed.

- **QueryReadback3443** (6 checks): literal arithmetic formula reads the
  low bit of the actual historical trit at physical query offset
  mx+2+i. Internal PA marked comprehension constructs a numeric query
  solely from W, q,b,n,T,row,mx; no original formula is used in the readback.
  Exact trit 0/1 decoding, full actual marked length and extensional
  uniqueness imply that the readback is literally the original marked F
  at grammar state13. No semantic substitution or equivalent encoding.
- **QuerySlice3443** (5 checks): physical input dimension n is independent
  of query payload length k. The same low-bit construction reads any paid
  actual payload k; generic cell equality implies numeric equality with
  G. At a literal CountFrame with consumed r<=mx, paid endpoint, and marked
  G length k+1, numeric readback is unique and equals G. Actual
  GlobalRawVerifier/Val at the decoded word is therefore equivalent to
  that at G. This is appropriate for appended query callers without
  pretending that the underlying input-size dimension changed.
- **GrammarHorizon3443** (1 check): source actual static decision code
  supplies one compiled search code for all internal grammatical marked
  inputs and all T>=grammarSetupBound (same prior quadratic setup bound).
  Constructs W at that T via compiledWidthCtx, runs actual semantic width
  and query setup in W, and proves actual GrammarQueryReady and
  QueryReadback with readback F. Positive width is the genuine raw grammar
  maximum+1; width zero iff no name. This does not infer satisfiability
  from the zero-width branch. No witness or SAT oracle premise.

Native independent physical controls extend the exact earlier Rect /
IndexedKernel fixtures: 36 positive-width legal raw formulas and nine
zero-name (including UNSAT empty-clause) formulas. Longer legal horizon;
5,877 actual copied bits, 45 state13 reads, 72 wrong-width Val rejections,
36 actual state28 readbacks with identical marked payload and correct
elapsed 2mx+n+4, 6,435 round steps. This confirms concrete behavior;
the state28 wrapper integration is a separate late Lean check, not
inferred by testing. Complete eventual W_e solver correctness still open.

Final verified minimum 12 principal Lean checks, no sorryAx, only
propext/Classical.choice/Quot.sound. Separate late GrammarRound3443 and
AppendRead3443 drafts/logs excluded pending clean replay. 
