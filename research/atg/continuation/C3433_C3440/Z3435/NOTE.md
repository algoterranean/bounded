# Z3435 — actual grammar-exact sealed query readiness

Fully checked integration of Z3427's actual raw grammar theorem,
A3425's full physical setup (Setup3425, all five prior checks), and
ROOT3431's exact QV/query tape. GrammarQuery3435 adapts the prior
ROOT3431 draft after the dependency compiled (one new check).

In any literal PA model, starting from arbitrary valid historical
source decision static code, one actual compiled search code works
for every genuine marked grammatical raw input F with m tokens
(n=3m physical bits). The compiler supplies a genuine finite history
with T=setupTime(B,n), B=1+(m+1)(m+4), and an internal row≤T at the
original state13. Input head is at right sentinel n+1, scratch head0,
work1 head at mx+1, sealed query exactly stores the actual original
raw input. Width mx is cap+1 for an actual maximum zero-based literal
name cap; if no literal name exists, mx=0. No supplied cap, satisfying
assignment or correctness of source decision code is required for this
setup theorem.

GrammarTape3435 (five checks):
- `queryTapePay3435` derives mx+2+n≤T from mx≤m and actual setup
  budget, so the right endpoint is represented (not an assumption).
- `queryWidthValue3435` proves at every p≤mx the actual QV cell
  still equals original unary width metadata. `queryTailBlank3435`
  proves strict suffix after mx+2+n is blank.
- `actualGrammarTape3435` applies actual QFrame to the same physical
  history W: entire original unary width region [2,1^mx], first
  separator2 at mx+1, exactly n raw bits at mx+2+i (trit1 for bit1,
  blank trit0 for bit0), final separator2 at mx+2+n, all subsequent
  represented cells blank, work0 blank, output length0.
- `actualState13Read3435` proves actual right input sentinel code3,
  work0 read trit0 and work1 read delimiter trit2 at state13, on
  the same genuine physical history.
  
GrammarReady3435 (three checks):
- `compiledGrammarReady3435` packages actual compiled history,
  grammar-exact width, physical complete tape and actual read of
  state13. No named external simulation or presumed witness.
- `compiledGrammarNonemptyReady3435` derives actual cap from the
  existence of any literal name; actual physical width cap+1.
- `compiledVerifierReady3435` if the original GlobalRawVerifier
  relation holds for a marked assignment a, the cap from actual
  physical query equals the verifier cap by mutual max-name bounds.
  Assignment a has payload length cap+1, marked length cap+2 and
  marker at cap+1; no assertion the wrapper produces a.

No-name grammar case includes empty raw and grammatical empty clauses;
native raw_verify's empty-raw special branch is distinct from
GlobalRawVerifier, which requires an actual maximum name and all-hit
assignment. The setup theorem itself handles width0 without asserting
satisfiability. All payload addresses correspond to raw n bits, not a
marker copy. This is complete physical setup only: state13 onward
round/metaback/count, actual internal source simulation and termination,
greedy witness release, entire-machine polynomial timing and ordinary
D independence are separate.

Native exact original Rect/IndexedKernel with q=1,2,3: 36 legal
formulas with actual raw_verify accepted assignments and 9 no-name
grammatical cases. 72 wrong-width assignments rejected. 6,444 copied
raw bits, 45 actual state13 reads, 28,473 physical elapsed steps
(19,512 post-width, exactly 3*n+4 each). All unary metadata, delimiters,
payload, full represented blank tail, scratch and output checked.
Finite fixtures separate from arbitrary-model Lean theorems.

Pinned Lean4.26, three source modules 9 fresh principal audits,
zero axiom-free, standard axioms only, no sorryAx/errors. Prior
Setup3425 five checked endpoints are dependency, not counted.
Replay script fresh-compiles three modules from retained historical
and recent checked dependency caches, then native controls.
SHA256SUMS only source/log/control/replay/note files; separate
object hashes for recovery. No push.
