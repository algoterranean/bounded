# R3113 — genuinely checked native proof-bearing chain aliases

## Theorem (explicit restricted proof protocol, not general proof checker)

For either literal width-two raw core (F_b=[(x_0=b)lor(x_1=0)]), append any finite number k of ordered gate blocks, each with output z=2,...,k+1, inputs x0,x_(z−1), arbitrary Boolean truth table f_z. Unlike R3105, permit a **genuine output constraint** at every step, with the following small proof protocol.

Each block starts with a physical tautological clause H_c:
- claim c=0: ((x_0,
eg x_0));
- claim c=1: ((
eg x_0,x_0));
- claim c=none: ((x_0,
eg x_0,x_0)).

Four exact literal truth-table clauses follow, in 00,01,10,11 input order. If c is claimed, append the actual unit clause (x_z=c), otherwise no unit. The checked proof mode starts INITIAL, then becomes KNOWN(c) after a claimed unit, UNKNOWN after an unclaimed gate. For a claimed step the native routine verifies **every allowed truth-table row** has output c: initially allowed iff (x_0=b) or previous input bit (y=0); in KNOWN(v) iff y=v; in UNKNOWN all rows. Proof header itself is literal (hence no external uncharged metadata), and proof validation must succeed before accepting an alias. A false proof claim, missing/mismatching unit, incomplete table, malformed syntax, wrong name, extra body constraint, wrong clause order, or wrong header yields tagged raw identity. Identity not necessarily an invalid CNF; it is simply not a recognized alias.

This accepts a genuinely dependent nonlinear chain of arbitrary length, with output constraints on **every** gate if desired. Example first gate f_b(x,y)=1 iff allowed by core, claim 1, followed by negation of previous output, alternating claims 0,1,... . Each negation genuinely depends on prior proof and is not constant on all rows. The local implication certificate is *sufficient*, not complete even for this chain grammar (e.g. losing constraints on an unclaimed gate may make a later proof unrecognized). No general ROOT3111 RUP checker compiled.

**Proof.** Fix any satisfying core assignment. Unique extension by sequential gate evaluation leaves original two bits unchanged. Initially Allowed holds by core, inductively previous bit satisfies the prior proved unit or mode is UNKNOWN. Thus every claimed next output is forced by the checked row, actual unit holds and the invariant advances. Header tautological; all actual gate clauses hold. Hence extension satisfies the full physical framed formula. Conversely every witness satisfies the core because its clause occurs literally; direct projection is valid. This gives exact right inverse project(lift(a))=a for every canonical satisfying assignment and actual standard marked Val existential equivalence. In fact unique extension for each core assignment because full literal gate tables are functional. Key tag1 raw core, key tag0 raw identity otherwise. For identity legal raw the witness transport is literal identity. The tag is router data, never an extra literal in Val. Actual proof-bearing output units prevent naive free sink peeling; removing verified obligations is substantive.

Lean LocalProof3113 imports the actual ROOT3103/R3105 PaperII source theorems. It proves output claim, mode preservation, literal tautological header, actual framed width, actual one-step semanticVerify extension and projection, iterated executable lift and exact prefix restriction, concrete core width/mode validity and historical markedVerifierGraph existential equivalence. Controller transition/byte parser correctness is external direct-state invariant, independently tested actual native, not formalized as a general machine compiler.

## Serialized native checking and exact elapsed

proof_chain.py reuses R3105 native token parser and unary counter: at stage z it holds z+1 unary symbols, tests exact z-symbol previous-input run then z+1 output run, rewinds on each. Header recognized literally, proof mode and claim stored in finite control, each output sign compared to claim only if its input truth row allowed. At four rows end, claimed step requires literal singleton unit with exact same output name/sign. Then increment counter and advance mode. At raw end only header-start boundary accepts; valid success emits tag1 plus core on tape0, moves counter head to blank, rewinds output. No output emitted during parsing; bad path rewinds actual raw to start and emits tag0 plus raw identity, leaves raw head at actual end and counter at blank, same handoff contract. A conservative external O(N) uniform cap 20(N+20) follows charging full counter scans to physically matched unary runs, final partial run to previously paid counter length and fallback rewind/copy; all controls check this service cap. For general raw router candidate with q states, same standard degree as R3105 pays elapsed≤20(N+20)+q+1. Full original Q physical tape traces include header/body validation and spent counter.

Exact raw/timing formulas for recognized claims sequence c_z:
```
N = N3105(k) + Σ_z [ |H_c| + 1_{c≠none}(3z+15) ]
P = P3105(k) + Σ_z [ |H_c| + 1_{c≠none}(4z+17) ]
N3105(k)=27+Σ_(z=2)^(k+1)(24z+120)
P3105(k)=99+k+Σ_(z=2)^(k+1)(34z+149)
|H_0|=|H_1|=24, |H_none|=33.
```
Header scan adds exactly one tick per literal raw bit. Unit syntax [0,sign,4^(z+1),5,1] adds 3z+15 raw bits, with counter rewind z+2 and no extra dispatch (4z+17). Mode checks at existing sign transitions add zero elapsed, independent table bits. Tested against genuine physical native execution on every accepted fixture. D3106/D3114 source-specific triangular metadata can use these formulas if descriptor/known canonical key and proof source are actually established; no arbitrary historical tape-cell summary implied.

## Actual controls and scope

Real serialized 3640-state preprocessor; final 3677-state router fixture; actual dense **121,521,175-bit physical code**, every one of 3,574,044 rows checked against exact pinned row grammar. Dense bytearray construction equivalent to native serializer: same unary state prefix, fixed-width destination and 11 two-bit actions each row, final marked bit. Default-row repeated physically, all overrides and every row verified. No sparse surrogate evaluator. Standard native machine reads compiled concrete transitions. 317 actual prelude checks (48 recognized, 269 fallback including all short raw words, all 16 tables×3 claims×2 cores, invalid headers and wrong claims, multi-step conditional constraints); 216 real original Val/project/lift checks; maximum prep elapsed4053. Four real Q records in actual recomposed two-move replay, original raw lengths27/240/240/240, elapsed131/398/396/396, signs00→11. Invalid provisional NO on second submitted valid witness, complete original replay after terminal switch, first raw genuinely changes; final full YES assignment includes output obligation. All Q actual old clock/history, no physical alias replacement. Key depth28 independent of chain length. The code size is large but fixed in chain length (universal finite parser plus fixture), fully charged.

This is a meaningful actual source family with certified unit constraints where R3105's unproved-free-padding routine cannot accept the raw and ROOT3103's unconstrained sink deletion alone cannot erase the constrained output. It does not implement arbitrary redundant constraints, arbitrary proof formats, arbitrary source resource estimates, or conventional P vs NP independence. No BRCP/PaidEscape.

## Replay
```sh
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
L=../toolchains/lean-4.26.0-linux/bin/lean
mkdir -p /tmp/r3113olean
LEAN_PATH="$H:$M" "$L" -j1 -o /tmp/r3113olean/FunctionalAlias3103.olean research/atg/continuation/C3097_C3104/ROOT3103/FunctionalAlias3103.lean
LEAN_PATH="/tmp/r3113olean:$H:$M" "$L" -j1 -o /tmp/r3113olean/ChainAlias3105.olean research/atg/continuation/C3105_C3112/R3105/ChainAlias3105.lean
LEAN_PATH="/tmp/r3113olean:$H:$M" "$L" -j1 research/atg/continuation/C3113_C3120/R3113/LocalProof3113.lean
python -u research/atg/continuation/C3113_C3120/R3113/controls.py
```

Final Lean replay: 11 prints, one axiom-free (core_width), all remaining propext and/or Quot.sound, no sorryAx; only benign unused-h warning in general width lemma. Proof-aware native grammar and full canonical lift now include actual historical marked statement.
