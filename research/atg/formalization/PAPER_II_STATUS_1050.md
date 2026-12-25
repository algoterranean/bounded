# Paper II native compiler — Cycle 1050

## Main completed kernel: pair

The actual unrestricted PCM pair primitive is now proved:

∀ f g, WRep f → WRep g → WRep (fun x => pairRaw (f x) (g x)).

The actual raw paired word is 1^|f(x)| 0 f(x) g(x), followed by one physical true marker. The first represented source has exact marked output f(x)++[true] at its genuine terminal by the prior normalized-source theorem. A new finite-state one-symbol delay retains the most recent append in actual finite control (trit 0=none,1=false,2=true). On each subsequent genuine source append it emits the previous symbol, either as unary true (header mode) or as its actual bit (field mode), and retains the new symbol. A silent source action does not affect pending state. At the actual first source terminal it discards precisely the pending source marker. Header mode adds false delimiter, field mode adds nothing. This provides literal actual lookahead without storing arbitrary output or requiring a physical backward scan. It is safe specifically because the source is the already-proved total normalized WRep source, not an arbitrary potentially failing source.

- PaperIIPCMPairLookahead.lean: exact actual native transition table with source state × 3 pending trit, genuine source two physical work tapes and source input movement. Verified live-prefix correspondence, actual source output decomposition into complete prefix plus pending symbol, earliest terminal and exact final header or field.
- PaperIIPCMPairTransforms.lean: header_total and field_total give real TotalRaw sources with uniform fixed ordinary polynomial stopping bound at any larger physical horizon, for every WRep f.
- PaperIIPCMTotalSerial.lean: verified bidirectional practical interface between TotalRaw and the independent SourceModel native Routine world. Convert a TotalRaw source to a genuine legal SourceModel.Routine with coeff 1, certified actual native stopping trajectory and exact raw value. Actual serial compiler SourceSerialRun/SourceSerialPlus (bridge755 C1049) supplies true physical two-work reset/reuse and preserves appended output. For normalized source exponents d,e, target pure polynomial degree max(d,e)+7 absorbs the serial coefficient 52 and both clocks; actual native append closure returns TotalRaw. Conversely any TotalRaw (mark(f)) gives WRep f via exact ordinary parser/clock and genuine terminal freeze. No hidden generic FP axiom.
- PaperIIPCMPairFull.lean: actual header source f, actual logical field source f (run separately under its genuine bound), actual normalized g with a single final marker. Real serial concatenation and physical reset compile the three actual phases into one native source. Exact equality to RawParser.pairEncode and pairRaw. This intentionally recomputes f for the header and field, a valid fixed polynomial overhead.
- PaperIIPCMRemaining1050.lean: ten of sixteen named native kernels are implemented. Six remain explicit: wordComp, boolComp, verify, table, permit, produce. The PCM LCC implication remains conditional on those and PCM; no arithmetic endpoint or P-versus-NP claim.

## Additional source closure

PaperIIPCMBooleanClosure.lean proves unrestricted actual Boolean complement and disjunction. Complement uses the C1047 exact-clock stopped source (including true default rejection on malformed source/timeout), then one true native terminal handler flips its result. It is not direct swapping of accept/reject while ignoring timeout. Disjunction follows by actual complement/conjunction. appendWord is unrestricted logical WRep concatenation, using actual field transform to remove only f's final marker, normalized g's single marked output, and actual serial reset/append.

## Next composition groundwork — checked actual virtual input

PaperIIPCMVirtualInput.lean proves a genuine full prefix simulation of any two-work native search source on a supplied internally generated raw input word. The physical external input head is not used as an oracle for the generated input and is left stationary. A full native five-work source uses:
1. data track (sentinels trit 0, false/true trits 1/2);
2. synchronized separate boundary track (left sentinel 1, right sentinel 2, interior 0);
3-4. both source genuine work tapes;
5. true buffered append output.

input_symbol proves exact native scanned input alphabet correspondence for all four input symbols; move_correct proves exact physical right-sentinel clamping and left natural clipping; step_virtual gives actual single transition simulation; virtual_prefix proves whole native run prefix and terminal freeze, actual source work shape and append history at every prefix ≤ T. This does not yet generate or reset those tracks or link first source f to second source g. It is the main actual local/prefix kernel of future wordComp and boolComp. Next: generate both tracks from actual f marked output (strip final source marker; set explicit left/right sentinels), reset two reused physical source work tapes, link f and g phases, and prove composed degree then existing packed two-work/drain wrapper.

## Native finite controls

PaperIIPCMPairControls.lean evaluates actual small 36-row search tables, including a source with silent no-append transitions, source logical [true,false,true] plus its true marker, and source empty logical field. Results respectively header [true,true,true,false], field [true,false,true], empty-header [false], empty-field []. All exact. These are actual delay program controls, not claims of practical evaluation of the huge whole-program serial compiler.

## Verification

Eight new source modules, 22 standard theorem axiom print lines and four native control outputs. Pinned Lean 4.26.0 and pinned Mathlib, prior source files unchanged. Dependency on bridge755 verified SourceSerialPlus/SourceSerialRun and prior Grammar modules requires their existing verified olean search path in the aggregate replay. All new modules individually compile clean, ordinary propext, Classical.choice, Quot.sound only, no sorryAx/error/warnings. Frozen hashes in separate manifest; per-module replay output supplied. No external novelty or full theorem proof claimed.
