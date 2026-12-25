# Paper I Cycle1048: exact ordinary verifier and physical native SAT machine

Seven pinned Lean 4.26.0 modules; 52 new named theorems; every axiom report is clean, ordinary Lean axioms only, no sorry or project-specific axioms.

## Ordinary marked verifier and full theory nonproof
PaperIOrdinaryVerifier (11): The previous literal RawLiteralI parameter is explicitly the *zero-based variable index*, not the unary stroke count. It requires stroke offsets 1…name+1 and terminator offset name+2. A maximum name cap therefore corresponds to cap+1 assignment data bits plus marker, exactly cap+2 physical bits, and accesses assignment bit name. There is no indexing shift. Prior std_actualRawParser_agreementI checks SAME raw marked assignment on the actual emitted common-cap word.

The old verifier's maxWitness requires one literal, so its only identified ordinary semantic discrepancy is the empty conjunction. The new ordinaryRawVerifierFormula adds precisely the branch where formula and assignment are both the one true physical marker, representing empty unmarked words. Nonempty words retain identical actual literal checks. Actual mRaw_nonempty proves the common modulo compiler emits a genuinely nonempty raw formula in bare V0; both ordinary_eval_nonempty and ordinary_sat_nonempty are pointwise model theorems. New literal OrdinaryUDecFormula and OrdinaryTDecFormula have the exact ordinary empty-case verifier and preserve native terminal/clock semantics. ordinary_actual_full_subpower_countermodel and ordinary_actual_full_subpower_nonproof establish their simultaneous countermodel and unprovability in the actual full single-prime subpower theory, reusing the *same* genuine terminal appointment family, not just the earlier negation. No full arbitrary marked-word grammar-to-executable parser theorem is claimed if not furnished by the separate source350 audit.

## Physical exhaustive native SAT candidate
PaperINativeSATCode (6): actual finite 66-live-state native decision code with one real ternary work tape and four physically blank tapes in the existing 972-row five-work-tape model. Fixed table generation and legality checked, exact marked parser success, actual step correspondence and clamp inertness checked. It initializes one false digit per raw input bit, executes 3-bit tokens physically, moves the assignment work head one cell per unary name stroke, reads value at literal end, rewinds to origin, remembers clause satisfaction in finite control, increments binary assignment on failed clause, accepts at outside EOF (including genuine empty conjunction), and rejects on assignment overflow. Invalid lexical token aborts with NO. This is genuine native code, not a chosen oracle result.

PaperINativeSATToken (6): every 3-bit token gets actual three consecutive native steps, first two write the unchanged work cell, third executes exact tokenFinish action. Input symbols and head displacement are literal; arbitrary prefix/suffix tokens and actual assignment tape supported.

PaperINativeSATTape (12): concrete tapeWord supports blank origin, exact 1/2 encoded bits and trailing blanks, actual input sentinel behavior, actual work-head rewind loop (states 2,7,8) and actual input reset to next trial start (state base0).

PaperINativeSATCarry (8): exact physical tape update, true-bit carry, false-bit increment, end blank reject, nextBits length preservation, and actual iteration to the next binary assignment with both heads reset or genuine NO on overflow.

PaperINativeSATInit (6): physical initialization from actual all-blank native initial configuration, writing false bits while scanning every raw input data bit, then rewinding both heads to start the first assignment of length |raw input|.

PaperINativeSATStroke (3): physical unary name scan executes precisely 3n native steps on n 100 stroke tokens, advancing the input head by 3n and assignment head by n without changing the assignment tape.

## Remaining obligations
The native fixed machine's complete literal/clause/formula correctness induction (including all raw grammar valid cases), exhaustive sequence coverage and terminal-history bridge still need to be glued together for all inputs. In particular the current machine's checked primitives do not yet constitute a complete kernel proof of unconditional standard truth of either UDec formulation. OrdinaryUDec/TD *positive nonprovability* is fully checked at the indicated full subpower theory using the separate actual countermodel theorem. Do not claim two-sided unconditional UDec formalization yet or P≠NP-only conventional independence in TV0/PV1.
