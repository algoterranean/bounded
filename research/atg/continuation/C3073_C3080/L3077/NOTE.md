# L3077 — actual arbitrary PA-model unary literal frames

Continue the historical fixed exhaustive native SAT machine, not a new
parser. All constructions use literal PA comprehension in arbitrary
models, actual original rank header and physical frame grammar.

## Verified results

* RewindAnyGrid3077/RewindAnyCore3077: generalized actual packed
  rewind frame grid and full native physical transition for arbitrary
  live finite state and specified hold-input register.
* LiteralRewStep3077/LiteralRewRun3077: exact original state 7/8
  rewind action. Nonblank assignment digit moves work left and
  preserves the digit; origin blank exits to base clause state 24/31.
  One W for all internal rewind indices, including nonstandard ones,
  and the exact terminal row.
* TokenGrid3077: four arbitrary consecutive physical rows in one W
  through literal comprehension and raw row splicing.
* SignEnd3077: exact actual sign token 010/011 (selected polarity)
  reads blank origin, enters literal mode; actual terminator 101 reads
  the represented assignment at internal index a, with exact linked
  truth and state 7/8 storing old clause satisfaction OR literal truth.
  Two finite metadata equalities are axiom-free. SignEndFrames3077
  provides the local original dynamic-step proofs on any single W
  satisfying the exact four frames, allowing same-W replay.
* FourSlices3077: four physical frame intervals combined at arbitrary
  internal boundaries; no rank-header or row-content loss.
* LiteralGrid3077: actual one W covers the entire sign, arbitrary
  unary-name scan (a+1 strokes, not host-side finite iteration),
  terminator, rewind and return to the correct clause state, with
  full exact assignment tape linkage, all inactive tape and one-hot
  field rules. Its single W carries the correct rank header and the
  native static formula. Literal spelling and step validity are
  separate from frame construction.

The main remaining work is to chain successive arbitrary literals
and clauses according to the actual grammar, assemble raw Val
equivalence, and use actual assignment trial/restart/overflow
transitions to verify the entire physical history. These checks
are model-level components; **not** a proof of full PA W, ordinary D,
or PA independence. No BRCP/PaidEscape or replacement native machine.

## Final exact integrated run

LiteralSteps3077 checks all actual 100-token dynStep transitions on
the fused W, including the final stroke to the terminator frame.
LiteralRun3077 now proves actual sign, every internal stroke, end
token, every internal rewind step and origin exit **on the same W**.
The parameters a,j may be arbitrary PA-model elements. The hypothesis
states the raw input bits explicitly (sign 010/011, a+1 tokens 100,
terminal 101), appropriately bounded by n, and states the truth value
of the actual represented assignment bit a. The conclusion includes
all physical frames and exact literal original dynStep, preserving
assignment and returning to the clause-parser state corresponding to
sat OR (val==pos). This is a full native literal evaluation lemma,
still not an arbitrary clause or complete CNF parser theorem.

Replay from checkout root with:

```sh
bash research/atg/continuation/C3073_C3080/L3077/replay.sh RewindAnyGrid3077 RewindAnyCore3077 LiteralRewStep3077 LiteralRewRun3077 TokenGrid3077 SignEnd3077 FourSlices3077 SignEndFrames3077 LiteralGrid3077 LiteralSteps3077 LiteralRun3077
```

Final author replay: 20 clean principal axiom audits, 2 axiom-free.
No sorryAx. Prior checked archive dependencies retained as recorded
by replay.sh; object-hashes records each local output.
