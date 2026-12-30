# G2436 — actual formed Sigma and partial-pack checker compiler

The previous cycle's Compiler interface is now proved from a much narrower
FixedCook endpoint. This does not establish the remaining native raw
Cook formula-generation/lift/project endpoint or the independent positive
SAT batch solver premise.

All arithmetic/logic here is built in the actual archived formed Code and
Term language. No unrestricted Boolean function or generic computability
closure is postulated.

## Checked components

* Majorants.lean: coverCode and coverTerm recursively replace length and
  right shifts by projections, and notation recursion by its actual formed
  bounding code. code_cover and term_cover prove the resulting term at
  componentwise larger inputs dominates the original. normal_bound_formed
  gives a formed native term for every translated normal witness bound
  (including paid powers of nested universal packs). native_majorants
  constructs a positive formed common bound from t and the actual child
  bound, proving both arbitrary bounded existential and sharply bounded
  universal requirements. No guessed polynomial or oracle.
* CheckArithmetic.lean: actual formed division, truncated subtraction,
  modulo, min, prefix lengths and paid digit extraction, using G2428's
  archived bisection construction. Exact numeric identities are checked.
* CheckHelpers.lean: actual Boolean operations, substitutions and an
  allT formed bounded universal checker using archived first-failure
  selection over a physical clock's **bit length**, not numerical value.
* NormalCheck.lean: normal_check_formed by structural recursion on
  Translated native Sigma grammar. The sharp base uses the actual native
  sharp checker; conjunction extracts both radix digits; disjunction
  selects the tag interval; bounded existential extracts value and
  witness; sharply bounded universal checks every paid witness slot via
  actual formed digit and bounded-search code. bounded_normal_check
  combines the resulting formed witness bound with actual check.
* PackCheck.lean: partialClock_exact constructs a prefix clock whose
  length is precisely min(|v|,|2*t+1|). partial_pack_formed proves exact
  actual formed partial pack verifier with parameter order (z,v,x_0,...),
  including z's exclusive bound M^min(...) and all child witness checks.
  No existence of a satisfying pack is assumed.
* CompilerReduction.lean: actualCompiler constructs every old Compiler
  field using the proved majorants and both actual checker forms.
  fullS2Cook proves literal Models(fullHull U).model S2PlusExtra with only
  the separate D : Solver (fullG U) and FixedCook remaining.
* LengthBound.lean: code_size_bound and term_size_bound prove a fixed
  polynomial in any dominating component bit length for every actual
  formed code/term. accepted_length_bound proves any accepted witness of
  the actual bounded checker has bit length <= (L+2)^k when every input
  component has at most L bits. This is the exact fixed-power padding
  interface for the physical Cook compiler.

## Remaining interface, exactly

FixedCook H D asks for each actual formed W : Term(n+1), q : Term(n+2)
with accepted witness w < evalTerm W input, and each represented n-tuple
x, a Strict H D whose standard test at m,v,w is equivalent to
evalTerm q (push w (push v (Env.at x m))) = 1. Strict needs actual fixed
raw query, represented lift and projection, and exact witness preservation.
L2437 is working on the formed-to-physical native checker and transformed
SD witness verifier, raw historical CNF tableau and represented generator
and lift/project. The above proof deliberately does not assert that these
last exact Cook maps compile.

The BRCP positive SAT batch solver D itself, with represented actual raw
terminal evidence, Val, and same-code verdict functionality, remains
separate. The result is not an end-to-end I3/U2 theorem absent these.

No archive edit, commit or push.

## Actual formed physical word reconstruction (additional G2436 result)

MarkedOutput.lean and MarkedList.lean provide the finite output assembly
requested by L2437. Given fixed formed presence and payload-bit query
codes and a formed physical bit-length clock, markedTerm uses actual
notation iteration. At step j, if present, it increases the current
marked payload by (1+b_j)*2^j. The accumulated state is bounded by
2^(j+1) even for arbitrary query responses, so the actual formed
recursion is uncapped. For a contiguous present region 0..L-1 followed
by absent indices through the clock, the output is exactly
2^L + decodeBits(word). Its binary representation is word ++ [true],
which preserves trailing zeros and distinguishes all finite raw words.
This supplies output-word assembly once actual formed physical presence
and bit query computations are established. It does not produce those
query computations for raw SAT or witness lifts by itself.

Final replay evidence: nine Lean modules compiled (55 theorem declarations
and 32 printed axiom audits), no sorryAx or custom axioms. MarkedList's
marked_output_rep directly proves represented full numerical advice output
from formed presence/bit queries holding on a large set.
