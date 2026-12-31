# Z3451 — actual numeric concatenation and literal Val for the first physically appended negative-unit query

The same actual search history W has original input dimension n but
the query can contain a longer raw payload n+15. This role removes an
arbitrary semantic-query assumption on actual appended tapes.

- **AppendRead3451** (2 verified): corrected previously failed
  AppendRead3443, using actual arithmetic difference and full historical
  AppendFrame paid tape extraction. The numeric marked result is exactly
  concatenation of original payload F and append payload B, excluding
  the original marker (new marker at combined length). Uniqueness includes
  arbitrary internal lengths; no exterior finite scan. Namespace Z3443
  retained for compatibility, module source new.
- **TokenConcat3451** (4 verified): exact physical 3-bit token indices in
  arbitrary PA; concatenated original raw code stream equals literal
  appendStream3331, for any well-formed original block and a supplied
  encoded appended block. Raw marker/length derived. For SignedUnit3331
  on arbitrary internal variable and polarity, this gives the exact
  literal GlobalRawVerifier equivalence to original formula and
  matching assignment bit. The generic theorem needs correct physical
  code of the provided unit block; not arbitrary physical generation.
- **FirstClauseCode3451** (3 verified): every actual token of the first
  negative unit (variable 0) is one of [0,3,4,5,1] in the actual model;
  root firstClauseWord's literal physical bits 000 011 100 101 001 imply
  exact historical SignedUnit RawCodeI. Finite token cases justified by
  actual PA numeral injectivity/bounds. Word B exists with marked length
  16 and exact raw code; no code assumption for this first unit remains.
- **PhysicalConcat3451** (1 verified): actual marked numeric query
  readback from the two physical raw ranges, independently of scratch
  state/head position, so wiping/rewinding does not alter its semantics.
- **FirstChild3451** (3 verified): actual literal child Val for every
  assignment at any such physical tape, and in particular an actual
  sealed AppendFrame: original Val and variable0=false iff decoded
  child Val. Requires original grammatical head/maximum (not SAT),
  matching physical input dimension and exact first 15 bits, paid
  endpoint for frame adapter. Child has genuine historical marked head,
  numeric length n+16, and unique readback from W. Source decision
  correctness/termination still not inferred.

- **ClearChild3451** (1 verified): exact same literal child Val after
  scratch wipe and query rewind (actual ClearFrame, arbitrary row incl
  source call entry), via root full paid physical tape theorem.

- **FirstCallChild3451** (1 verified): actual source core entry state67
  from same physical W state28, exact actual firstCallTime, using checked
  A3449 actualFirstCall with paid horizon. The decoded child is unique
  and its historical Val equals original Val and false variable0. The
  required original head, grammar and maximum concern original input,
  not any pre-assumed source decision outcome.

- **UnitGrammar3451** (1 verified): for every in-width signed unit
  with its actual raw code, concatenated numeric child preserves the
  same original grammar maximum and is itself grammatical, without
  requiring any satisfying assignment. This supports repeat rounds.

Native controls use the original Rect/IndexedKernel and real wrapper
physical steps through its first call_start. 54 legal positive-width
formulas (including contradictory units) with max names 0..5; exact
8,265 physical query bits and marked numeric equality; exhaustive 1,134
original raw verifier checks for all assignments, 143 child accepts and
991 rejects. 50,482 actual physical transitions. Test includes scratch
clear, actual query head, right marker and no premature output.

Final 16 clean Lean principal checks, only
propext/Classical.choice/Quot.sound, no sorryAx. Additional pending late
prior uncounted GrammarRound3451
source replay excluded unless clean and resealed. Whole W_e solver,
semantic native core call, repeated greedy rounds, and conventional D
transfer remain open.
