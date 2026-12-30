# L3109 — composed actual literal-owner schedule and physical phase uniqueness

* OwnerApps3109 supplies capture-avoiding arbitrary arithmetic term
  application for actual historical ClauseGrammarI and native
  literal phase graph.
* LiteralOwner3109 composes all the exact L3101 predicates into a
  single actual literal PA row selector: existential owner clause
  start/length and literal start/name/polarity, exact beta chronology
  τ(start+i), exact prior clause hit, actual sign and linked assignment
  truth, then the native physical phase graph with the correct finite
  control base and rewind state. No external finite literal list and
  no arbitrary guessed state sequence. The source grammar and
  eight local Boolean combinations are checked on the actual PA
  model. This selects literal rows for arbitrary owner locations;
  delimiter and EOF rows still need separate selector.
* PhaseUniq3109: phase-tag characterization, bounds, functionality and
  coverage of the exact three-row native phase graph.
* LiteralBounds3109, LiteralUnique3109, LiteralCover3109: half-open
  full unary-literal phase interval is bounded by exact sign,
  stroke, end, rewind chronology; within stroke band quotient and
  remainder of arbitrary internal elapsed time recover unique stroke
  index and phase. Across all four bands each row has exactly one
  state and pair of heads and every internal elapsed row is covered.
* ClauseLength3109: actual raw clause has exactly one closing
  delimiter, hence same-start clause windows have uniquely determined
  length. Complements earlier disjointness theorem.

The remaining construction is global owner/phase selector
functionality across all literals, actual delimiter+EOF branch,
whole grammar coverage and native dynStep/shape/Val replay. These
components do not establish full PA W/D or independence.

OwnerTime3109 verified: the exact end token of a literal yields its
physical exclusive endpoint τ(next); distinct actual literal owners'
token intervals are strictly ordered/disjoint across clauses and
within the same clause, and τ is monotone on supported indices. These
lemmas supply the global uniqueness argument without an assumed list
of parser descriptors.

Final exact endpoints:
* OwnerUnique3109 proves the composed literal-owner relation is
  functional across **every** raw clause and literal location in the
  original input. Distinct token owners cannot occupy a common physical
  row by the τ interval argument; equal owner starts determine the
  clause length, literal name, polarity, prefix hit and assignment
  truth, and the local phase graph is unique.
* OwnerPacked3109 invokes actual ScheduleGrid3085 with that exact
  arithmetic graph and functionality to produce **one actual physical
  marked native W** whose rows represent all literal phases of all raw
  clauses, including nonstandard internal clause and literal indices.
  Preserves actual linked assignment, rank header and native static
  acceptance. It covers every row of each literal half-open interval
  when its physical row lies in the supplied time extent. Delimiter
  rows, shared endpoint transitions, first failed clause and terminal
  branch are not yet integrated; not a full parser/trial theorem.

Replay from repository root:
```sh
bash research/atg/continuation/C3105_C3112/L3109/replay.sh OwnerApps3109 LiteralOwner3109 PhaseUniq3109 LiteralBounds3109 LiteralUnique3109 LiteralCover3109 ClauseLength3109 OwnerTime3109 OwnerUnique3109 OwnerPacked3109
```

Final 20 clean principal axiom audits, zero axiom-free, no sorryAx.
