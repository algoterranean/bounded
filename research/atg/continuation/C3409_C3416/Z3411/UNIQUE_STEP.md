# Additional actual deterministic search step, same horizon

SearchUniqueFields3411 (5), SearchUniqueOut3411 (1) and
SearchStepUnique3411 (2) are all fresh clean. Arbitrary PA model with
two genuine search grids W,V at same q,b,n,T and same e,F. When the
current row field bits agree, both current and successor shapes and
both sStep hold, and the two rank prefixes satisfy actual RankLocal3229,
then all successor row field bits agree (state, input head, work heads,
both work-cell bits, output length, every output payload bit).

Proof: previous state, input head, input trit and work read trits
uniquely determine the same physical code row. Pair uniqueness fixes
all actions and actual movement. Destination rank bits of the same
code agree in the two distinct history prefixes by rankCopies3237;
rankInject3229 makes the destination equal. Output old length agrees
by the hot lanes, action trit is the same; silent preserves length,
emit increments length and sets old payload slot. Earlier payload
copies are equal, later tail is zero. Terminal branch uses actual
raw frozen-row bit equality of each separate history and the
SearchSame relation, without requiring raw unclassified offset
equality across histories.

This is local same-horizon determinism, not yet full trace
induction, cross-horizon/cropped history equality, or proof of W_e
semantics or timing. Three modules in order SearchUniqueFields3411,
SearchUniqueOut3411, SearchStepUnique3411 after checked SearchStepKeep3411.
Eight new printed checks, standard axioms only, zero axiom-free.
