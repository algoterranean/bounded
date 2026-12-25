# C1088 — actual PNP.TM native verifier fixed-clock tableau and Boolean layered network

**Owner PASS:** seven new Lean modules, 63 proved theorem declarations, pinned Lean 4.26.0. All final sources compile. No preexisting source changed.

## Exact native simulation

The underlying machine is the actual frozen repository PNP.TM.TM n, with arbitrary fixed deterministic finite transition table, four tape symbols including the genuine nonblank marker, binary input, two distinct halts and exact write-then-move semantics. No external evaluation premise is supplied.

A fixed-width zipper row has the actual machine state and head symbol, and left/right arrays of Fin(B+1)→Option Symbol. Option.none is distinct from some blank: it records absence beyond the represented side list. Thus explicit trailing blank materialization is preserved, not silently identified. Local front/pop/push are exact finite array operations. advance reads the genuine machine transition; halted rows are fixed. advance_pack is an equality to the packed actual PNP.TM.step configuration, using only actual side bounds. pack_injective_bounded recovers exact configurations, not merely TapeEquiv.

For input word length ell and clock T, use B=ell+T, so every side list remains within B+1. The generated tableau has T+1 rows, initial pack from the actual initConfig, and local advance recurrence. valid_rows_unique proves any accepted tableau equals the independently generated rows. rows_native proves every row is exactly the packed native steps configuration; rows_native_unique_config recovers the actual configuration. Actual halt freezing and tableau_accept_iff give final accept exactly iff native acceptsIn.

The verifier takes fixed input x and exact d-bit witness (Fin d→Bool) via the original repository self-delimiting encodeSD x certWord. The fixed prefix is doubled input followed by 01, followed by raw witness bits. Actual input length is 2|x|+2+d. verifier_fixed_tableau proves a unique valid tableau, with final accept iff actual bounded acceptance. This counts one history per fixed witness, not arbitrary history multiplicities.

## Actual Boolean network

Every packed row is represented by literal one-hot fields: n+2 state bits, 4 head bits, 5 optional-symbol bits per side cell. Boolean update uses finite OR of running-state/head selector pairs q,s and the actual tm.transition q s, plus a frozen-halt mux. front/pop/push are exact Boolean formulas for next field. advance_bits_exact proves the entire Boolean row update commutes with actual packed advance. A concrete Expr layer (constants, previous-field variables, NOT, AND, OR) emits one expression per output field. layer_expr_exact proves its evaluated output is exact one-hot native update. The T-stage circuit retains previous-layer field references, not exponential expression substitution.

Initialization is likewise actual expressions on only the d witness bits: fixed prefix constants, binary witness input literal or its negation, explicit absent versus blank cells. init_layer_exact equals the actual packed initConfig. verifierCircuit is the fully specified layered network on fixed-width witness inputs and verifier_circuit_exact states its true output iff acceptsIn tm (encodeSD x certWord) T.

The literal emitted rowWord is injective, with exactly n+6+10(B+1) bits. Thus the Boolean representation of each exact packed row has no free padding. For B=2|x|+2+d+T, row field count s=n+6+10(B+1); each transition-field expression has ≤12+40n total AST nodes; total transition nodes ≤T*s*(12+40n); initial expressions ≤2*s. verifier_nodes_bound gives complete network size ≤2*s+T*s*(12+40n). This is polynomial in fixed states n, input and witness lengths, and declared clock; for fixed verifier with polynomial witness width/clock it is polynomial in input size. It counts AST nodes, already an upper bound on gates (leaves/constants included). No claim of a concrete flattened typed Program or its coordinate count reduction is made by this module family.

## Modules

- VerifierZipper1088 (8): exact optional-symbol zipper row, native local update, side bounds and bounded injectivity.
- VerifierTableau1088 (12): actual valid finite local row trace, unique, native configuration and accept exactness, fixed witness encodeSD input.
- VerifierBoolean1088 (10): genuine state/head transition-table selector, onehot next-row field update, exact semantics.
- VerifierExpr1088 (9): literal expression forest with previous-row references and evaluated field semantics.
- VerifierLayerBound1088 (11): actual polynomial expression gate/field bound, layered evaluator exact, native final accept.
- VerifierInitCircuit1088 (8): actual fixed-input/witness initial expression layer and exact complete verifierCircuit semantics.
- VerifierFiniteSize1088 (5): injective row-word encoding and full network size including initial expressions.

## Scope

No arbitrary supplied circuit evaluator or guessed trace. Actual single-tape verifier → exact unique finite tableau and actual polynomial-size layered Boolean network is complete. Root's separate counting bridge can use verifier_circuit_exact to count precisely accepting fixed-width certificates. The remaining adapter is concrete flattening of this layered expression forest into the repository typed acyclic Program and then existing geometric counting serialization. Native-to-geometric counting hardness is not claimed from this module alone. Nonstandard model implementation and closed proof-theoretic independence are separate issues.

Audit: all 63 theorem declarations checked with #print axioms and source SHA manifest. Owner cache /tmp/verifier1088.
