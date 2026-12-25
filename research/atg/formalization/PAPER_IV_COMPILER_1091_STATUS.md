# C1091 actual raw native circuit compiler and exact serialized stream

Seven new Lean modules, sixty named theorem declarations, owner compile
PASS and each #print axioms record clean (no sorryAx). All old files unchanged.

- CompilerExpr1091: genuine raw unary-token recursive constant/variable/NOT/
  AND/OR compiler, exact strict-prior row list including literal append and
  shifted right operand. No need for a previously typed gate network to run.
- CompilerExprCost1091: measured per-node scan/append costs, polynomial
  expression compiler cost (size times 200(N+1)^3 where N bounds inputs and
  four times size).
- CompilerForest1091: actual forest output-selector remapping and row compiler
  for arbitrary finite expression families, exact to compiled typed family;
  explicit measured bound for all expression nodes.
- CompilerInit1091: actual sequential prefix scan, residual unary witness
  address, strict witness length check, and whole initial template compiler,
  exact to previous actual PNP initialized configuration circuit.
- CompilerStep1091: literal field-tag and unary index equality, sequential
  lookup of field reference, actual step expression renaming and raw template
  emitter exact to typed layer compiler. stepTemplate_cost counts that
  explicit scan and raw compilation; it does NOT count generation of the
  input Expr from layerExpr itself. That prior constructor traverses the
  finite actual transition table but its physical generation stays separate.
- CompilerSerialize1091: gate fields exactly canonical flat order via
  ofFn_mul and existing gateField_read. Header unary n,k, accept-output +1
  (chart convention), three fixed-width fields per gate all packed by
  explicit bit-pass compiler. serializeSingle_exact, serializeSingle_cost.
  fullRaw_exact and emitVerifierInput_exact literal integrated compiler
  and serialized raw circuit, starting from native machine fixed x, width d,
  clock T. emitted_native_query proves the exact actual existing total raw
  circuit reduction of emitted bytes is nativeQuery V x (no representation
  mismatch). This does not itself implement the binary-circuit-to-CNF worker
  (separate line).
- CompilerTotal1091: fullRaw_cost and emitVerifierInput_cost prove the
  explicit polynomial scan/pack-cost composition, with concrete nonnegative
  polynomial budgets in n,L,d,T,F,B,N, where B=2L+2+d+T,
  F=n+6+10(B+1), N=d+F+8F+(T+1)*4F*(12+40n).
  The cost counts the stated scan/pack program, but is not a PNP.TM
  native-runtime theorem; generating all unary field records, transition
  expression trees and machine orchestration must still be related to
  actual physical transitions.

Thus exact serialized circuit stream and raw standard query mapping now
closed, and measured expression/template/repeated-layer/field packing
algorithms covered. Do not infer native polynomial time solely from this
scan-count model. No new complexity separation or independence theorem.
