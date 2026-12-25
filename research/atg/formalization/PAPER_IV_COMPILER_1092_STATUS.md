# C1092 direct native compiler template and CNF source scan

Seven new modules, 52 named theorem records, owner replay clean.
All earlier exact sources untouched.

- CompilerCNFRows1092: actual unary guard and gate equation stream,
  strictly prior rows and output chart offset preserved. The clauses use
  exactly eight finite truth patterns per gate. rawCNFClauses_exact establishes
  equality of all generated clauses with existing typed circuitCNF.
- CompilerCNFEmit1092: actual unary literal tokens (address doubled plus
  polarity), sequential literal token worker, fixed-width binary pack, unary
  variable and clause headers. emitSource_exact is exactly existing
  circuitSourceBits, and emitSource_cost charges scan, finite truth-pattern
  dispatch, source-token traversal and packing with explicit polynomial
  bound in input/gate count.
- CompilerFieldRecords1092: explicit raw field enumeration by unary-address
  counter and fixed finite symbol list. rawFields_exact and fieldListCost_bound.
- CompilerLayerEmit1092: actual fixed transition-table records, raw local
  action generation (pop via strip, push via cons/tail, state and head tags),
  literal transition-row OR expression generation. emitLayer_exact and
  emitLayer_cost count row scan/copy at fixed unary width.
- CompilerTemplate1092: all actual raw fields traversed; serial raw-record
  reference scan, literal expression tree generation and ordinary compiler.
  stepTemplateActual_exact equals previous typed stepFamily raw descriptor.
  stepTemplateActual_cost includes field generation and every transition
  expression construction.
- CompilerInitActual1092: actual self-delimiting input prefix doubling,
  unary field initialization via direct raw tags, and serial prefix/witness
  index inspection. initTemplateActual_exact and initTemplateActual_cost.
- CompilerActual1092: fullRawActual uses those actual direct templates,
  repeats the transition compiler and selects final output via raw field
  token scan. fullRawActual_exact and fullRawActual_cost.
  Bound is prior compileBudget plus
  300*(n+B+4)^2+20*(n+1)^2+F*(1+(4*n+1)*20*(n+B+6)).
  All actual stage inputs are raw generated data; no precompiled template
  is supplied. Fixed native verifier transition table is a constant
  as it should be for complexity reductions.

Measured scan/copy budget is not itself the physical PNP TM step count.
The program definitions traverse structured finite records/lists; mapping
every logical worker to physical finite tape orchestration remains separate.
Do not claim complete native polynomial-time reduction from these alone.
User-facing scope: complete actual extensional source/query pipeline,
measured polynomial scan protocol; no new separation or independence.
