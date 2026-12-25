# C1090 actual scanned raw layer compiler

Six independently owner-replayed modules, 37 named theorems. The prior extensional
strict-prior verifier construction now has an explicit finite-token execution
of its entire repeated composition stage. Unary addresses are deliberate
(polynomial sized here) so there is no oracle for large arithmetic.

1. CompilerAddress: actual copy and concurrent prefix-strip scans, serial
   predecessor table lookup (consumes skipped row tokens), and address rewriting.
   Exact rewrite_operand and measured polynomial address scan.
2. CompilerBlock: literal tag dispatch (zero, one, copy, neg, xor, and),
   full raw row block rewrite and append replacing references to earlier layers;
   old_new_rows proves equality to all typed crossAppend gate rows.
3. CompilerLayer: literal output-selector remapping via same worker, raw family
   composition and conservative charge to copy old block; composeRaw_exact,
   composeRaw_cost.
4. CompilerRepeat: unary loop over T, exact entire raw native circuit output
   collection, verifierRaw_exact. verifierRaw_cost proves scan bound
   1+T*(60*(N+1)^3+1), where N=d+F+8F+(T+1)*4F*(12+40n);
   F=n+6+10*(2|x|+2+d+T+1) is actual verifier field list length.
5. CompilerPack: actual ripple-carry bit passes convert each unary token
   to the actual fixed-width binary register: packU_exact returns word W x
   with ticks W+1+x*(W+2), provided x<2^W.
6. CompilerGatePack: precise three fields of each existing raw gate descriptor,
   including zero padding of absent operands; sequential bit packing exact
   and polynomial pass bound for every bounded token field list.

The repeated composition result starts with supplied actual raw initial
and transition templates (definition invokes previous typed compilation to
construct them); their generation is NOT included in the measured time.
Whole-header/row serial stream assembly, final CNF emitter composition,
and physical finite PNP TM for all stages are not yet checked here. Thus
this is stronger than an output-size-only theorem, but is not a complete
native polynomial-time reduction theorem. No new independence result.

All six exact files compiled, 37/37 theorem axiom records, no sorryAx.
Restore after cloud reset exact 6519 manifest, 2071 research objects and
516 PNP objects validated, pinned Mathlib incl Hall and all 16 PDeriv
supplemental assets verified. No older source changed.
