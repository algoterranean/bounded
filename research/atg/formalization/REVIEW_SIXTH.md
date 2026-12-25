# Independent sixth-pass Lean and proof-scope review

The new circuit/field supporting modules below are my own implementation;
their source, theorem statements and clean independent pinned replay are
provided, not claimed as independent human peer review. Other new
manuscript and research modules reviewed separately from their authors.
This is not a completed formalization of any whole manuscript; conventional
P≠NP-alone PV1 nonproof of original fixed quadratic SAT remains open.

## Verification result
**PASS:** 58 source modules, 1213 theorem declarations: 745 manuscript-core
(I256/II189/III300) +468 supporting/research including GrammarBounded9 and
F5 geometry46. These are declarations, not completed manuscript-level
theorems. Independent pinned Lean 4.26.0 replay of 52-module baseline and
six remaining targeted frozen modules, repeating Degree and BilinearPath
as dependencies, together exactly final verify_sixthpass.sh list.
1207 actual dependency reports, 1172 unique names; exclusively
propext, Classical.choice, Quot.sound or none. Some earlier modules do not
print every declaration; all compiled without errors. Source scan after
comment stripping found no admissions or custom axioms. Minor unused
simp/sequence-focus lint in existing and grammar modules does not affect
proof kernels. Full independent output and source SHA/count list:
SIXTH_PASS_AUDIT.txt.

## Actual variable-input circuit closure and finite field approximation
BoundedCircuitComposition (38 checked theorem declarations) closes the
earlier fixed-number/fixed-length gap at the level of an individual
finite old-language operator. Literal gate tree substitution explicitly
uses previous source gate circuits, with exact ordinary semantics, depth
addition, and common fan bound. Numeric finite tuple cases enumerate
every candidate value in 0..B with actual one-hot input words, not
hardwired advice for variable input. Canonical string length tag computes
from padded bits (empty, or true last bit, no later true) and is proved
exact on every canonical string of declared upper bound B. Scoped formula,
minimum selector with default zero, and comprehension bit compile with
variable numerical and length inputs, with explicit symbolic polynomial
fan bounds and fixed syntax-dependent depth. Composed operations link
actual prior circuit outputs for numeric and string inputs in one source
world, using literal substitution on augmented source slots, not an
external oracle. Literal nodeCount counts repeated subtrees and satisfies
(fanin+1)^(depth+1). For selector/comprehension output candidates w the
degree/fan expressions charge B+w; in polynomial applications w must be
within the precharged polynomial output bound, false outside. For
comprehension, raw padded bits are computed (canonical trimming preserves
bits by previous theorem). Source circuits R are fixed at the scale,
not allowed to depend on realized input. This is not yet a fully defined
countable resource grammar closed under the extra modular/trace grants,
an exact separated hull or target-independent proof.

FiniteFieldChecks (10 theorem declarations and two explicit equivalence
definitions) is an actual finite-field randomized wide-OR kernel.
For fixed input vector with nonzero chosen pivot b and n tail coordinates,
coefficient head uniquely determined by any desired dot-product value
and arbitrary tail coefficients. Fiber cardinal exact, product over r
independent trials exact, failure count (p^n)^r multiplied by p^r equals
total number of samples; hence failure fraction p^(-r). Actual polynomial
in Mathlib MvPolynomial is 1-product_i(1-L_i^(p-1)), evaluated exactly
at the actual vector (not a boolean abstraction), total degree ≤r(p−1).
Zero or nonzero check detected by Fermat's identity; true nonzero vector
may be reindexed to chosen pivot ordinary fact (no general coordinate
permutation theorem here). No full circuit approximation union bound,
opposite-prime MOD lower bound, or resource hull omission proved here.

## Prose direct SAT result L1028
PASS as stated. Fixed actual A,B,F and c.e. A-positive promise D with
genuine A→B,F reductions. A-hard relative B means no actual polynomial
transform from all valid B witnesses to A. Equivalent finite-portfolios
same-witness failure on arbitrarily long inputs: common checked portfolio,
finite short A-positive hardwire handles exceptions. All P_h (every B witness
maps to F) and Q_t (every B,F pair maps to A) are recursive finite exhaustive
tests, not P guards. If one positive test slice is still A-hard relative B,
actual c.e. hard promise restriction resolves the coatom clause. Otherwise
each test slice B-easy; a finite union B-easy via tested finite portfolio.
Absence of a suitable late x avoiding all tested slices and having one B
witness failing all tested A-from-B routines would make complement
B-easy as well, hence D B-easy contradiction. Therefore effective sparse
strictly length-increasing sequence D' recursive and every fixed proposed
B→F, B∨F→A transform fails at every sufficiently late D' input; any
nonprincipal P-type guard intersects those actual counterexample inputs.
Strict B<B∨F<A genuine. Hard B witness can be chosen by actual finite
intersection, even full previous U if all sufficiently late points admit
the portfolio-defeating witness; not arbitrary B witness hard. Effective
nested resolving hard refinement choice yields recursive sparse D* by
same actual diagonal, preserving each fixed selected clause eventually and
coatom for every old proof-selected F_i. Semantic existence of choices
does not imply a recursive sequence: A-hardness of c.e. promise has
actual ∀routine∃counterexample arithmetical Π2 condition. No actual
resolution of all choices, no coatom or total decision from P≠NP alone.

## New manuscript cores (independent scope review)
Paper I DynamicProof (38): exact fixed address extraction from actual
contiguous packed fields, literal row shape formula standard semantics,
one-hot and two-bit trit decoding, local shape transport from genuine
packed row, reconstruction of every shape-valid row. No premise that a
shape-valid row is a correct transition. Remaining whole initial/live/
terminal recurrence ↔ checkPackedTrace, exact fixed-budget CNF prefix
and genuine witness maps, whole SAT separation.
Paper II Loader (37): actual two-work-tape native decision table
serializes literal loader writes from true initial origin, n literal
loading moves and actual word trits into work tape, valid shifted
continuation state numbering, checked parser, genuine continuation
trajectory under actual loaded configuration, exact first-terminal
composition n+t with same verdict and genuine packed trace, code and
clock resource bounds. This proves a concrete subroutine compiler but
does not compile the whole fair-list decision algorithm or replace
present LCC/totalRoutine premises by ordinary P≠NP.
Paper III ModEntail(29) and ModTheory(15): actual same-environment guard
and comprehension-built carry word, combine word, divisor projection.
Product and prime-power equivalences semantic over actual V0 plus
explicit independently standard-true universally bounded old-language
matrices; no blanket proof of these in bare V0. Actual positive
existential-string MOD formula, free parameters are universally tested
for satisfaction. Correct standard canonical prefix exists within
linear ((r+1)m+1) bound; actual cut via bounded witness transfer.
Both actual canonical standard and polynomial cut models satisfy
literal TV0+all fixed positive moduli simultaneously, plus true bounded
base. Model satisfaction does not prove TV0 ⊢ MOD_m, nor proper
resource-stage lower. Guard may be any common numerical environment
predicate, actual bitlength syntax/equivalence remains.

## Actual focused F5 geometry
PASS, standard kernel scope. FivePowerDegree uses actual LTE valuation
v2(5^d-1)=2+v2(d), primitive constants 2 and 3 of order exactly 4,
and multiplicative order lemma for a root of X^(2^n)=a:
order exactly 2^(n+2). Actual finite field cardinal 5^d then order
divides 5^d-1, hence 2^n divides d, with d>0 yielding lower. Not a
statement about unverified field symbol codes.
FivePowerQuotient extends to every actual positive-degree monogenic
F5 quotient even with reducible modulus: pick genuine irreducible
factor, map actual root into its quotient field, invoke degree lower
and factor degree ≤ original degree. A factor of the primitive binomial
therefore already has total degree, hence binomial irreducible. This
eliminates the need for an independently certified irreducibility
premise for the lower side. FivePowerPath joins checked all-field
homogeneous pure binary path↔root correspondence with F5 finite
field degree divisibility; actual sharp field is AdjoinRoot of
irreducible monic binomial with exact basis cardinal.
FiveFlatCode actual flat coefficient word one stored entry per lower
coefficient, implicit leading monic one, actual root polynomial
representative, quotient relation. Degree of modulus exactly stored
length; sharp lower and upper with literal binomial coefficient
word, even against reducible moduli. FiveSquaringRecord actual list
of complete n+1 squaring steps with explicit supplied polynomial
quotients, equality in genuine polynomial ring and final polynomial 2.
The quotient map removes multiple of actual modulus, induction gives
power equation; sharp lower retained, explicit concrete monomial rows,
zero quotients except final quotient 1, last scalar 2. This is a
substantial actual standard algebra/certificate result, not yet a
bounded old-language packed multiplication verifier, exact cut theorem
or P vs NP independence result.

## Literal indexed grammar
GrammarBounded (9): explicit J-indexed doubling-grammar rule relation in
literal bounded CYK syntax (not arbitrary grammar byte/record decoding).
Standard supplied table root/individual proper shorter spans exact via
actual induction and uniqueness; true marked acceptance equivalence.
Actual coordinate transfer to retained canonical cut, complete CYK
witness at visible length, exact cut_literal_P2 formula equivalence
without coordinate hypothesis. Important manuscript-specific bridge:
the literal acceptance body is now actually evaluated in the cut rather
than merely coordinate semantics. Still not arbitrary serialized grammar
decoder, general context-free pumping/nonregularity theorem formalized,
or whole paper theorem-level independence.
