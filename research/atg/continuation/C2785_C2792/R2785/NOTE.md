# R2785 — nonstandard-code ordinary decision in the unary FP hull

No BRCP/variants, no growth markers or paid-totality assumptions.
This gives exact criteria and a conditional restriction on native
solver families, not a new unrestricted independence result.

Let b=[b_m], b_m canonical unary m, and K={ [f(b_m)] :
f standard FP } inside the standard nonprincipal ultrapower M.
As ROOT2783, K satisfies all true universal-open FP axioms U.
Take D as ordinary actual two-sided terminal decision, with
some represented e,u, all valid marked F having a genuine
checked first terminal and capped clock, whose YES sign has
a represented actual satisfying assignment and NO sign has
none. Where the matrix uses challenge-dependent records,
ordinary deterministic first-terminal uniqueness gives the
same this-sign requirement (one actual genuine first sign;
each represented positive challenge must refute a NO).
This note assumes the exact historical supplied-checker
presentation; no transfer merely by standard truth equivalence.
Malformed inputs can receive immediate parser NO.

## 1. Eliminate arbitrary degree choice in K

If K satisfies D at e=f(b), u=g(b), then it satisfies D for
the SAME e with u=b (degree m+1 in the convention |u|+1).
For each represented raw F, some represented actual terminal
certificate c=h(b) has physical size polynomial(m); its unary
elapsed tau is at most its length, so tau<=poly(m)<=2^(m+1)
eventually. Thus the original true first terminal run already
has elapsed <= (rawLength+2)^(m+1). Simulate that same
literal code on that same F with a fixed polynomial(m) timeout
chosen for the particular generator h, reproduce its actual
first history and construct the real capped clock at degree m+1.
On exceptional coordinates return dummy. This is one standard
FP generator of the recapped record, not an implication
requiring availability of the full deadline. Sign and actual
YES witness are unchanged. Lean Recap2785 verifies historically
exact two-sign proof recapping and physical size. No need to
recompile e or prove it standard, and no requirement K initial.

## 2. Exact seeded-algorithm criterion

Ordinary D holds in K iff there is one uniform ordinary
deterministic program A taking input (1^m,F) with the following
properties, with respect to the chosen ultrafilter:

(a) For every fixed FP generator f of represented legal F,
on a large set A(1^m,f(1^m)) has an actual first terminal
of elapsed at most m^C, for some standard C possibly
depending on f. All outputs are actual signs.

(b) For each such f the eventual-ultrafilter terminal sign is
YES iff some fixed FP generator g satisfies
Val(f(1^m),g(1^m)) on a large set. (The sign exists by (a)
and ultrafilter dichotomy; not a simultaneous pointwise
classification of every coordinate.) Equivalently all represented
positive challenges reject an eventual NO, and a YES has one
represented verifying witness.

Forward: read e_m=f_e(1^m), simulate it on F; each represented
first terminal certificate supplies a polynomial(m) elapsed
bound, and ordinary fixed universal simulation introduces
only polynomial overhead. The native decisions satisfy (b)
by correctness in K. A need not be globally total on ordinary
input pairs not named by f and the ultrafilter.

Reverse: compile one fixed interpreter of A with a literal
unary seed loader m into the actual native table (standard
polynomial-overhead compilation as D624); table code e_m
is one FP function of 1^m, can write its own fixed seed
internally, and actual external input remains raw F alone.
For each f, (a) supplies a fixed polynomial timeout for
simulating actual e_m with genuine first histories and capped
W at degree m+1; the resulting FP record generator gives
actual retained histories. (b) gives both correct signs in K.
This shows exactly what nonstandard code adds: the ability
to depend on its seed through a uniform code generator.
No exterior polynomial bound common to all f or in raw |F|
alone, and no arbitrary nonuniform advice.

## 3. Exact parameterized refutation-system criterion

Extending Z2779's standard CR iff, D holds in K iff there
exists ONE fixed ordinary FP verifier R(m,F,z) with binary
or unary seed field (use actual b as parameter) such that

    K |= forall F,z,a [R(b,F,z) -> !Val(F,a)]
    K |= forall legal F [(forall a !Val(F,a)) ->
                           exists z R(b,F,z)].

R is an internally sound and complete refutation predicate,
not required globally sound in the ambient standard structure.
The formulas are in the actual FP language and their truth
is relative to K. This is a characterization, not an extra
assumption adopted to construct a model.

Forward: R computes e_m=f_e(b_m) and checks z as an actual
first NO terminal of e_m on F at canonical degree m+1
(or checks just the real first NO chronology and then relies
on uniqueness with D's checked terminal). This is ordinary
FP in supplied strings, using the original actual check.
Section 1 supplies completeness for internal negatives.
Deterministic chronological uniqueness combined with D
gives internal soundness even if e_m is ambient wrong.

Reverse: use one fixed seeded Levin program, dovetailing all
ordinary binary programs on raw F. Check emitted marked
signed certificates by Val on YES, R(m,F,z) on NO; actually
retain the accepted sign and certificate in a designated
delimited track before halting (polynomial overhead).
Compile unary m into a real legal table by the fixed
loader/interpreter above. For any represented legal F,
internal classical cases and the stated completeness
supply a represented signed certificate z=g(b). A program
with binary m literal of O(log m) bits generates g(b_m)
in poly(m), so length-stratified Levin search halts by
poly(m) on a large set, as D2778. Crucially the FIRST
accepted certificate, even if not the selected z, can
be read from the authentic run and reconstructed by a
fixed polynomial(m) simulation generator. Therefore it
belongs to K, and cannot have the opposite sign, by
the stated INTERNAL soundness (and actual Val on YES).
This is enough even if R accepts ambient false-negative
certificates for omitted satisfiable inputs. The retained
certificate also supplies a real represented YES witness.
The actual short history and cap at degree m+1 are FP
generable. Thus genuine D holds on all represented inputs.

This characterization identifies why the standard-code
Cook-Reckhow criterion cannot automatically apply:
the seed-indexed R can be ambient unsound while remaining
internally sound. A certificate race checking R without
retaining/simulating its accepted certificate would not
justify the sign argument. No global proof-system soundness
or completeness is imported by standard truth equivalence.

## 4. Conditional ambient-unsoundness necessity, with fixed counterexample

Use ROOT2783's explicit omitted-witness K under NE∩coNE
not contained in E. This is a familiar but independently
unproved complexity separation; not known from P!=NP or
ordinary OWF. ROOT builds one fixed F*=f*(b) from a
paired-verifier hard language that is ambient SAT but has
no represented satisfying assignment. Therefore ANY D
witness code e=f_e(b), even nonstandard, must produce a
real retained NO record on F*. By Los the actual e_m are
wrong on the ordinary satisfiable F*_m at an ultrafilter-
large set of coordinates. The counterexample F* is chosen
before the candidate code family! The accepted NO record
has one FP generator; the omitted ambient witness does
not. Equivalently every R in §3 must accept some actual
false negative on these coordinates.

Thus this K excludes not only every fixed standard code
(Z2779/ROOT2783), but every seed-varying family whose
ambient standard soundness holds on a large set:
for instance families output by any compiler with an
actual uniform external correctness theorem (or any
family with genuinely sound solver-soundness certificates
on a large set). No common polynomial runtime is needed.
More weakly, soundness only on this single FP-generated
F*_m suffices to rule out such a code. A correct native
algorithm on ordinary inputs for each fixed parameter
necessarily falls into this excluded class. Nevertheless
D may be witnessed by an ambient-unsound family; internal
truth need not agree about F*. Thus NE∩coNE⊄E alone
does NOT establish ordinary D nonproof or independence.

A naive self-referential Cook formula asserting that the
seeded solver outputs NO on itself by m^k can defeat
a timely run below that chosen cap, given true actual
trace/witness reconstruction, but formula size grows
with k. The exact local criterion allows its runtime
exponent to depend on that very formula generator.
Choosing k after seeing that exponent changes the
generator, so no diagonal contradiction follows without
new uniform bounds. This is not a claim that arbitrary
PV proofs normalize to a fixed search exponent.

## 5. Verification and scope

Recap2785.lean imports historical PaperIIPCMSizeSynthesis
and validates actual native decision_sound → make_terminal_cert
at any new positive unary degree d with tau<=2^d, preserving
same machine and sign, plus physical canonical decision record
size (actual one-hot rectangle and trace budget). InternalProof2785
checks internal signed-race correctness, signed existence from
negative completeness, and the actual logical omitted-witness
ambient-unsoundness witness. Five clean Lean prints, one
axiom-free, no sorryAx. The seed-loader universal-machine
compiler/time overhead, substructure argument and theorem
equivalences are external proofs, not new complete machine
code or formalization of nonstandard model theory. R2785
does not prove existence of such a parameterized R or
exclude every such R under familiar assumptions. No paid
marker or BRCP/coverage construction. No novelty claim.
