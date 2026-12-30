# R2889 — algebraic proof-bearing seed extraction strictly beyond literal Resolution

No BRCP, variants, paid markers, unary hull or replacement D.
We apply an existing strong feasible interpolation theorem to
the actual R2881 shared-seed KPT interface and demonstrate a
guarded cubic parity family where sparse PC certificate is
polynomial but the exact same literal Resolution certificate
is exponentially large. This is a genuine structural benefit
of algebraic proof source, not automatic arbitrary PV proof
normalization or ordinary PNP independence.

## 1. Stronger theorem than fixed-degree extraction: prior art

[Tuomas Hakoniemi, Feasible Interpolation for Polynomial
Calculus and Sums-Of-Squares, ICALP2020, Theorems 3 and 5]
(https://drops.dagstuhl.de/storage/00lipics/lipics-vol168-icalp2020/LIPIcs.ICALP.2020.63/LIPIcs.ICALP.2020.63.pdf)
shows the following precise strong result: for **any finite field**
and explicit PC refutation of P(x,u)∪Q(y,u) (x,y,u disjoint
variable blocks), given an assignment to shared u, a deterministic
algorithm outputs a PC refutation of one restricted side in time
polynomial in the explicit input bit size. No bounded-degree
requirement. For SOS there is related Theorem 13 with Boolean
axioms and explicit bit proof, not arithmetic circuits with
unpaid coefficient expansion. We use PC Theorem5 here.
For degree restriction, the disjoint-union same-degree
preservation theorem is even known and Lean-formalized in
[CslibFrontier DisjointConjunction]
(https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/Algebraic/PolynomialCalculus/DisjointConjunction.html),
citing ABSRW02 and dRGN+21; no novelty claim for either
interpolation or the degree theorem.

**Actual application to R2881.** Form U_s(A) with shared
seed variables and the m-bit difference selector grammar.
Arithmetize literal clause falsifiers as equality 0. Partition:
P has left copy clauses, each left selector link and
positive selector disjunction; Q has right copy clauses and
right selector links. Shared coordinates u are exactly
the seed and selector variables. Any Boolean axioms for shared
variables may belong to either side. If long clauses would
make ordinary expanded falsifier products exponentially big,
use the standard actual PCR twin-variable convention:
falsifier of positive literal x is twin xbar, falsifier of
negative literal ¬x is x, their product explicitly a
monomial; add Boolean and x+xbar−1 constraints in the
same blocks, including shared twin variables. This is simply
PC over paired formal variables, so theorem applies with all
twins consistently assigned. No hidden exponential CNF-to-
expanded-polynomial cost or free compressed proof encoding.

For each actual h-bit seed b and projected output l, fix u
to seed b and all difference selectors false except q_(l,0)=1
(the corresponding actual twins to opposite bits). Both
restricted sides then use disjoint remaining variable blocks.
Apply Hakoniemi strong interpolation to the ONE supplied
sparse PC proof. Sound side refutation identifies a
forbidden value for l; the other Boolean value is the
candidate bit. If A has any satisfying extension at given b,
every valid projection has this bit. Repeat m bits per seed.
Output at most 2^h vectors in 2^h times polynomial in actual
proof+formula size, no necessity of fixed degree nor
prior explicit inverse of seed. Empty fibers harmless.
For a finite palette of prime fields one may choose whichever
actual checked proof is supplied; no unsupported characteristic
change. This extends R2881's proof-bearing witness descent to
arbitrary *sparse finite-field PC* certificates, even when
the comparable Resolution certificate intrinsically expensive.
If h and earlier summary charge satisfy R2817 staged replay
bound and proofs are generated within first-context polynomial
time, obtained actual valid witness menu defeats restricted
finite ordinary negative-D KPT sources exactly as before.
No arbitrary EF-to-PC or source-certification theorem.

For computational implementation, Hakoniemi §3.1–3.3
defines a set S of explicitly occurring monomials in supplied
proof and enlarged S-hat = S∪{x m : m∈S, x variable}. One
may perform PC multiplication only on F[S]; entire proof
space F[S-hat]. Choose total leading order with 1 least and
every S monomial less than S-hat\S. Echelon basis of derived
space is closed by multiplying every newly added basis row
in F[S] by each variable. Basis pivots distinct, polynomial
number of rows and operations; any combination supported in
S uses only basis rows whose pivots in S (otherwise largest
pivot cannot cancel), giving exact closure. The theorem's
S_x,S_y are projections of actual S monomials into each
side. Thus one side can be found by support-limited saturation
rather than exponential all-monomial basis search. Our
Python implements explicit F2 ordinary monomial vectors,
proof records, actual constant restriction, projected support
and this echelon algorithm with all separate side rows
independently verified. No novel interpolation algorithm.

## 2. Exact guarded cubic parity example distinguishing proof classes

Let Γ_N be the actual odd-charge Tseitin CNF of a simple
connected cubic expander graph G=(V,E), N vertices. An
edge variable x_e shared between its two endpoint constraints;
each vertex's degree-3 parity equation is encoded by exactly
four clauses excluding the four wrong incident bit tuples.
Charges sum to 1 mod2. Classical
[Ben-Sasson–Wigderson, Short Proofs Are Narrow—Resolution Made Simple, JACM 2001,
Theorem 4.4 and width-size Corollary 3.6]
(https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf)
gives width Ω(N) and size exp(Ω(N)) Resolution lower bound
for these exact odd-charge constant-degree expanders.
All graph clauses and actual historical unary-name raw
encoding have polynomial physical length in N.

Let A(z,x) = ∧_{C∈Γ_N}(¬z∨C), an actual guarded 4-CNF.
Its entire z projection is the singleton {0}, with arbitrarily
many hidden x assignments. Take no seed h=0. Use exact
R2841/R2881 difference formula U(A) over two copies and
two selectors q0,q1; q0 enforces z=0,z'=1, q1 enforces
z=1,z'=0. All clauses paid literal historical raw syntax.

**Resolution lower bound on the actual functionality formula.**
Restrict z=1,z'=0, q1=1,q0=0 and the second copy hidden x'
arbitrarily. All second copy clauses and selector constraints
become true; each first guarded clause becomes original
C of Γ_N. The restricted U is EXACT original Γ_N.
Literal resolution restrictions preserve refutations with no
increase (R2841 subclause replay). Thus every resolution/DP
refutation of U(A) is exp(Ω(N)). This is not a statement
about all equivalent representations or EF lower bounds.

**Sparse F2 PC proof of same exact U(A) is linear records
and constant degree 4.** For vertex incident variables
a,b,c and charge ε, add the four guarded clause falsifier
polynomials. Over formal polynomial ring F2[x,z], their
sum is exactly z(a+b+c+ε). For ε=0, unguarded wrong-tuple
indicator sum is
  a(1-b)(1-c)+(1-a)b(1-c)+(1-a)(1-b)c+abc
  = a+b+c−2(ab+ac+bc)+4abc = a+b+c in F2.
For ε=1, even-tuple indicator sum is 1−odd=1+a+b+c.
This is formal polynomial equality, no multilinear reduction
or Boolean quotient necessary. Guard multiplies by z.
Each expanded degree4 clause polynomial has ≤16 terms,
local sums constant record cost. Sum all vertex equations
for each copy: every edge term z*x_e occurs exactly twice,
odd total charge yields z=0 and z'=0. Intermediate explicit
support ≤O(N), record bits polynomial. Next clause
q0⇒z'=1 has falsifier q0(1−z'), so multiply z'=0 by q0
and add to obtain q0=0. Similarly q1=0. Finally falsifier
(1−q0)(1−q1) of selector OR combines with q0,q1 and
q0q1=0 to obtain 1, using only degree≤2 steps.
Proof polynomial paid bits, no field-2 coefficient inflation.
This establishes an unconditional strict certificate size
separation for the exact two-copy functionality criterion.
It is a classical parity-vs-Resolution phenomenon applied
to the actual source interface, not a new general
algebraic proof-system separation.

## 3. Native and proof-source scope

A itself is a legal raw satisfiable input; any z=0 assignment
verifies regardless of hidden edges. Thus the extracted z
plus known default hidden assignment x_e=0 makes an actual
original marked witness. A real immediate-YES native code
with one genuine step gives the corresponding exact Q
packet; no negative certificate or transcript descriptor
treated as satisfying witness. Controls run native code and
checker with extracted z=0 and failed z=1 comparator.
For a general essential KPT repeat projection, known default
completion is not automatic; use actual verified Horn
completion or another explicit local completion as R2881.
This relation illustrates certificate advantage and concrete
actual decoder, NOT that some universally winning PV proof
necessarily has this source structure, and NOT a proof that
its particular projection bit cannot be found more simply.
Actual Γ branch can be trivially rejected by known parity
reasoning. The benefit is the structural *proof interface*
now admits a known powerful proof system strictly extending
the literal resolution certificate resource, not that the
example witnesses are computationally hard. No OWF/iO
premise needed for this structural separation, but arbitrary
source generation of a small PC functional-dependence proof
still not derived from a credible complexity assumption.
The prior OWF certificate-producer obstruction R2841
extends immediately to any such proof system with feasible
interpolation: isolated full witness projection and h=0,
generic producer+extraction would invert.

## Verification

GuardPC2889.lean standalone Std checks all 16 coefficient
slots of local guarded odd/even polynomial identities,
general F2 incidence pair cancellation and forced opposite
side logic. Five clean outputs, no sorryAx, standard axioms.
Its local bitmask monomial representation is used only for
pairwise disjoint-variable products of displayed local
identity; this does NOT claim ordinary PC quotient
idempotence. pc_seed.py uses genuine ordinary monomial
tuples (duplicates retained), exact mod2 sparse polynomial
proof records and actual restricted proofs; Hakoniemi
support-saturation independent proof records; genuine old
raw and exact physical Q checks. K4 and cubic triangular
prism fixtures: 182 explicit original PC lines,604 total
monomial records,14,988 actual raw F/U bits,2,763 support
saturation records and eight actual old native checks.
Left restricted side no refutation in support closure,
right side actual derived constant1 in both. Also exact
Resolution-hard restriction in both controls gives original
Γ, not mere logical equivalence. Asymptotic expander LB
and full interpolation theorem are external cited primary
results; no new Lean formalization of those general theorems.
No generic SAT search, no arbitrary ¬D nonproof. No push.
