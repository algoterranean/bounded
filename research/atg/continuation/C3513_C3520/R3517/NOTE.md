# R3517 — From one bounded-induction failure to all NP almost-everywhere circuit lower bounds

## Main conditional theorem (external mathematics)

Let U be the ordinary *true universal-open* theory in the one-number-sort
PV language: the universal closures of all standard-true open formulas.
Suppose M is any first-order model of U whose arithmetic reduct is not
a model of Buss's full bounded-arithmetic theory T₂. Then there is a
represented input-length threshold in M beyond which **no Boolean
circuit is correct on every SAT formula up to that length**, even without
a polynomial size cap. In particular M satisfies the entire a.e.
superpolynomial SAT decision-circuit lower-bound scheme, with each
standard exterior degree. This does not assert standard circuit lower
bounds, existence of a hard *standard* SAT instance, or hardness of
distinguishing satisfiable inputs with witnesses.

Combine this with R3509: if integer factoring has no classical uniform
randomized polynomial-time algorithm (bounded error on every input),
there is one number-sort model of

    S₂¹ + sWPHP(PV) + U

satisfying all of the following simultaneously:

* the ordinary all-exterior-degrees a.e. NP decision-circuit lower-bound
  scheme for a fixed padded NP-complete SAT encoding;
* Atserias–Müller's literal a.e. PSPACE and EXP computation-circuit lower
  schemes (R3509, Theorem 6.5 of arXiv:2604.25251v1).

The NP statement does not merely concern circuit-generated explicit
witnesses or complete deterministic computations; its correctness
criterion is the ordinary Boolean SAT decision equivalence. The same
ordinary number-language consequences hold for the expansion by APX₁
using CLOW v2 Corollary 5.10 exactly as in R3509. These are conditional
consistency results, not P vs NP independence, and not an unconditional
solution of the NP circuit-lower-bound consistency problem.

## 1. Exact ordinary SAT circuit formula

Use literal marked historical raw CNF numbers F and polynomial-time
Val(F,w); malformed F are rejected, and a witness uses a polynomial
length bound in |F|. Define SAT(F) := exists w Val(F,w), with the
ordinary represented witness-width guard. On m input bits interpret the
bit string as the binary number F (leading zero padding permitted).
Reject invalid F. The leading-one mark of a valid raw CNF disambiguates
its physical raw payload. Thus the fixed padded language is ordinary
NP-complete. The standard physical circuit representation can be any
ordinary topologically ordered Boolean gate code with a fixed
poly-time evaluator. In M, for m in Log(M) (an internally represented
number length), define

    Good(C,m) :=
      ValidCircuit(C,m) AND
      forall F (|F| <= m -> (Eval(C,zeroPad(F,m))=1 <-> SAT(F))).

Here the universal quantifier ranges over the model's actual internal
marked formulas, not just standard instances. All bits of the m-input
evaluation are physically available given a number of length m.
Equivalently, use a marker t with |t|=m in the notation so that zeroPad
and circuit evaluation are bona fide PV functions of their inputs.
The choice of marker affects no Boolean evaluation, by a true
universal-open identity.

For exterior k, set

    IO_k := forall t exists v,C
      [|v|>|t| AND |C| <= (|v|+2)^k AND Good(C,|v|)].

Polynomial bound on circuit *code bits* rather than gates is
immaterial to the whole scheme, as standard physical encodings differ
by a fixed polynomial and a true-open size-majorant identity.
This is the usual all-formulas-through-m SAT upper formula with the
cofinal-length quantifier. Taking the padded SAT language itself
handles potential length alignment: do NOT assume arbitrary
non-padding-friendly exact-length encodings translate a.e. upper
bounds without an explicit padding map. Cook–Krajíček, *Consequences
of the Provability of NP ⊆ P/poly* (JSL 2007), §2, especially their
eqs (2)–(4), uses this ordinary Good(C,m) through-length version:
https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf .
The encoding here is the corresponding one-number, binary
implementation. We do not confuse it with their witness-producing
equivalent formula (4), although that also works.

Let IO_* omit the size cap. Each IO_k implies IO_*. We prove actually

    M models U + IO_*   ==>   M models T₂.

This implies the threshold claim by ordinary first-order
negation of IO_*. The threshold can depend on M; no standard
bound on it, or efficient way of finding it, is asserted.
The unbounded-circuit auxiliary implication is a logical proof
device, not a new complexity target.

## 2. Exact Cook reduction under true universal-open axioms

For each fixed ordinary PV-open predicate R(x,w,a), and every fixed
polynomial-length witness bound expressed using a physically present
bound B, there are ordinary FP maps

    Enc(x,a,B), Lift(x,w,a,B), Proj(x,a,B,z)

with the two true universal-open implications

    w<=B AND R(x,w,a)  ==>  Val(Enc(x,a,B), Lift(x,w,a,B))
    Val(Enc(x,a,B),z)   ==>  Proj(x,a,B,z)<=B
                           AND R(x,Proj(x,a,B,z),a).

One may include extra term-dependent guard w<=t(x,a) on both sides.
This is standard witness-preserving Cook–Levin: encode a deterministic
polynomial time computation of R on variable witness bits (and the
length/range guard), with fixed gate values for hardwired x,a,B. Lift
computes the genuine gate values or the explicit bounded computation
trace; Proj reads the witness inputs. Translate the ordinary finite
CNF to the historical raw literal grammar using its polynomial
unary-variable-name encoding. Both witness bounds and output physical
length are polynomial in the represented input size. No claim about
constructing a generic internal truth table is made. The only formulas
added to U are those universal open implications and length majorants,
which already belong to U because true in N. Consequently the
existential equivalence holds in **every** M model of U by applying
the maps to each existential witness, not by reflecting truth of
an arbitrary quantified standard formula.

This explains why plain model truth of a standard NP-completeness
biconditional would not suffice; the witness maps are essential.

## 3. Local bounded-formula elimination

Fix M model U+IO_*. For each fixed bounded arithmetic formula
phi(x,a), with standard finite syntax, and each M-box x<=B
(componentwise, multiple free variables allowed), there exists a
finite tuple c of parameters in M and an ordinary PV-open formula
O(x,a,B,c) such that

    for every x in the box:   M |= phi(x,a) iff O(x,a,B,c).

Proof is external induction on the fixed syntax, **not** an
internal recursion on nonstandard formula codes.

* Atomic case: the same open predicate.
* Negation/Boolean connectives: combine the already obtained open
  predicates and concatenate their finite parameter tuples.
* Bounded existential: for phi = exists y<=t(x,a) psi(x,y,a),
  choose a represented bound B' dominating t(x,a) throughout
  the current box. This is available because a fixed PV term has
  a fixed polynomial output-bitlength majorant on bounded inputs;
  one can form a number of that many bits using a fixed FP function
  on the existing parameters. The universal-open length/bound
  identity is in U. Apply the induction hypothesis to psi on
  the enlarged box (x<=B,y<=B'), obtaining OPEN R(x,y,a,B,B',c).
  Apply section 2 with the retained guard y<=t(x,a).
  All Enc(x,a,B,B',c) through x<=B have a common FP physical
  length majorant depending on the *already chosen* parameters.
  Then IO_* supplies a new circuit D correct on all raw CNFs at
  least up to that majorant: choose an input marker whose length
  dominates the majorant and invoke IO_*. Define O by evaluating
  D on these actual Enc formulas (zero-padded).
* Bounded universal: negate the corresponding bounded existential.

Sharply bounded quantifiers are a special case. Arbitrary fixed
open PV function symbols in phi are allowed. The proof handles
actual internal numerical parameters, including nonstandard
ones. The outer box and all length bounds are paid object values.

Crucial order: choose the advice for a subformula FIRST, then
choose the next good length above the actual physical length
of the Cook compiler using that advice. There is no assertion
that a circuit of size m^k decides SAT formulas encoding its
own m^k gates at length m. A separate cofinal circuit is used for
each fixed quantifier step. Finite many levels suffice, and no
internal choice of an infinite circuit family is needed.

## 4. Bounded minimization: genuine FP interface

Fix bounded phi(x,a), u in M and a witness x<=u. By section 3,
replace phi by open O on [0,u]. For each z<=u+1 consider the
open-checker existence predicate

    exists x<z [x<=u AND O(x,a,u,c)].

By section 2 and a further correct cofinal SAT circuit (on the
compiler's entire physical bound including previous advice),
there is one fixed PV-evaluable Boolean function f(z,c') for
these prefix queries, equal in M to that existential throughout
0<=z<=u+1. It is enough that f(0)=0 and f(u+1)=1.

For arbitrary Boolean f supplied through that fixed PV evaluator,
the following explicit algorithm performs binary search for an
adjacent zero-to-one transition:

    L=0; R=u+1
    while L+1<R:
        m=floor((L+R)/2)
        if f(m)=1: R=m
        else: L=m
    return L

Its runtime is polynomial in all supplied bit lengths: the gap
shrinks by at least a factor two rounded up per iteration, hence
at most ceil(log2(u+1)) iterations, each a fixed polynomial-time
evaluation of f plus arithmetic. Unlike searching to verify
all smaller x, it never enumerates the *numeric* interval.
It is a legitimate FP function Boundary(u,c') even if f is
arbitrary or its circuit is malformed (use a total default
evaluator). Its following universal closure is OPEN and true
in standard N for all parameters; therefore it is literally
an axiom of U:

    f(0)=0 AND f(u+1)=1 ==> let z=Boundary(u,c') in
       z<=u AND f(z)=0 AND f(z+1)=1.

There is **no monotonicity premise** in this identity, no induction
in M presumed, and no assumption that an internal universal witness
relation is total. The two prefix-existence equivalences established
in M now say there is a witness y<z+1 and none below z. Discrete
ordering (itself universal true-open) forces y=z. Therefore z is
the least x<=u satisfying phi(x,a).

This proves in M the least-number principle for every bounded
formula with arbitrary internal parameters. It entails all bounded
successor induction instances: if phi(0), every successor preserves
phi, yet phi(u) fails, apply minimization to not phi below u.
Its least counterexample is nonzero and its predecessor contradicts
the successor premise. The base axioms of Buss arithmetic are true
universal-open in this language, so M's Buss-language reduct
satisfies T₂. In fact all bounded PV-language induction holds.
This is a semantic proof, and does not require S₂¹.

## 5. Consequences and limits

R3509 chooses a single fixed T₂² theorem Phi_F (the modular
root-or-proper-factor totality from Jeřábek, 2007, Thm4.1–4.2)
which is not provable in T_F=S₂¹+sWPHP(PV)+U if classical
randomized uniform factoring is hard. By completeness choose
one M model T_F+not Phi_F. It fails T₂ and hence by sections
1–4 satisfies not IO_* and every not IO_k for the same ordinary
decision-SAT language. R3509 applies AM Theorem6.5 to this **same**
M, so all three a.e. lower schemes coexist. Adding APX₁ in the
ordinary LPV language works by R3509's finite-premises
conservation argument (no arbitrary added true APX-opener
language). The uniform-only factoring premise deliberately does
not require nonuniform circuit hardness: if factoring were
uniformly hard but had small circuits, this application still
works. Conversely if one assumes *nonuniform* factoring hardness,
standard NP nonuniform lower bounds already follow by ordinary
SAT self-reduction; that would be a different, less informative
consistency proof.

More generally for any extension T of U and any sentence Phi
proved in T₂ (or in U+T₂), if T does not prove Phi, the specific
countermodel of Phi gives the entire a.e. NP lower scheme.
Any standard-true fixed T₂-provably total search task not in FP
gives the U case, by Herbrand/Parikh witnessing; not in
randomized FP supplies the APC₁ case whenever Wilkie witnessing
applies. The factoring application supplies an explicit task,
not an assumed unprovability of the target circuit statement.
The proof does NOT show T₂ itself has such a countermodel.
It also does not prove independence of any fixed lower-bound
sentence, since the standard truth of that sentence or its upper
counterpart does not establish unprovability of the other in
general. Not IO_k holds in the particular model, not necessarily
in all T-models. In particular there is no proof here of the
consistency of ordinary P=NP in T_F under P≠NP.

## 6. Primary prior work and novelty discipline

* Cook–Krajíček (JSL 72, 2007), §2, exact Good(C,n) and equations
  (2)–(4), ordinary finite-witness and decision-SAT interface.
  Their Theorems 3.4–3.5 and higher-theory analogues concern
  provability of NP small circuits and collapse; we do not
  re-claim those results.
* Zambella, *Notes on polynomially bounded arithmetic* (JSL 61,
  1996, 942–966), §4.2, develops bounded-theory collapse from
  provable polynomial-advice conditions,
  https://dare.uva.nl/id/1bd2aec4-712a-41ec-844c-9476e1b497fc .
  The present proof explicitly uses separate cofinal lengths
  and local binary minimum extraction with true-open identities;
  no claim of a novel collapse mechanism or priority over that
  literature.
* Bydžovský–Krajíček–Oliveira, LMCS 2020,
  https://arxiv.org/abs/1905.12935 , Theorem1.1(b), already obtains
  unconditional fixed-exterior-degree almost-everywhere NP
  lower-bound consistency with S₂¹+true open (for suitable
  languages); this is not our claim. The new application fixes
  one padded SAT language, all exterior degrees simultaneously,
  in a stronger approximate-counting theory, under the explicit
  uniform factoring premise.
* Atserias–Buss–Müller, JML2025, arXiv:2303.01016, Theorem8
  treats nondeterministic slightly superpolynomial time, and
  recalls prior Cook–Krajíček conditional NP consistency from
  PH separation. Atserias–Müller, Apr2026,
  https://arxiv.org/html/2604.25251v1, §7 identifies the NP
  consistency question as central. We claim only the
  conditional combination, with a distinct standard premise,
  not an unconditional solution or publication priority.

## 7. Machine-check scope

Boundary3517.lean proves the actual recursive adjacent-change
algorithm's semantic contract over Nat, least in a bounded window
from exact prefix oracle equivalence, and quantifier replacement
(two axiom-free). It does not mechanize first-order completeness,
the full model-theoretic argument, Cook–Levin, or Jeřábek/AM.
The Python controls use literal historical native CNFs with
explicit paid predicate tables and a linear-comparison clause
compiler, all raw Val sweeps and least-witness binary searches;
they are finite checks of the prefix interface, not an oracle
solver for arbitrary SAT. Large numeric boundary windows are
synthetic checks of logarithmic midpoint count (not native
exhaustive search or allocated truth table).

Final controls: 4,095 arbitrary nonmonotone endpoint cases; 2,396
literal raw prefix CNFs, 18,776 actual raw Val rows, 4,694 accepted
rows, 273 least-witness searches, 793,604 physically encoded raw
bits; four numerical windows up to binary width 4096 (4096 midpoint
calls, no numerical-interval enumeration). Both native and five
Lean audits completed. Lean 4.26.0, no sorryAx; two axiom-free.
