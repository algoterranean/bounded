# Cycle 1133 — conditional SAT independence above bounded arithmetic

## Outcome and priority

The goal is conventional P vs NP independence under P ≠ NP or P = NP,
not independence of a surrogate. We obtain a mathematical conditional
extension of the native decision-sentence approach to EA, EA+, PRA and
IΣ1; a separate proof-theoretic sufficient condition works for PA and any
arithmetically sound recursively axiomatized extension of IΣ1, even ZFC.
The extra SAT upper-bound hypotheses are unproved and become increasingly
restrictive. The broad proof-theoretic route has substantial prior-art
overlap with Ben-David and Halevi, not a new unconditional advance on
P vs NP. No public repository change was made.

## 1. Precise target and rate

Let D be the conventional Paper II sentence that one legal native
deterministic ordinary decision machine, with a single degree d ≥ 1,
halts correctly on all raw input words within (|F|+2)^d. It includes
malformed-word rejection. The original source uses actual first terminal
traces, not merely an abstract acceptance bit. Its standard truth is
equivalent to P=NP. Fix a standard total correct ordinary SAT decider A.
Write τ(F) for its first-terminal time and define the monotone exponent
profile

    γ(n) = max_{|F|≤n} min {d≥1 : τ(F)≤(|F|+2)^d}.

Computing γ is decidable by exhaustive finite simulation; no polynomial
algorithm for computing it is asserted. The individual input length in
the denominator is essential. Assume P≠NP throughout the negative-truth
branch. Then γ is unbounded for each fixed A, and ¬D is true in the
standard model.

## 2. Exact fixed-machine g-cut criterion

Let g be strictly increasing total computable on N and satisfy
g(x)≥2^x for x≥2. Let B_j=g^j(2). Consider

(W_g) For every fixed k and every M there exists d≥max(M,2)
      with γ(g^k(d))≤d.

Equivalently, for every fixed K there are arbitrarily large j≥K
such that γ(B_j)≤B_{j-K}. Indeed, take d with B_i<d≤B_{i+1},
apply W_g at k=K+1, then γ(B_{i+1+K})≤d≤B_{i+1}.
Conversely set d=B_{j-K}. Arbitrarily large d follow from
strict monotonicity and unboundedness of the orbit.

A concrete sufficient envelope is γ(n)≤B_{floor(r(n)/2)} for all
sufficiently large n, where r(n)=min{j:n≤B_j}. For fixed k, taking
d=B_j for arbitrarily large j≥k leaves floor((j+k)/2)≤j.
More generally use any diverging index deficit. At the opposite extreme,
an eventual inequality γ(B_j)>B_{j-K} for one fixed K precludes W_g.

Build a nonprincipal ultrapower M of the full standard natural-number
structure with the relevant machine relations, functions and g. Choose
d_i≥i with γ(g^i(d_i))≤d_i. Let D0=[d_i] and take the initial segment
I={x∈M : x≤g^j(D0) for some standard j}. It is proper: [g^i(d_i)]
is larger than every fixed iterate. Every fixed iterate bounds all
input lengths in its interval; by transfer γ(g^j(D0))≤D0. Thus on every
raw word represented in I the *same* ordinary A has actual time within
the *same* (nonstandard) degree D0. I is closed under exponentiation
because g(x)≥2^x; fixed elementary functions and number/string codings
restrict. In particular numerical and bitlength carriers coincide
(x≤2^{|x|}, |x|≤x+1); there is no omission of ambient finite words of
length in I. The clock obeys (n+2)^d≤2^{(n+2)d}; the packed clock length
is bounded by (d+τ+2)^2+1 and the packed trace length by
20(q+b+n+τ+2)^2+1 (q,b denote the machine-rank and code-block
parameters used in the native checker). These bounds, elementary
encoding, and exp closure put full true traces, satisfying assignments
and rejection verdicts inside I, including malformed raw words.
Bounded checks of first terminal chronology, transition, clock and
oracle-free correctness are absolute. Thus D holds in the cut.

Conversely, if a full initial g-closed segment of a nonprincipal
ultrapower has a witness with fixed standard machine A and degree
d (unbounded), each standard iterate g^k(d) belongs to it and all
ambient raw words at these lengths are represented. Absolute
deterministic traces give γ(g^k(d))≤d; transfer yields W_g. This only
characterizes the fixed-standard-machine full g-cut construction, not
every model satisfying D.

## 3. EA, EA+, PRA and IΣ1

* EA = IΔ0(exp): use g(x)=2^x (strictly increasing). Bounded formulas
  with elementary function symbols are absolute to the cut, and least
  counterexample search for bounded induction takes place below a given
  cut element. Hence the cut models EA plus every standard-true universal
  sentence with elementary matrix. For instance a bound of the form
  τ(F)≤(|F|+2)^{C(1+log*(|F|+2))^c} on the same A suffices for W_g
  for fixed C,c, since B_j eventually dominates any polynomial in j.
  This is much slower-growing than familiar quasipolynomial powers.
  EA+true Π1 is used with the ordinary arithmetical Π1 presentation.

* EA+ = EA plus total superexponentiation: let g(x) be the tower of
  height x from 1, replacing its finitely many initial values if
  necessary to maintain strict increase. The cut closes under total
  two-base iterated exponentiation E_y(x): E_y(x)≤g(x+y) by
  E_x(1)≥x. A sequence recording the y+1 intermediate values has an
  elementary encoding in x,y,g(x+y), hence lies in the cut.
  W_g therefore gives D in a model of EA+true Π1.

* PRA: choose a monotone Ackermann-type diagonal g which eventually
  dominates every primitive recursive function on bounded finite boxes.
  Its cut closes under all primitive-recursive functions, preserves their
  defining equations, and satisfies quantifier-free induction by the
  same local least-counterexample argument. Thus W_g gives D in a model
  of PRA+true Π1. This is proof-strength, not a genuine SAT algorithm.

For each theorem, ¬D is true in standard N under P≠NP, so the standard
model gives nonprovability of D and the cut gives nonprovability of ¬D.
The two models establish conditional independence.

To relate the conventional D to textbook arithmetic, write
D* = ∃e,d ∀F ClockOK(e,d,F), where ClockOK is the elementary predicate
that exhaustively computes the clock-bounded run and brute-force SAT
truth and compares the verdict; it rejects illegal codes and degrees.
EA formalizes these bounded elementary constructions: exponentiation
gives the packed bounded trace, finite assignment blocks, and the
bounded induction for deterministic transitions and least terminal
index. Consequently D and D* are equivalent in EA. In standard
arithmetical language ¬D* has a Π2 form after adding elementary
computation certificates. Parsons' Π2-conservation of IΣ1 over PRA
(applied after finite true Π1 premises are moved into the implication)
gives independence of D* over IΣ1+true Π1 under the corresponding W_g
hypothesis. The finite arithmetic implications used here are checked
in Lean; this EA-level equivalence is a mathematical proof outline,
not an end-to-end formalization of the object-language proof, nor is
Parsons' theorem proved in the accompanying code.

## 4. A proof-sensitive upper bound without a cut construction

Let T be an arithmetically sound recursively axiomatized extension of
IΣ1 and U the set of all standard-true arithmetical Π1 sentences.
Suppose T+U proves ¬D*. Only finitely many true Π1 axioms are used.
Move these axioms to the premise. For each candidate (e,d), T then
proves that there exists either a counterexample to one of these
premises or a raw word on which the clocked decider is wrong. This is
an equality/checker existence statement with elementary computation
certificates. By enumeration of witnesses, T proves totality of a
recursive witness-search program (IΣ1 suffices for the needed finite
search). In the standard model no counterexample to a true axiom
exists; hence this program, applied to a fixed correct decider A
and degree d, yields an actual failed raw word. Its length f_A(d)
is a T-provably total recursive function.

Externally enumerate the T-proofs of totality of recursive programs,
including certificates for r.e. axioms if needed. Since T is
arithmetically sound all certified programs terminate at all standard
inputs. Construct a strictly increasing recursive g_T which on d
runs all programs certified through proof-enumeration stage d on
all inputs ≤d and takes a maximum exceeding those answers, d,
and the previous value. It eventually dominates each T-provably total
recursive function. Put h_T(n)=min{d≥1:n<g_T(d)}. This computable slowly
growing inverse need not be efficiently computable.

**Theorem (conditional sufficient criterion).** Suppose P≠NP and a
fixed total native SAT decision algorithm A obeys
τ(F)≤(|F|+2)^{h_T(|F|)} except for finitely many input lengths.
Then D* is independent over T+U.

Proof: if T+U proved ¬D*, choose large d with f_A(d)<g_T(d).
Set n=f_A(d). Then h_T(n)≤d, and the clock bound forbids the purported
failure. The finitely many exceptional lengths are covered by a large
enough constant degree, since A is a correct terminating algorithm.
Contradiction. Soundness and P≠NP exclude a proof of D*.

The same proof works for pure T. For IΣ1, its provably total functions
are primitive recursive, so one can use a diagonal Ackermann g.
Indeed the bound may have exponent p(h(n)) for any fixed increasing
primitive recursive p: choose d=p(r)+C and use the Ackermann bound
on f_A(p(r)+C), which is primitive recursive. For PA or ZFC choose
g_T by proof enumeration (requiring arithmetic soundness of the assumed
theory); no claim is made that SAT satisfies these increasingly tight
upper bounds. This is a conditional metatheorem, not a proof in ZFC of
its own consistency.

Under the alternative premise P=NP, T+true Π1 proves D*, since a
particular correct standard clocked solver supplies a true Π1
correctness axiom. This method does not establish independence for bare
PV1 under P=NP, nor is the negative-world result conditioned solely
on P≠NP.

## 5. Novelty and comparison to prior work

* S. Ben-David and S. Halevi, *On the Independence of P Versus NP*,
  revised TR714 (1992), theorem 4 characterizes provability of P≠NP in
  PA plus true Π1 via domination of their SAT approximation rate by
  a Wainer hierarchy function below ε0; theorem 5 and corollaries
  discuss very fast/easy SAT intervals under hypothetical independence.
  Original manuscript mirror:
  https://paperzz.com/doc/8704044/on-the-independence-of-p-versus-np .
  The general proof-sensitive approach above is closely related, not
  established as a new discovery. This cycle's concrete contribution
  is the explicit fixed-machine growth-cut criterion, stronger-theory
  closure, exact clock/trace checks, and separation of the two methods
  in our existing native program. Novelty of even these details requires
  further literature comparison.
* L. Beklemishev, reflection calculi and provability logic (EA and
  iterated-exponential context):
  https://www.mathnet.ru/links/0f2b7ab215989197f0a05336e81f1ff7/rm1401_eng.pdf .
* J. Joosten, *Towards a proof of Parsons' theorem*:
  https://www.phil.uu.nl/ozsl/articles/joosten01.pdf .
  S. Buss, *First-order proof theory*, Handbook of Proof Theory:
  https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf .

## 6. Verification and next question

Lean 4.26.0: 20 declarations audited; no sorryAx or rejected checks.
Python: 144,219 arithmetic controls. These test concrete inequalities,
not the model-theoretic theorem itself or any SAT upper-bound hypothesis.
The proof-theoretic witnessing and conservation steps use classical
metamathematics, not Lean verification. Full native arithmetic encodings
and source modules are in the earlier Paper II / Cycle 1118 records.
No claim that PA, ZFC or PV1 independence under P≠NP alone is established.

Next: investigate a genuinely weaker sufficient condition than global
near-polynomial SAT, especially thick easy windows over proof-sensitive
bounds, and whether algorithm variation/shared advice can preserve the
existential machine code. Avoid presenting another unconditional result
unless an actual reduction closes the computational premise.
