# Cycle 1134 — exact variable-solver windows and a circuit-hardness obstruction

27 December 2026. Research target: the conventional two-sided SAT decision
sentence D (standard meaning exactly P=NP) in PV1 and stronger systems.
This cycle generalizes the full-initial-cut construction from fixed
algorithms to varying native machine codes, separates two materially
different kinds of cuts, and gives necessary circuit-complexity conditions
for both. An additional proof-sensitive criterion makes precise what
stronger-theory nonproof requires. The latter is a direct adaptation of
Ben-David–Halevi's classical approximation-rate characterization, not
a claim of novelty. None of the hypotheses establishing independence
has been proved from P≠NP alone. The mathematical cut and proof-theoretic
arguments are not fully formalized in the object calculus.

## 1. Model and exact finite predicates

Use the genuine native machine encoding, raw marked CNF words,
inclusive clock (|F|+2)^d, actual first-terminal record and packed
capped-clock witness of the published Paper II; malformed marked words
must be rejected. A candidate is a legal code e and degree d≥1.
Let l(e) be its binary code length and define the rectangular budget
l(e)≤m, d≤m. The degree here is its numerical value, not its binary
length. This reflects the clock witness of length (d+1)(τ+1)+1.

Let Good(e,d,N) mean that every marked raw word F of length at most N
is correctly decided within its own inclusive clock; the terminal
and clock records must satisfy the exact finite predicates. It is
decidable by exhaustive finite simulation and SAT truth computation,
and downward closed in N. In particular checking only inputs of
length N is not enough. Let B(e,d,N) be the maximum of the actual
record lengths (static rank, genuine terminal rectangle, clock and
any fixed auxiliary records) across runs ending within the clock on
words of length at most N, whether or not their answer is correct.
Include l(e), d and the raw lengths in this maximum; for a run not
halting by its cap, include no terminal record. If no runs terminate,
the basic parameters still give a maximum. This defines a total
computable function on standard legal candidates, via finite elementary
clock simulation. It is nondecreasing in N. Put

    H(e,d,N) = max{(N+2)^2, B(e,d,N)+1}.

This H is total and monotone, and ensures polynomial closure under
iteration. Crucially, brute-force SAT truth is used externally to
define Good, but **not** charged as a witness in B: ambient assignments
of polynomial length are represented in a full-length cut, so the
truth of SAT is absolute without a brute-force trace.

## 2. Exact adaptive full-length cut criterion

**Theorem A.** Under P≠NP, the following condition is necessary and
sufficient for the existence of a model of D obtained by restricting
a nonprincipal ultrapower of the full standard native structure to
a nonstandard, polynomially closed length-initial segment containing
*all* ambient strings of represented lengths:

(AWC) For every standard k and M, there exist m≥max(M,2), legal e,
      1≤d≤m, l(e)≤m, such that
      Good(e,d,H(e,d,-)^k(m)).

The code, degree and m can all vary across stages; there need not be
a fixed ordinary SAT algorithm correct globally. This theorem concerns
the specified full-length-cut architecture, not all PV1 or T2 models.

**Sufficiency.** Choose diagonal candidates (m_i,e_i,d_i) with
m_i≥i+2 and goodness through the i-fold orbit of H. In a nonprincipal
ultrapower let m=[m_i], e=[e_i], d=[d_i]. H_{e,d} is interpreted by
transfer. Let u_j=H_{e,d}^j(m) for each standard j and take

    I={n : n≤u_j for some standard j}.

This is a proper length-initial segment: [H(e_i,d_i,-)^i(m_i)]
is above each fixed u_j, since H≥(N+2)^2. All fixed-degree polynomial
length operations preserve I, since sufficiently many extra squarings
absorb them. The binary carrier is J={x: |x|∈I}; include every ambient
canonical word of any length in I. By transfer Good(e,d,u_j) holds for
every fixed j (goodness is downward closed). A word F of length ≤u_j
has its genuine successful verdict and witnesses of sizes at most
B(e,d,u_j)<u_{j+1}. The full encoded words therefore belong to the
carrier. Actual SAT truth is absolute because any assignment to a
represented formula has length bounded by a fixed polynomial of its
raw size, and every such word is represented. The native bounded
record checks are absolute as in C1131. Thus the *single* internal
machine code e and degree d satisfy D for all words in the cut.

Since all FP bitlength functions restrict and bounded binary formulas
are absolute, the cut satisfies the full bounded-induction union T2
in its ordinary binary presentation and every standard-true bounded
universal sentence; bounded least-counterexample induction works
as in C1131. The corresponding standard-model interpretation restricts
on the two-sorted side. Under P≠NP the standard model falsifies D, so
these two models give conditional independence of D/¬D in that theory,
and hence PV1 (with the actual ordinary translation as in C1131).

**Necessity.** Suppose such a full-length cut contains a witness
(e,d) of D. Code length l(e) lies in I. Degree d is in I, not merely
of bitlength in I: the packed clock has at least d+1 bits even on a
single ordinary raw input. The cut has a nonstandard length; otherwise
it would be the standard structure and contradict P≠NP. Choose
nonstandard m∈I dominating l(e),d and 2. For any N∈I all raw words
of length≤N in the ambient ultrapower occur in the cut. Their genuine
terminal and clock records (deterministic uniqueness and absoluteness)
lie in I. The ambient finite maximum of their sizes is attained at an
actual raw word of length≤N, so B(e,d,N)∈I. Since I is polynomially
closed, H(e,d,N)∈I. Induction for each *external standard* k puts
H^k(m) in I; Good holds there in the ambient structure. Łoś's theorem
yields a standard triple meeting every fixed k,M. No appeal to internal
unbounded induction is made.

Greedy orbit minimality gives an equivalent finite-chain test: a
chain of horizons N0≥m, Nj+1≥H(e,d,Nj) with Good at the final
horizon exists iff the greedy orbit passes. This eliminates many
difficult-to-compare ad hoc scale choices. Cycle 1131 was the
fixed-standard-machine version, with a global true algorithm A.

## 3. Exact polynomial-generated cut criterion

For the narrower architecture I={n:n≤m^j for some standard j},
the following criterion is exact:

(PWC) There exists a fixed external sequence of integer exponents
      C_j≥1, j≥1, such that for every k,M there are m≥max(M,2)
      and one legal candidate (e,d) with l(e),d≤m, d≥1, for which
      for each 1≤j≤k:
        Good(e,d,m^j) and B(e,d,m^j)≤m^{C_j}.

The C_j may grow arbitrarily with j, but do not vary with m.
Sufficiency uses the same diagonal ultrapower: all exact witnesses
at any horizon m^j are in I by C_j. Necessity chooses a sufficiently
large fixed standard power of the cut generator as m so e,d fit.
Every standard horizon m^j belongs to I, and its attained maximum
B belongs to I. Thus for some *standard* C_j the corresponding
bound holds. Transfer gives arbitrarily large standard triples.
The rescaling by a fixed power does not change I.

This is a genuine exact characterization of this more restrictive
model family. C1121 and C1132 gave sufficient polynomial shared-window
constructions (e.g. a compact common advice package); they did not
establish that such a trace-budget profile is necessary for the
architecture. AWC can allow superpolynomially growing successive
horizons, while PWC requires every individual horizon's trace sizes
to be bounded by fixed powers of one scale. No actual SAT separation
between the sufficient hypotheses is asserted.

**Clock vs trace warning.** Good(e,d,m^j) alone does not prove PWC.
Even on length m, an elapsed time (m+2)^m passes degree m's inclusive
clock yet eventually exceeds m^C for every fixed C. It cannot be
placed in the polynomially generated length cut on that basis.
A long code containing various advice strings must have l(e) in the
same cut, and the *same* code must decide every length in it. A
separate arbitrary circuit or advice for each n does not suffice.

## 4. An actual obstruction in terms of ordinary circuit complexity

Let S_n denote the Boolean SAT decision function on all raw words of
length exactly n (sufficiently standard padding conventions may be
substituted after checking reductions). A legal native deterministic
machine with code length l, whose running time on every n-bit input
is at most t, induces a Boolean circuit for its n-bit clock-limited
decision of size ≤(l+n+t+2)^c for a fixed c independent of that code.
One can use a universal tape simulation with code as hardwired input
and unroll its finite time-bound; this is the usual elementary
TM-to-circuit conversion, ruling out treating a nonstandard code as
a cost-free oracle.

**Corollary B (polynomial-cut obstruction).** PWC implies that there
is a constant K such that, on infinitely many n, S_n has circuits
of size ≤n^K. Indeed j=1 gives arbitrarily large m=n, candidate
l≤m, and all native first-terminal times ≤B≤m^{C1}; its ordinary
finite circuit simulates on all inputs of length m. It follows
that a.e. superpolynomial circuit hardness of SAT (for every fixed
K, every sufficiently large n needs more than n^K gates) rules
out **all** polynomial-generated full-length cut witnesses of D.
This is independent of which advice scheme, decoder, or geometry
one uses to choose the code. It is not a proof of SAT circuit hardness
and does not rule out adaptive cuts or arbitrary non-full models.

**Corollary C (adaptive-cut obstruction).** Suppose for some fixed
ε>0 and every sufficiently large n, S_n requires circuits of size
≥2^{n^ε}. Under this stronger a.e. circuit-hardness hypothesis,
even the general AWC fails. Choose fixed integer K with Kε>2.
If l(e),d≤m and Good(e,d,m^K), clock simulation on n=m^K gives

    log₂ circuit size = O(m log(n+2) + log(m+n+2))
                      = O(m log m),

contradicting n^ε=m^{Kε} for large m. Since H≥(N+2)^2, a fixed
number of H iterations already reaches m^K. Thus no full
polynomially closed length-initial cut of a standard ultrapower
can satisfy D under that hypothesis. This is a conditional *no-go
theorem for a model-construction architecture*, not a proof of
P≠NP inside PV1 nor a no-go theorem for independence itself. The
distinction matters: non-full FP hulls may omit ambient words,
and general models need not be initial cuts.

The same simulation works with a.e. circuit lower bounds n^{h(n)}
if an explicit threshold f(m) makes h(f(m)) exceed a sufficiently
large fixed multiple of m, and f(m)≥m. If f is sufficiently
elementary, the strongest-theory result below applies. Unqualified
superpolynomial hardness without a controlled threshold does not
give this stronger conclusion.

## 5. Exact proof-sensitive finite-window criterion (classical overlap)

Fix an arithmetically sound recursively axiomatized T extending IΣ1,
and U=all true arithmetical Π1 sentences. As in C1133, let
D*=∃ legal e,d≥1 ∀ F ClockOK(e,d,F), where ClockOK is elementary
after using the fixed native encoding, complete finite SAT evaluation
and inclusive cap. Its equivalence to the intended terminal sentence
in EA is a mathematical encoding argument, not an object-level Lean
audit.

Under P≠NP let r(e,d) be the minimal raw input length of a genuine
failure; it is total on legal candidates. Define

    R(m)=max{r(e,d): legal e, l(e)≤m, 1≤d≤m},

with 0 for empty rectangles. It is monotone and total computable
under P≠NP. For any nonempty rectangle,
there is a candidate with Good(e,d,N) iff R(m)>N.

**Theorem D.** Under P≠NP the following are equivalent:

1. T+U does not prove ¬D* (hence D* is independent there).
2. No T-provably total recursive function eventually dominates R.
3. For every T-provably total recursive B and every M, some m≥M
   has a legal candidate (e,d), l(e),d≤m, Good(e,d,B(m)).

Proof. If T+U proves ¬D*, move the finitely many true Π1 premises
used in that proof into a disjunctive existential witness search:
given legal e,d, find either a counterexample to a premise or a
failed raw input. Verification is elementary with computation
certificates. T proves this recursive search terminates; in the
standard model the first disjunct is impossible, so it returns a
genuine failure. T can form the maximum of its returned lengths
over the finite rectangle by IΣ1 (Σ1 induction for termination of
the bounded list of searches). This produces a T-provably total
recursive B≥R. Conversely suppose R(m)≤B(m) for every m≥M.
The statement that for every m≥M and every terminating computation
certificate for B(m)=b, all legal candidates in rectangle m have
a concrete failed input of length≤b, is a standard-true Π1
sentence: the inner input quantifier is bounded by an elementary
function of b, and the finite clock comparison and SAT evaluation
are elementary. Encode elementary matrices in ordinary Π1 form.
T proves B total, so T+U proves failure for all legal candidates:
choose m=max(M,l(e),d). Thus T+U proves ¬D*. Standard soundness
and P≠NP rule out a proof of D*. The equivalence of 2 and 3 is the
finite maximum identity. There is no presumption that R itself is
T-provably total.

This is an exact rectangular reparametrization and extension of the
classical approximation-rate theorem of Ben-David–Halevi, Def. 5 /
Thms. 4–5. In particular the basic characterization is *not new*.
It lets us distinguish what the native varying-code cut method
adds from what is already classical proof theory.

An explicit sufficient criterion for 3: fix a standard decoder A
polynomial-time in n+|h|, depending on a **single shared string h**
for an entire interval [a,N]. Compile h and a into a native machine
which brute forces smaller raw words and invokes A in the interval.
For a fixed sufficiently large constant C, integral m=C(a+|h|+2)^C
dominates code length and all required clock degrees: brute force
on n<a costs at most 2^{O(a)} times polynomial overhead; on n≥a,
the decoder costs poly(n+|h|+2), since h is a hardwired finite
constant. Both fit (n+2)^m. If such a and h exist arbitrarily far
out with N≥B(m) for every T-provably total B, Theorem D applies,
without any global fast-SAT assumption. Mere robust correctness on
polynomial windows does not guarantee these very large proof-sensitive
horizons. The distinction from Fortnow–Santhanam's polynomial stretches
and C1132's sparse short-advice packing is quantitative, not a new
unconditional complexity-class result.

**Consequence on the opposing hardness branch.** The hypothesis of
Corollary C gives R(m)≤m^K eventually. Its bound is elementary;
hence T+U proves ¬D*. In fact EA+U suffices by the converse proof
(not the IΣ1 witness-extraction side). This is not a proof in bare T:
it uses a true Π1 sentence expressing the finite approximation bound.
It is consistent with the possibility that bare T cannot prove P≠NP.

## 6. Alignment of proof-sensitive windows with EA/PRA cuts

For EA = IΔ0(exp), select g(n)=2^n; each fixed iterate is
EA-provably total. For EA+ (total superexponentiation), use a monotone
tower function g; again each fixed iterate is provably total.
Define the variable-code W_g by requiring for every fixed k,M a
candidate in rectangle m≥M with Good(e,d,g^k(m)).
Under P≠NP, if the theory plus true Π1 does not prove ¬D*, W_g
must hold: failure for one fixed k beyond M gives the same true
Π1 certificate bound as the converse of Theorem D. Conversely,
W_g yields the exp-closed cut of C1133 with varying e,d.
The degree d and code length l fit m; the cap obeys
(n+2)^d≤2^{(n+2)d}. Numeric machine code is ≤2^m; the first
terminal, rank, clock and assignment records are representable.
The g-orbit cut therefore models EA (or EA+) plus true Π1 and D*.
Thus W_g is **equivalent** to independence from these *true Π1
extensions*, subject to the encoding correspondence. The fixed-A
criterion in C1133 was not needed.

For PRA, enumerate primitive-recursive functions of finite arities,
and form increasing finite PR envelopes g_i growing at least as
fast as 2^n and dominating each of the first i functions on every
argument box of radius n. No uniform primitive recursive enumeration
of their evaluations is asserted. For each i, g_i^i is primitive
recursive as a fixed finite iterate. If for every PR B and M a
candidate succeeds up to B(m) on some m≥M, choose a diagonal
sequence of candidates passing g_i^i(m_i), m_i≥i+2. Put
u_j=[g_i^j(m_i)] and I={n:n≤u_j for a standard j}. For a fixed
PR function, eventually it is dominated by g_i, so applying it to
any tuple in I gives a result below u_{j+1}. Hence I closes under
all PR functions and satisfies PRA+true Π1 (least counterexample
for quantifier-free induction). Full string representation and
correctness are as above. The existence of such a cut gives ¬D*
nonproof in that theory. Conversely, failure of a PR horizon gives
a true Π1 bound and nonproof fails. Parsons' Π2-conservativity of
IΣ1 over PRA (move finite true Π1 axioms to the premise; the resulting
statement is still Π2) identifies the corresponding independence
criterion over IΣ1+U. This does not claim that the constructed cut
itself satisfies IΣ1 induction. For PA and stronger T use Theorem D,
not an unjustified stronger-induction claim for cuts.

## 7. Prior art and status

- S. Ben-David and S. Halevi, *On the Independence of P versus NP*,
  revised TR714, 1992, [original manuscript mirror]
  (https://paperzz.com/doc/8704044/on-the-independence-of-p-versus-np):
  Def. 5, Thms. 4–5, easy intervals following Cor. 6, and the
  separate circuit and one-way-function discussion. The proof-sensitive
  approximate-rate criterion and the importance of extremely long
  easy intervals are classical. They must not be marketed as new.
- Fortnow and Santhanam, [Robust Simulations and Significant
  Separations](https://arxiv.org/abs/1012.2034), robust sets of polynomial
  stretches. This definition is weaker than the proof-sensitive
  windows for EA or stronger theory; the C1121/C1132 route remains
  relevant for bounded arithmetic.
- C1131, C1132, C1133: exact native trace checks, fixed code growth cut,
  polynomial shared-advice windows, and stronger-theory proof-rate
  extension. C1134's contribution to our project is the variable-code
  exact cut criterion and the two architecture-specific circuit
  obstructions; literature novelty of these refinements is not established.

Lean 4.26.0: 19 audited declarations, no sorryAx. Python: 183,701
finite arithmetic/profile controls. Checks cover greedy orbit,
prefix monotonicity, rectangular rate and counterexample transport,
trace bounds and budget distinctions. These do not formalize Łoś,
the machine-to-circuit construction, proof-theoretic witnessing,
Parsons, or every native source lemma.

The computational problem remains: under just P≠NP, neither the
required easy windows nor their converse hardness hypotheses follow.
A full length-initial approach cannot be expected to settle the
bare premise if almost-everywhere exponential circuit hardness is
compatible with that premise. Rather than continue generating nested
runtime thresholds, the next worthwhile approach should examine
whether sufficiently non-full FP hulls invalidate the circuit
obstruction while still preserving SAT correctness, particularly
the missing new-negative-degree cofinality in Paper II. An alternative
is to prove a nonrelativizing connection between a natural hardness
hypothesis and an actual PV1 proof barrier. Do not confuse a failure
of this architecture with impossibility of independence.
