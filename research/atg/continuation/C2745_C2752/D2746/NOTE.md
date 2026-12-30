# D2746 — direct conditional independence of one literal native dWPHP relation

The user paused BRCP and all variants. This cycle translates
recognized demi-bit range-avoidance hardness through a concrete
native **arbitrary-input-circuit** generator rather than claiming
that it transfers to the *fixed unguarded* D2626 truth-table map.
The distinction is crucial. The main conditional independence
is for an actual named, parameterized dWPHP sentence (not P vs NP).

## 1. Literal parameterized NAND compiler

An instance C consists of a legal Boolean NAND DAG on
(age1) inputs, (h) topologically ordered gates, and
(m>a) output wire indices. Allow duplicate output references.
The descriptor carries explicit input/output lengths or unary
markers, all references, and the output list. A seed is exactly
an (a)-bit string, including leading zeroes. For every legal
C and every seed (s<2^a), compile a legal single-output NAND
code (mathrm{Comp}(C,s)) in the original D2626 field layout,
such that its first (m) truth values are the (m)-bit
output word (C(s)). This is not the unguarded inverse
on all possible NAND code strings.

Take (\ell=\lceil\log_2 m\rceil), (N=\max(2,\ell));
the external input vertices contain the little-endian address
of the output index. Append the actual three constant gates
((0,0),(0,N),(N+1,N+1)). Then append (a) seed
selector rows: ((N+2,N+2)) if the bit is one and
((N+1,N+1)) if zero. These are the actual D2706 gates and
do not depend on the address. Shift every data-circuit wire
reference up by (N+3) and copy the original (h) NAND
rows unchanged otherwise. The data values are thus exactly
the original circuit evaluation on seed (s).

Append the (ell) address NOT gates. For each output index
(j<m), construct its conjunction of signed low address
bits using (ell) explicit two-NAND ANDs from the constant
true wire; combine with the actual remapped output wire
using two NANDs; OR into the accumulated output using three
NANDs. Start from constant zero. On physical address
(x<m) exactly one minterm is true, namely (j=x).
The last wire is (C(s)_x). Append two NOT gates to pad
to the explicitly computed count
[
  G=3+a+h+\ell +(2\ell+5)m+2 .
]
All references are strictly earlier. They fit the exact
(w=\mathrm{size}(N+G)) parent field width and code cap
(2Gw). Marked (N,G,m) clocks are explicit; no hidden
exponential table payment. The code can be produced in
ordinary FP from (C,s) and the seed can be decoded by the
exact left parent selector fields at indices (2(3+i)).
Define the one fixed ordinary FP function
[
 F(C,s)=\mathrm{prefixCode}(1^m,1^N,1^G,\mathrm{Comp}(C,s)).
]
Here (1^j) denotes any historical marker of actual length (j).
For every legal instance and seed in the stated cap,
**(F(C,s)=C(s))**, with exact output numeric bits and
fixed physical width (m). Malformed descriptors and
out-of-domain seeds can be totalized arbitrarily (e.g. zero);
the theorem's legal guard and seed bounds exclude them.
The composed FP function has a standard formed LPV symbol
by the existing actual ordinary FP→formed-marked-word
compiler. Our argument checks its standard semantics and
does not assume bare PV proves the compiler identities.

Every proof-source move is preserved. In the seed-domain
game a reply is exactly (s); if a student additionally sees
a decorated literal packed reply, the translator computes
the actual (mathrm{Comp}(C,s)) in polynomial time.
If it merely sees (s), no translation needed. On every
valid transcript (all earlier proposed outputs really
realized), the corresponding actual native student sees
the same circuit descriptor and corresponding replies,
and every next proposed target has exactly the same
preimage relation. This is a source-aware correspondence,
not a claim that a random arbitrary code realizing the
same output can be decoded to a seed. The representation
is fixed uniformly, not chosen separately per proof.

## 2. Conditional two-sided independence of this literal sentence

Define the actual parameterized sentence, using ordinary paid
markers to express the indicated numeric powers of two,
[
 D_{\rm native}:\quad
 \forall C\;[\mathrm{LegalNAND}(C)\land m(C)>a(C)
 \Longrightarrow
 \exists y<2^{m(C)}\;\forall s<2^{a(C)}\;F(C,s)\ne y].
]
The formula has the usual quantifier-free PV matrix after
moving the existential/universal cap checks into it. C's
explicit descriptor pays all lengths, so it is a standard
(orall\exists\forall) bounded-arithmetic statement
about one fixed function with one free parameter, not an
external schema over unrelated functions.
It is standard true, unconditionally, by ordinary counting:
at most (2^a<2^m) output words can arise.

**Conditional theorem.** Assume the recognized
demi-bit premise in Ren, Wang, and Zhong, *Hardness of Range Avoidance
and Proof Complexity Generators from Demi-Bits* (ITCS 2026,
Theorems 5–6): a family of demi-bit generators with
(omega(n)) output stretch, secure against
(mathrm{AM}/O(1)) adversaries, in their standard polynomial
size regime. Then (D_{\rm native}) is independent of
(mathrm{PV}_1), and of its full true-universal-open
extension (T_{PV}).

Proof. The cited theorem rules out any uniform deterministic polynomial-time
Student winning arbitrary-circuit Avoid with a fixed constant
number of inversion queries. Precisely, for a fixed round
bound r and appropriate output length m, the stronger
Theorem 6 assumes generator output (100rm) and security
against (mathrm{AM}/O(\log r)); the (omega(n))
stretch version is the authors' Theorem 5, with r fixed.
Suppose a proof of (D_{\rm native}) existed in PV1.
Apply the cited KPT theorem (their §2.5, Theorem 22)
to its quantifier-free matrix. This produces a fixed finite
sequence of deterministic polynomial-time student terms
using all exact previous seed replies. The legal-input and
output-bound guards cause no gap: invalid proposed y is
not a successful witness and a teacher may reply arbitrarily,
or after normalization choose a fixed m-bit target and
supply its preimage if it has one. A successful transcript
must contain a bound-correct outside-range target. Transport
each valid original-C teacher reply through the exact
source compiler in §1 if the student uses a physical reply.
By induction on rounds, any proposed value is an actual
outside-F target iff it is outside C's image. Therefore the
native winning student would solve ordinary Avoid on all
legal NAND circuits with the same finite round bound.
General Boolean circuits reduce to legal NAND circuits
with fixed polynomial (constant per fixed-basis gate)
overhead and exactly the same seed/output dimensions;
compile the input circuit once, pass unchanged seed replies,
and return unchanged targets. This contradicts Theorems 5–6.

The same finite KPT/Herbrand consequence applies to the
universal-open true extension: its additional axioms are
universal, and a finite proof uses only finitely many
such axioms. Herbrand extraction of a true finite
disjunction for the literal quantifier pattern supplies
the same standard FP student functions in its LPV
language. Equivalently, in that extension the actual
evaluator/compiled F equality is a true universal-open
fact, so the same extracted strategy applies. This is
an external standard witnessing argument, not a fresh
Lean object derivation.

The opposite sign (
eg D_{\rm native}) is unprovable
in either theory because both are standard sound and
the sentence is standard true. Thus this is a genuine
conditional independence theorem **for this named single
parameterized dWPHP sentence**, not just one-sided nonproof.
It instantiates an existing published general separation
PV1 vs APC1 on the historical native evaluator; novelty
claimed only for explicit transport, not the cryptographic
separation itself. The cited demi-bit assumption is
well-defined and studied but strong and not equivalent to
ordinary OWF or ordinary short-stretch demi-bit existence.
The 2024 sublinear additive stretch theorem does not
automatically provide the superlinear output ratio.

**Corollary (literal decorated-code quantifier).** Equivalently
for this restricted encoded family, define a fixed FP predicate
`Guard(C,c)` that decodes the seed selector fields, recomputes
`Comp(C,decodedSeed)`, and checks complete numeric equality,
including cap and legal source. Replace the last bounded seed
quantifier in the sentence by the full declared packed
code cap, and replace its matrix by
`Guard(C,c) → prefixCode(t,n,g,c) ≠ y`.
It remains standard true, because the guarded image is precisely
the seed image. If a proof exists in either theory, apply KPT
to this actual quantifier pattern; whenever the student proposes
a target in the original circuit image and the original teacher
supplies seed s, reply with the literal decorated code
`Comp(C,s)`, a legal guard witness. Our transcript transfer
reduces every proof-derived student on decorated histories to
an original-C student, contradicting the same known theorem.
This yields independence of both concrete presentations under
the same premise, without assuming either theory already proves
their equivalence or that the teacher cannot inspect the whole
literal code. This is a *representation transport within the
guarded family*, not an extension to the unrestricted map.
The guard is a total deterministic FP literal equality test,
not a semantic existence check.

## 3. Native actual EF proof relation under short-stretch demi-bits

For fixed C define (P_{C,y}) to be the literal CNF
encoding all original seed variables, deterministic data
DAG NAND gates, and target-output units. This is a
polynomial construction. A fresh AND with (z=u\land v)
uses the three exact Tseitin clauses; NAND reads its negative
literal, and the final output constraints are units. This
CNF is satisfiable iff (C(s)=y) for some seed s, hence
by §1 iff the actual native (F(C,s)=y). It is a direct
external semantic encoding of the exact compiler outputs,
not a claim that bare PV/EF can already prove equivalence
to every other possible unrolled native CNF.

If ({C_n}) is any specified polynomial-size
demi-bit generator secure against NP/poly nondeterministic
tests (including ordinary short stretch (n\to n+1)),
the density of y admitting short ordinary EF refutations
of (P_{C_n,y}) is negligible for every fixed polynomial
proof-size bound. Otherwise the nonuniform adversary
hardwires C_n, guesses the proof, builds actual (P_{C_n,y}),
and runs the sound native EF checker. It accepts the
nonnegligible fraction of short-provable targets, rejects
every actual output of C_n, and runs in polynomial circuit
size. This directly violates the demi-bit hypothesis, with
no marginal proof sampler or compression entropy required.
If security is quantitative against size (2^{n^\delta})
and success density at least (2^{-n^\delta}), then for
every fixed (0<\beta<\delta), even proof length
(2^{n^\beta}) cannot achieve that density, since the
fixed polynomial verifier has size (2^{O(n^\beta)}).
The omitted fraction is at least 1/2 for short stretch,
and near one for large stretch. This is the standard
proof-complexity-generator density connection, now tied to
a specific literal native EF relation rather than a
placeholder proof syntax. It does not make every omitted
target hard or imply that EF is not polynomially bounded
without the stated premise.

## 4. Why this cannot be relabeled a result about unguarded TT

The free descriptor (C) and seed-domain cap (2^a)
are essential. If long packed code strings of Comp are
instead allowed to vary arbitrarily, the generator is now
ordinary D2626 TT over a much bigger domain, and all
the above teacher responses and omission equivalences can
fail. In particular an injective short-stretch generator
(n\to n+1=M) has (2^n) distinct outputs. A fixed
D2626 unguarded TT map with total description cap (B<n)
cannot contain its entire range, independent of every
cryptographic premise. Standard polynomial stretch
(M=NG) has (B/M\to0), so the naive short-stretch
embedding cannot succeed. Padding the short output far
enough to accommodate a generic full lookup also permits
every padded target (including original omitted ones) by
the same compiler with arbitrary hardcoded table bits.
The authors of ITCS 2026 themselves emphasize (following
Theorem 7) that their k-round pseudo-surjective generators
are outside the (k\gg s) parameter regime needed for
Krajíček's truth-table-generator implication. Thus the
parameterized independence here cannot be asserted for
the fixed unguarded generator, nor does it settle original
Oliveira 5.3 or conventional P/NP independence in bare PV.

## 5. Actual checked artifacts

`parameterized.py` compiles legal arbitrary multi-output
NAND data circuits to literal single-output historical
prefix codes, with full paid address mux, exact numeric
code fields, and exact reply-key decoding. Controls:
26 circuits, 192 seed decodes, 1,180 scalar physical
prefix checks, 31,872 legal parent fields; five adaptive
code-sensitive response rounds. A separate 32 seed/target
comparison fixture exercises the exact literal omission
CNF with 4 image words and a genuine native ER refutation
(9 explicit records, 269 marked logical bits), translated
to a literal EF proof of 12,519 bits. Independent Python
checker rejects positive-target substitution. The freshly compiled
unchanged original Lean native EF executable accepts this exact
stream (151 formula-arena nodes, 139 proof lines, 1 extension,
4,880 expanded ordinary formula-tree cost); positive raw target
and truncated proof are both rejected.

`NativeSource2746.lean` checks eight new declarations,
one axiom-free: exact shift of arbitrary original literal
NAND rows, hardwired addressed source data semantics,
physical wire preservation, exact one-hot address
selection, and exact step/all-prefix decorated teacher
transcript preservation. These use the historical
D2634 packed row/list semantics and D2706 selectors.
The full standard circuit-to-native numerical evaluator
proof is the semantic induction of section 1; no new
monolithic object proof of the whole compiler is claimed.
The parameterized omission compiler argument is external;
old R2561 verifies complete original EF byte-checker
soundness. All eight checks are clean ordinary Lean axioms
only, no sorryAx. No public push.

## Primary references

- *Hardness of Range Avoidance and Proof Complexity Generators
  from Demi-Bits*, ITCS 2026, Definitions 8, 19, 21,
  Theorems 5, 6, 7, 22 and discussion following Theorem 7,
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.111/LIPIcs.ITCS.2026.111.html .
- *Stretching Demi-Bits and Nondeterministic-Secure
  Pseudorandomness*, ITCS 2024,
  https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.95 .
- Oliveira, *Meta-Mathematics of Computational Complexity*,
  https://arxiv.org/html/2504.04416v1 .
