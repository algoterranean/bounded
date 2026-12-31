# R3621 — dimension-free descent of sparse polynomial calculus with arbitrary coefficient operators

## Main theorem and direct-D scope

No consensus-premise ordinary D independence was obtained from the
G3606/R3613 false-NO split. In particular attempting to infer one-way
functions from the uniform refuter by sampling its outputs at a
fixed clock d does not constrain an inverter's polynomial exponent
relative to d; making d variable loses polynomial sampling time.
Padding the inverter input does not increase the physical size of
the refuter's selected formula. R3613 actually forces an
output-sensitive runtime lower bound on self-specialized instances.
Thus neither the existence nor nonexistence of ordinary OWF provides
this missing finite-source theorem. We retain the original D and
pivot to the following meaningful representation-robustness result.

**Theorem (external size and independence).** Fix the exact GF(2)
rank/Boolean/PCR equations of the ROOT3159 and ROOT3175 families.
Extend sparse PC/PCR to arbitrary binary vector-space coefficients
with a supplied nonzero vector v embedding EVERY base equation.
Allow arbitrary linear endomorphisms of the coefficient vector
space in each linear-combination inference (two potentially
different operators per parent), ordinary variable multiplication,
and refutation by ANY nonzero constant vector. Variables commute.
Then every such sparse proof yields a base GF(2) PC/PCR
refutation with at most O(S^4) paid lines/monomials for S the number
of input proof lines plus coefficient occurrences, independent of
ambient vector dimension, and with no increase at all in the set
of distinct monomials beyond those already present in the original
proof. Degree does not increase. The theorem holds even for
infinite-dimensional abstract vector spaces.

For a physically represented finite vector space F₂^h, allow the
output proof to select h, nonzero h-bit v, and its explicit binary
operator matrices, dimension not fixed in advance. The actual
sparse checker is polynomial-time in all supplied data; the
transformation to base sparse PC is likewise polynomial-time.
Thus the same standard-true full-IPS→sparse-PCR certificate
transfer of ROOT3615 remains independent in its exact compatible
U_b/full T₂ presentation **even with these arbitrary operator
coefficients**, using the identical principal polynomial-bitlength
cut and same equations and input full-IPS certificates. This is
not ordinary P vs NP independence or a new rank inequality; the
added sparse checker described here is external, not an archived
complete parser in Lean. It is stronger than fixed coefficient
field-extension freedom since arbitrary operators need not be
scalar multiplication in any field or associative algebra.

## 1. Proof of size bound by finite coefficient span

Let V be any vector space over F₂, dimensionality arbitrary, and
let a sparse polynomial with coefficients in V mean a finitely
supported map from ordinary commutative monomials to V. This
requires no multiplication of two vector coefficients. Base
axiom A_i is represented coefficientwise by v A_i. Linear rule:
from P,Q derive L(P)+M(Q), where L,M:V→V are F₂-linear maps
applied coefficientwise. Variable multiplication merely shifts
monomial indices. Retain the exact dual variable equations for
PCR; no change in Boolean domain. Final line is constant w≠0.

Let W be the finite span of v and every coefficient in the given
proof; choose a basis b₁=v,b₂,...,b_r, where r≤S+1. Extend it to
an arbitrary basis of V, and use coordinate functionals λ_j for
the first r coordinates. For each existing proof line P maintain
r scalar lines P_j obtained applying λ_j coefficientwise, with
support contained in supp(P). We track each as a DAG reference;
this does not recursively duplicate earlier derivations.

- A base axiom has first coordinate original A_i and all others
  zero. One scalar base axiom yields a zero line by scalar
  multiplication by zero. If v≠0 and only contradiction were an
  empty axiom list, no nonzero vector line can be derived at all;
  the actual guarded rank systems are nonempty.
- Variable multiplication commutes with each λ_j; derive one
  ordinary variable-multiplication line per coordinate.
- For P=L(Q)+M(R), the exact coefficientwise identity is

    P_j = Σ_i λ_j(L(b_i)) Q_i + Σ_i λ_j(M(b_i)) R_i.

The operators need NOT map W into W. Each functional is extended
on all V, so the scalar factors are well-defined even for images
outside the span. Each output coordinate uses ≤2r+1 ordinary
binary linear-combination steps, referencing the already derived
coordinates. Partial sums have monomials only in original
supp(Q) ∪ supp(R); no new monomial occurs anywhere or degree grows.
- Final w≠0 belongs to W, so some λ_j(w)=1 over F₂. Its coordinate
  is the scalar constant 1, yielding a refutation (truncate any
  trailing unused coordinate lines).

For total S paid lines/coefficients, there are O(S r²) scalar
inference lines, each with at most S monomials, hence O(S^4)
aggregate scalar monomial occurrences plus ordinary polynomial
index overhead. If the lower bound counts distinct monomials,
no overhead at all in that measure. This independent-of-dimension
size bound works without an effective description of V or L.

For the finite explicit checker: take h≥1 with an exact dense
binary vector of length h and v≠0. Each line has a canonical sparse
monomial list (zero vector coefficients prohibited), and an axiom,
variable shift, or earlier-parent/matrix data tag. The two h×h
binary matrices specify arbitrary linear operators by standard
matrix-vector multiplication. Check exact sparse sums, monomial
shifts, base equation embedding, and final support={constant}
with nonzero vector. Monomial exponent/index encoding is the
original sparse representation; variable multiplication only
increments one exponent. A malicious huge binary h is rejected
unless all required h-bit/h²-bit physical payloads supplied; a
reader can compare paid length first. All arithmetic/checks are
polynomial in actual packet bits. Compute W's basis by binary
Gaussian elimination on all coefficient vectors, extend with
standard unit vectors, and evaluate λ_j(L(b_i)) by explicit
matrix operations and coordinate extraction. This gives the
claimed polynomial-time scalar converter. Empty scalar lines
are permitted as usual in sparse PC. Nonzero terminal vector
is checked directly, not a claim of arbitrary semantic soundness
without proof. Every base scalar proof is a vector proof with
h=1, v=1 and 1×1 scalar operators.

## 2. Consequences for coefficient rings, including noncommutativity

Let R be any nontrivial associative unital algebra over F₂;
commutativity is unnecessary. Use polynomials with variables
central and commuting with each other; coefficients in R need
not commute with each other. Integer/base coefficients 0 and 1
embed as 0_R and 1_R. Left multiplication by a fixed ring scalar
and right multiplication by a fixed ring scalar are both F₂-linear
operators on the coefficient vector space. Thus sparse PC in this
convention is a special case of §1 with v=1_R, even if each rule
may combine arbitrary left and right scalar products from its
parents. Two-sided scalar multiplication is also linear; composing
fixed linear maps is allowed. A terminal 1_R (or any nonzero
constant in characteristic two) is valid for the projection.
This includes matrix coefficient algebras M_h(F₂): no unital ring
homomorphism M_h(F₂)→F₂ is required or in general exists for h>1.
The vector-functional construction is not a multiplicative map.
If noncommuting variable words are also allowed in an otherwise
analogous sparse calculus, abelianizing each word to its ordinary
commutative monomial is a homomorphism to the central-variable
algebra, support only shrinks and variable multiplication becomes
a shift. Extra ordinary commutator equations map to zero, already
derivable from a base axiom. This optional external observation
requires that the added axioms are precisely valid commutator
identities and that word multiplication rules are scalar/variable
operations; no claim about arbitrary noncommutative IPS or
circuit-represented products. The count of distinct *target*
monomials is bounded by distinct source words after abelianization.

More generally take an associative unital coefficient ring R in
which 2 is not a unit, including commutative finite rings of even
characteristic such as Z/(2^e). Since 2 is central, (2)=2R is a
proper two-sided ideal: if 2r=1 then r2=1 as well, a contradiction.
The quotient R/2R is nonzero and has characteristic two, hence is
an F₂-algebra. Map every coefficient modulo this ideal. Use the
literal same integer-coefficient 0/1 lift of the base equations
(and usual Boolean/complement equation lift reducing to them mod 2),
not arbitrary replacement equations. All local ring inference
identities descend; if the refutation concludes 1_R or any unit,
its image is nonzero. A nonzero NONUNIT terminal constant can
map to zero and is not sufficient for this general ring claim.
For commutative R one may further take a maximal ideal containing
2R to get a characteristic-two field, but this is unnecessary;
dimension-free vector descent already applies to the ring quotient.
This applies to finite fully represented tables, where quotient
classes and F₂ linear basis can be computed in polynomial time in
the actual table, or in existence form to arbitrary abstract rings.
For an arbitrary succinct ring presentation with efficient local
operations, we do not claim quotient/coordinate computation is
FP, though finite-span existence still supplies the same dimension-
free sparse lower bound if the underlying ring has the stated
nonunit property. Characteristic odd or 2 invertible is NOT
covered by this argument. Replacing field equations to allow new
values changes the problem and can destroy unsatisfiability, as
ROOT3615's GF4 example shows.

For sparse NS over such coefficient rings with central variables
and actual base equations from F₂, first reduce mod2 if necessary,
then choose one linear functional λ with λ(1)=1. Since the base
polynomial coefficients are scalar, λ(P·A)=λ(P)·A on actual
base equations, on either side. Hence a sparse NS identity
Σ P_i A_i=1 projects to scalar NS with support/degree no increase.
Two-sided multiplier expressions are not included unless their
expanded actual sparse multipliers/products are supplied. The
operator PC theorem is stronger than ring scalar operations but
not a claim of generic full NS/IPS circuit compression.

## 3. Exact statement and model transfer

Keep the Family, W4 and actual `FullIPS_F2_AllPoints` tests of
ROOT3615, with its already fixed testing field. Let VecSparse
be the above physically paid vector PC/PCR checker on the same
base equations, each output choosing h and v. Then

    ∀ T,k,u,P [Family(T,k) ∧ W4(T,k,u) ∧ FullIPS_F2_AllPoints(T,k,P)
       → ∃ h,v,Q VecSparse(SameEquations(T,k),h,v,Q)]

is true in the standard structure by original soundness and
Boolean PC completeness with h=1. Its failure in the exact
prior principal polynomial bitlength cut follows from the same
actual full certificates and diverging tensor families as
ROOT3615. Any accepted vector certificate, of any dimension,
would give scalar sparse certificate with support/size bound
from §1. The underlying exponential lower bounds thus imply
exponential paid size for vector certificates also (for a distinct
monomial bound even the original exponent is unchanged). No
such Q belongs to the cut, while the guarded premise does.
The finite explicit checker is a standard FP predicate so the
same full-cut true bounded axioms and ordinary model transport
apply. Standard truth ensures the negation is unprovable in
those named sound theories. This proof needs inherited exact
family/full-IPS correctness/sparse lower bound of ROOT3159/3175,
not solely the rank gap. It is not a new unconditional
conventional D theorem or a bare-PV syntactic derivation.

Prior: [Garlík et al., Meta-Mathematics of Algebraic Complexity,
LICS 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.49/LIPIcs.LICS.2026.49.html),
Def.24/Thm.25 for the underlying actual sparse bound (cited and
used in ROOT3159/3175); ROOT3615 already gives dimension-free
field extension projection. No novelty claim for elementary
linear projection, ordinary module decompositions, prior
algebraic proof separations or generic PC simulations. The
addition is the exact same-equation transfer remaining false in
the specified cut against arbitrary physically paid coefficient
operators, including noncommutative matrix and even-ring scalar
special cases. Distinguish arbitrary succinct circuit-monomial
proofs and proof systems adding new axioms/rules, not covered.

## 4. Checked evidence

VectorPC3621.lean imports ROOT3615's actual scalar `PC` inference
rules; finite coordinate-vector calculus with arbitrary matrices
has every coordinate PC-derivable, any nonzero constant vector
implies scalar 1, and mixes create no unsupported monomial. Five
principal checks. AlgebraOps3621.lean proves normalized linear
functional over arbitrary nontrivial associative algebras (not
assuming commutative coefficient multiplication), finite linear
operator recombination and separate left/right scalar products.
Four principal checks. All nine clean ordinary axioms/no sorryAx
(with harmless linter warnings); dimension-free paid DAG bound,
abstract infinite-dimensional polynomial model, ring quotient,
physical checker and cut theorem external mathematical proofs.

controls.py verifies 40 actual explicit binary-vector sparse
proofs in dimensions 1–128, finite-span coordinate descent into
26,080 verified scalar DAG lines, 9,160 scalar monomial
occurrences and 4,914 coordinate checks. It checks 512 left/right
noncommuting 2×2 matrix action identities and 720 even-residue
coefficient-reduction identities. These are native explicit
sparse arithmetic proof fixtures, not proofs of the lower bound
or serialization of the historical tensor system. No public push.
