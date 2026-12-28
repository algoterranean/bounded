# ATG Cycle 1141 — exact obstruction to closing the missing proof by semantic rank

## Target
Can the missing certified diagonal support normalization in C1140 be
derived from low support rank, yielding conventional D independence
in bare PV1 under P=NP and ordinary EF non-polynomial boundedness?
We worked directly on that argument. The answer for semantic rank alone
is negative; the result clarifies what a genuine new proof must do.

## 1. Guarded normalization theorem

Use the Cook–Krajicek KPT family (Corollary 3.2) associated with a
hypothetical bare-PV1 proof of a fixed-degree SAT circuit upper bound
(as supplied in C1139 from a proof of D, subject to its proof-calculus
audit). For a fixed length n, write z_j=(F_j,a_j) for prior challenges,
and let C_i(n,z_<i) be the candidate search circuit at round i.

The EF proof obtained by translating the KPT theorem establishes the
disjunction over i=1,...,r of

    R_i := not Sat(F_i,a_i) OR Sat(F_i,C_i(n,z_<i)(F_i)).       (1)

Here r is a fixed external constant. Replace C_i by the circuit C'_i
which returns the all-zero assignment on every query unless all the
earlier provided assignments really satisfy their own challenge
formulas; in the latter case use C_i. This is a polynomial-time
modification, computable before receiving the current challenge.

**Claim.** The same disjunction with C'_i instead of C_i has polynomial-
size EF proofs. Proof: if some earlier supplied assignment fails its
formula, the corresponding left disjunct already holds regardless
of the candidate. If no provided assignment fails, every guard is true,
so every candidate agrees with the original. This case split is a
constant-round Boolean circuit tautology, with a polynomial EF
translation. In particular, the transformation applies even if the
original KPT strategy depends on all previous witness bits.

Now fix any true tautology A and let F=not A; use the same input F
and symbolic assignment y at every round, as in C1140. The first
candidate's diagonal output is constant because it predates all
challenges. Each later candidate's diagonal output is semantically the
all-zero assignment: at least the first witness guard fails for every
y, since F is unsatisfiable. Thus **all one-hot diagonal output support
matrices have rank exactly one**, over every field, every length, and
every tautology. No SAT algorithm or EF bound is needed to obtain
this semantic normalization.

This rules out an approach based solely on proving that the ordinary
one-hot image rank is small. C1140 remains valid: low rank plus a
short EF certificate of support membership would settle the implication.
But semantic rank is already minimal on the hard tautologies without
any additional premise.

## 2. Precise proof-complexity equivalence

Fix the guarded family. For A with length m, let B(A) be the minimum
total EF proof cost of certifying diagonal membership in finite lists
of constant assignments, including the encoded lengths of the lists.
The first candidate's fixed output is evaluated directly; each guarded
later candidate has semantic default output 0.

C1140 shows s_EF(A) <= poly(m+B(A)) by eliminating the output disjuncts
using evaluation of the constant assignments, with polynomial overhead
from the fixed family.

Conversely, given any EF proof of A, plug its proof into the fixed
formula evaluation equivalence establishing not Sat(F,y). This gives
a short proof that all later guards fail, hence that all later outputs
are zero. The first output is a concretely evaluated constant (size
polynomial in m). Consequently the singletons certify support with
B(A) <= poly(m+s_EF(A)). The same basic argument works for standard
CNF translation with explicit extension assignment variables,
provided the Cook–Levin conversion is EF-verifiable.

Therefore, for this particular normalization, the certificate task is
polynomially equivalent to proving the hard tautology itself. Merely
making the geometry simpler cannot close the gap; it moves the
difficulty into the proof of the geometric certificate. This is not an
unconditional separation, and it does not refute the possibility of a
different proof transformation for the original question.

## 3. Explicit geometric certificate completeness obstruction

For any finite Boolean witness set W and formula F, create the tagged
map on Option(W):

    G_F(dummy) = dummy
    G_F(y) = tag(y) if Sat(F,y), otherwise dummy.

Let H_F be the one-hot matrix of G_F, with a distinguished dummy row
and column. Its rank over every field is exactly 1 + #SAT(F):
the nonzero columns are disjoint indicator columns and have witnesses
for each coordinate. For each y, the determinant of the 2x2 submatrix
with rows dummy,y and columns dummy,tag(y) is precisely Sat(F,y):

    det [[1,0],[H_F(y,dummy), Sat(F,y)]] = Sat(F,y).

Thus universal vanishing of these minors is exactly unsatisfiability,
not merely a sufficient condition. Moreover, the identities are
polynomial-time Boolean circuit identities and can be translated into
short EF proofs for each fixed formula code. Any polynomial EF proof of
universal vanishing at a symbolic y produces a polynomial EF proof of
the original tautology. The succinct representation is polynomial size;
the expanded matrix generally has exponentially many rows/columns.
Rank one is semantic, not a certificate. A polynomial certified
rank-one factorization of the whole family would be at least as hard
as EF tautology proving on this explicit subfamily. This is a precise
ATG obstruction relevant to the missing proof, not an unrestricted
tensor lower bound.

## 4. Next attack: model extension with a protected EF-hard reserve

The preceding result shows why no ordinary rank-only argument can
succeed. A different route is available from the classical Krajicek–
Pudlak extension lemma, as stated in Oliveira's survey Lemma 5.9:
a formula has no internal EF proof in a PV1 model iff some PV1
extension falsifies it. This kills a named candidate circuit if its
output on the formula's negation was invalid before extension:
the invalidity is quantifier-free and is preserved, while the extension
introduces a satisfying assignment.

The missing step is sustaining this for adaptive KPT candidates or
nonstandard codes. A later candidate may depend on the newly introduced
assignment, and the extension may no longer contain a usable hard
tautology. In fact, Oliveira Lemma 5.10 shows there are cofinal
extensions in which every tautology has an EF proof. So this cannot be
assumed. The relevant problem is to construct a sequence of cofinal
PV1 models, each adjoining a new witness falsifying an EF-proof-free
tautology while preserving a *different* true, proof-free tautology
as a reserve. The reserve must survive the actual finite PV hull
generated by preceding witnesses, not just the original ambient model.

A sufficient finite model hypothesis of length r is: there exist
models M_0 ⊆ ... ⊆ M_r of bare PV1 sharing a fixed length n such
that at each stage j the past challenges and their candidate's
circuit C_j are in M_{j-1}; some formula A_j of length ≤ n is a
tautology with no EF proof there; M_j contains a falsifying assignment
for A_j; and the reserve can be chosen again at the next stage.
At stage j instantiate challenge F_j=not A_j, choose the new
assignment a_j, and use quantifier-free absoluteness to preserve
the fact that C_j's output was not a witness. At the last model the
entire KPT disjunction is false, contradiction. For a KPT disjunction
whose bounds are strict exact length, use standard padding with
EF-verifiable transformations and sufficient common window size.

The concrete task is now to prove an iterated reserve theorem from
ordinary EF non-p-boundedness, or establish a weaker natural condition
on EF-hard tautologies that guarantees it without equivalent
reformulation of the goal. Single-formula extensions alone cannot
prove the reserve property. In particular, disjoint variable copies
of the same tautology do not work: the first counterexample is
transportable to the others by PV substitution. Geometric approaches
would need an obstruction to that transport (low rank alone will not
do it).

No proof of this reserve property yet. No unconditional or bare
P=NP/EF-only independence claim is made. The next cycle will target
the reserve rather than re-encode the same semantic support argument.

## Reproduction
- Lean 4.26.0: `lean GuardedSupport.lean` verified 13 theorem
  declarations, 4 definitions, no sorry. These establish logical and
  finite matrix-minor identities, not the general EF proof-size theorem.
- `python controls.py`: 26,618 rank/minor checks and 87,380 finite
  disjunction controls passed, across prime fields 2,3,5,7.
- No GitHub push.

## References
- Cook and Krajicek, *Consequences of the Provability of NP ⊆ P/poly*,
  2007, Corollary 3.2 and Section 6:
  https://www.karlin.mff.cuni.cz/~krajicek/steve.pdf
- Oliveira, *Meta-Mathematics of Computational Complexity Theory*,
  2025, Lemmas 5.9–5.10 and Theorem 5.13:
  https://arxiv.org/pdf/2504.04416
- Krajicek, *Extensions of models of PV*, model extension mechanisms
  and the role of a circuit counterexample-function preservation premise:
  https://www.karlin.mff.cuni.cz/~krajicek/pv.pdf
