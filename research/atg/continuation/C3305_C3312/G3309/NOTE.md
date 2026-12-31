# G3309 — split proof provenance and sparse affine targets

## Direct source theorem (conditional on explicit provenance, not arbitrary W)

Continue G3300's literal guarded generator-preimage source over a fixed
finite field (binary tested). For each column a_i of an explicitly
represented feature matrix A, its label b_i is an actual output of the
stretching FP generator g (meaning an output-word candidate, not that
it has a preimage). Independent raw seed/gate preimage clauses are
guarded by ¬alpha_i; a nonzero alpha_i therefore needs an actual
g-preimage of b_i. Let H be *only* these guarded preimage blocks and
let L be the actual XOR gate equations and forced outputs coding
A alpha=b. Full-span b is assumed in this source family. All literal
bits/columns, output labels and certificates must be polynomially
represented in the output length. Repeated labels permitted if their
actual preimages can be used in each identical independent block.

Use the following explicit proof provenance class. A resolution/
weakening proof of H & L has a guard-only side (each ancestor input
clause belongs to H), and a final affine side. Every clause crossing
from the guard-only ancestry to the retained non-guard-only part of
the proof must be a clause over **alpha variables alone**; call it a
projected guard cut C. This is a checkable restriction on the actual
proof DAG, not a Craig-interpolation theorem for arbitrary proofs.
For any actual proof DAG with this property, compute guard-pure nodes
forward; visit ancestors of the final empty clause backward, stop at
maximal guard-pure boundary nodes. Those nodes have actual proof
derivations using H alone; the remaining slice derives contradiction
from L and exactly the projected cuts. For a cut, append units
falsifying all its literals and resolve its actual derived clause
against those units to obtain an actual native ER refutation of
H & not C. Reindex all retained rows for the actual proof checker.
Each slice and its proof length are polynomial in source proof
length and raw source width. This applies literally to resolution/
weakening (a substantive subclass of native ER); extending to ER
extension gates would require a corresponding proven projection of
extension-variable definitions. No general short interpolation or
arbitrary EF normal form is assumed.

Every selector alpha supported on present labels can satisfy H by
putting actual preimages in the selected independent blocks and
arbitrary values in the inactive blocks. Hence a sound guard-only
cut C(α) consisting of negative coefficient variables I^- and
positive coefficient variables I^+ implies that some label in I^-
is absent, provided C is not tautological: set exactly negatives
in I^- to 1 and all others to 0. If every such label were present,
these actual preimages would satisfy H and falsify C. When using
a cut violated by an affine solution, disjointness I^-∩I^+=∅
is automatic. This is independent of L: a clause derived using
affine constraints is *not* a globally sound source projection.

A stronger useful source class needs no bound on global rank loss
or all cut widths. If the full-span b admits a solution alpha* to
A alpha=b of support size ≤K (K fixed exterior constant), verify
that actual solution by explicit polynomial field arithmetic. It
satisfies L; if every projected cut were satisfied it would contradict
the checked final affine refutation. Therefore an actual projected
cut is violated by alpha*. Every distinct negative variable of that
cut lies in the support of alpha*, giving at most K distinct
negative labels (even if arbitrarily many positive literals occur).
If source encodings supply repeated literals, deduplicate before
measuring. A sparse support can also come from an explicitly given
small-rank subspace containing b: choose an independent basis of
that subspace and express b in a subset of those basis columns.
This is a genuine source-representation condition, not inferred from
the total rank or from the size of a proof.

## NP-immunity obstruction

Retain Krajíček's stretching NP-immune generator assumption,
Conjecture 1.1, *On the existence of strong proof complexity
generators*, https://doi.org/10.1017/bsl.2023.40. Consider actual
NP-certified recurrent source prefixes/winning-game queries as in
G3276/G3300, or actual NP-certified checked negative source proofs
linked by the already verified one-way witness maps to the actual
target query. Suppose infinitely often a polynomially represented
eligible guarded affine source has the above split proof and
either (a) every nontrivial projected cut has bounded distinct
negative-label count, or (b) a verified sparse full-target solution
of bound K. For (a) any full-span witness can be chosen; for (b)
guess its support and verify at most K chosen columns give b.
Extract a violated projected cut using the actual proof DAG.
Its negative-label pool B is nonempty, distinct after dedup, has
size ≤K and contains at least one absent label. No negative oracle.

Over all eligible tail certificates choose the greatest number k
of actually positive labels in B that recurs at infinitely many
lengths. Because 0≤k≤K, after a cutoff no eligible pool has more
than k positive labels. NP guesses the eligible actual source data,
proof, full solution, the derived pool, exactly k DISTINCT labels of
B and their actual g-preimages. Verify every seed and field check.
Choose the first label of B not in the chosen set. If present, the
chosen list extends to k+1 positive labels, contrary to the tail
maximality. At infinitely many lengths a maximum list occurs, so
the extracted language is infinite and lies outside rng(g),
contradicting NP immunity. Negative status is never checked.
Multiple eligible proof encodings, affine places and source choices
are allowed if every selected one satisfies the actual one-way
source/target lift. Standard polynomial encoding/length hypotheses
from G3276 remain necessary.

Unlike G3300's rank-deficiency-slack criterion, the above split
provenance obstruction does not require bounded residual rank deficit.
Even a large matrix with large rank loss is covered if the target
has a sparse full-span solution and boundary cuts eliminate all
guard variables. This is an unconditional structural restriction
conditional on actual NP immunity, not a proof of immunity or
conventional P vs NP independence. A generic proof of the actual
source may mix affine equations with preimage clauses before
eliminating variables, and no general transformation to the split
class is known. In particular, a context-dependent alpha restriction
cannot be treated as a proof that its associated label lacks a
preimage. This identifies the specific missing premise rather than
assuming arbitrary W can be normalized or that bounded rank loss
follows from short proof size.

## Checked Lean and actual native controls

SplitProof3309.lean checks nine principal lemmas (two axiom-free):
a violated guard consequence forces a genuine missing negative
label; all its negative variables active and positives inactive;
actual split cut extraction from guard soundness and final
contradiction; duplicate-free subset cardinality by literal list
erasure; sparse support bounds the negative cut size; maximal positive
list extension contradiction and existence of an omitted label;
a concrete context-dependent counterexample. These are the finite
logic/cardinality lemmas underpinning the source theorem. The
asymptotic NP recurrence and general resolution DAG slicing proof
are the usual external finite construction spelled out above, not
claimed as a kernel-checked proof for arbitrary W.

controls.py builds actual native guard and XOR row formulas from
the historical toy stretching generator (three seed bits append
XOR, NOT assumed immune). A rank5 blocked source has two positive
independent directions and four absent-labelled columns, so rank
loss is 3, while target b=4 has a one-column full-span solution.
Two concrete alpha-only cuts are derived from guard clauses (one
has a positive alpha literal), and the affine body plus cuts is
refuted using actual resolution/weakening. The merged full proof
has 14 records (7 guard, 7 affine), marked source 16,669 bits and
native proof 994 bits. Automatic proof ancestry slicing recovers
boundary IDs81 and84, creates guard-only actual falsifier miter
proofs (6 and4 records), plus the final 7-record affine slice,
using the original proof ancestries, not regenerated proof oracle.
Every original/sliced ER proof is checked by historical native
checker, truncated proof rejected. Actual guard/affine/source Val
comparisons 192, guard consequence masks 128, affine solution
masks 2. Sparse target solution extracts a cut of negative support1.

A separate satisfiable actual full-source fixture has all labels
present. An affine equation forces a chosen positive-label alpha
to zero. Full source + alpha=1 has checked native ER contradiction
(3 records /187 proof bits); guard-only formula with that alpha=1
still has genuine Val witness, and the full source itself has
genuine Val witness. This explicitly refutes the tempting inference
from a context-derived unit alpha=0 to absent generator label.

No arbitrary conventional D, arbitrary EF interpolation, all-W
proof normalization, or geometric rank gap independence is claimed.

## Replay

Pinned Lean 4.26.0 Std and historical native checked Python evaluator.
    ../toolchains/lean-4.26.0-linux/bin/lean research/atg/continuation/C3305_C3312/G3309/SplitProof3309.lean
    python research/atg/continuation/C3305_C3312/G3309/controls.py

All nine principal outputs clean, no sorryAx; 2 axiom-free.
