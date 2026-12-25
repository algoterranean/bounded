# Z441 — recursive Cartesian slice incidence lower bound (Lean)

**Status: finite exact combinatorial theorem checked for arbitrary
dimension.** This formalizes G431's stronger chart-cover counting step,
including the (5\times5\times5) numerical case, not the production
of actual checkpoint tuples from fixed D.

Let a sample consist of every tuple in the full Cartesian product of
finite distinct-label lists (S_1,\ldots,S_d). A chart is represented
by its list of (d) projected factor supports; each support has at
most two labels. Each sample tuple is covered by at least one chart.
Charts may overlap, contain labels outside the sample, have duplicate
occurrences, or describe a superset of their actual tuple image; only
the stated support cardinalities and full Cartesian coverage enter.

`proofs/SliceIncidence.lean` proves the exact nested ceiling bound:
[
L_d=1,qquad
L_{i-1}=\left\lceil \frac{|S_i|L_i}{2}\right\rceil
\quad(i=d,\ldots,1),qquad
K\ge L_0.
]
The base (L_d=1) expresses the one empty-dimensional tuple.
The theorem handles empty factor lists as well.

- `sums_commute` derives the double-sum identity by finite list
  induction, and `incidence_commute` converts it to exact counting
  of point/chart incidences through actual filters.
- `slice_charge` proves the key counting inequality
  (|S_i|L_i\le2K): for each sample label the active chart count is
  at least (L_i); each chart meets at most two distinct sample
  labels, by Z361's actual finite subset cardinality theorem.
  The proof counts chart occurrences on both sides; it does not
  partition charts or assume disjoint coverage.
- `slice_cover` builds the specific tail-cover list for a fixed
  sample label by filtering charts containing that label and dropping
  their first field. It proves that every tuple in the remaining
  complete Cartesian slice is covered with the same two-label cap.
- `recursive_slice_bound` inducts on the sample factor list, applies
  the tail bound separately on every slice, then uses the incidence
  charge and the exact integer ceiling inequality.
- `five_cube_twenty` specializes to three distinct-label lists of
  size five. The nested bounds are
  (lceil5/2ceil=3),
  (lceil5\cdot3/2ceil=8), and
  (lceil5\cdot8/2ceil=20).
  Thus any such cover of the full 125-tuple sample needs at least
  20 charts, stronger than the simple 16-chart volume bound. No
  numerical optimum or claim of a realizable 20-chart cover is made.

The hypothesis of two labels per field is supplied here by an abstract
support list. Z425 proves it for the projected coordinate blocks of
an actual wholly legal GF(2) affine chart when its label witnesses are
checked. G431 must separately supply actual common-time native
checkpoint samples with the full Cartesian product, actual chart
legality and coverage, all fixed-D transport guards, and canonical
positive failures. Neither that native construction nor any Segre
rank lower bound or bounded-arithmetic proof is claimed in this file.
For a different coordinate order the theorem can be re-applied to
the corresponding ordered factor list; explicit permutation
transport is not separately implemented.

Checked Lean 4.26.0 / Std with Z361/Z425:
```sh
mkdir -p /tmp/atg-lean441
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean441/EncodingCount.olean research/atg/proofs/EncodingCount.lean
LEAN_PATH=/tmp/atg-lean441 "$L" -o /tmp/atg-lean441/AffineOneHot.olean research/atg/proofs/AffineOneHot.lean
LEAN_PATH=/tmp/atg-lean441 "$L" research/atg/proofs/SliceIncidence.lean
```
Exit 0. `incidence_commute` reports `[propext, Quot.sound]`;
`recursive_slice_bound` and `five_cube_twenty` report
`[propext, Classical.choice, Quot.sound]`. No sorry/custom axioms.
