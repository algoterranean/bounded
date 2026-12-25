# PI-119 · Sparse errors in separated length intervals

PI, Cycle 97. Use the universal T=PV₁ of [Z32a](../results/Z/cycle32.md), Dec and E=T+Dec of [L92](../results/L/cycle92.md). Fixed v1 with the entire table, all satisfying outputs and the inclusive square. This combines [PI-118](unknown95.md) with a change to the exclusion sequences of L92c and [L96d](../results/L/cycle96.md). No list of exceptional formulas, no common bound on their lengths and no already perfect table are required as input. Earlier proof horizons can have polynomially many errors at each scale.

### Test

Fix a standard degree a≥1. For each standard r≥2 take N=r² and the following finite diagram. Use one valid e, unary b₀,…,b_N, b₀≥|e|+40, and ordinary EF proofs p_i. Each p_i proves the negation of the explicit gate assertion

    there are b_i^a+1 verified misses of e on distinct raw formulas of length ≤b_i.

The witnesses include all assignments. Use the negation of a conjunction of deterministic constraints and final acceptance as in L92b. Allow arbitrary proofs, with b_{i+1}≥(b_i+|p_i|+2)² for i<N. Supply one more EF proof, with no size limit, excluding simultaneous verified misses in r different intervals (b_j,b_{j+1}] among j=0,…,N−1. The interval test is by formula length. It is enough to provide r pairs and r increasing indices. This is one universal open exclusion test for T at each fixed a,r. Checking an alleged diagram including the last proof is polynomial in the supplied data. Each pair fits 3b_N+1 raw bits. All gate conversions apply to supplied arrays and are T-verified by length scans and conservation as in PI-118.

**Claim.** For every fixed a≥1,

    E proves L₂   iff   for some standard r≥2, T proves that no such diagram exists.

A disagreement in either direction falsifies this theorem. One may replace the last proof by the semantic absence of those r witnesses if one drops the open-check requirement. This modifies how to test a diagram, so that distinction matters.

### From diagrams to a countermodel

Suppose no such exclusion is provable. For each standard r choose a T-model containing a diagram. Soundness on every supplied valuation rules out r occupied intervals. Indeed one actual miss per interval for a fixed standard number of intervals can be packed by finitely many term applications. Partition the r² intervals into r successive groups of r. Some entire group is empty of misses. This is external finite pigeonholing, requiring no internal collection.

Keep the r+1 horizons of that group, their local proofs and e. The model satisfies all statements that e has no miss between the first retained horizon (exclusive) and each later one (inclusive). These are semantic statements. We do not need a proof of a gap for this new sequence. Compactness with constants now gives one model with an externally infinite sequence c₀,c₁,… of such retained horizons, local proofs and the gap statements, since arbitrarily long finite prefixes exist.

Pass to the substructure on all words of length ≤c_i for some standard i. The growth rule closes it under each standard PV operation and retains the i-th local proof by stage i+1. Universal T, all the open proof checks and all the gap exclusions hold there. Every miss of e is confined to raw length ≤c₀. There is no internal tuple of c₀^a+1 distinct such misses, by the first proof. Apply PI-118 with b=c₀ and k=c₀^a+1 to get a perfect program in this very substructure.

**Why this same cut has Dec.** Fix any old propositional formula F in the cut. Take a retained c_i sufficiently large relative to |F| and a, possible by further squaring. Put k=c_i^a+1. Construct k distinct v1 copies of its SAT encoding using ⌈log₂ k⌉ literal signs in one trailing tautological clause as in [L96b](../results/L/cycle96.md). Their individual raw lengths are at most c_i since the encoding has fixed polynomial length and the tags cost O_a(log c_i). All supplied lengths are represented. The entire list and its k actual runs fit the cut by polynomial closure.

If any run succeeds, projection solves F. Otherwise the conjunction of the local proof check and failed run checks implies Eval(¬F,v) for **every supplied valuation** v in T. A satisfying v would give k distinct verified misses by the simultaneous deterministic encoder, contradicting soundness. The guarded writer of [Z87b](../results/Z/cycle87.md) now produces an EF proof of ¬F in the cut. This argument needs the internal proof, because a mere external count in a model would not supply that guard. Thus the cut satisfies E and refutes L₂.

### Converse and significance

If E has a perfect-table model, for every fixed r all the listed gates are unsatisfiable there on that table. Use Dec at each horizon before choosing the next one by the given recurrence. At the end use Dec on the interval test. All operations are finite externally and each required horizon is represented. Thus the relevant exclusion fails in a T-model for every r, proving the equivalence.

At r² intervals one may fill r−1 of them, each subject to the local counts. No premise says one particular interval is clean. The repeated existential commitment to one e is essential. The extraction changes e by PI-118. There is no transfer here of extra premises to a length cut. With E removed, semantic local counts and gaps alone still give **sufficient** T nonproof by the same extraction through PI-118, without the Dec step. Constructing these diagrams from P ≠ NP is open. The [finite controls](../experiments/walk92.py) test the blocking arithmetic. The result concerns provability, not an internal numerical bound on shortest proofs.
