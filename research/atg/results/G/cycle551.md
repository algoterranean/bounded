# G551 — Sparse higher-degree monomial libraries via packing omissions

Finite extension of G535/G543 and actual PI210 monomial tag graph. Fix b≥2,d≥3,h≥bd; independent Boolean tags on [h]. The library retains every nonempty subset of size<d and all d-subsets except an omitted family H. This report gives a general explicit safe omission count and exact saved direct-AND serialized clause length, not a general optimality theorem.

## 1. Local packing sufficient for full union coverage

Assume each (d−1)-subset of [h] is contained in at most λ members of H, for a nonnegative integer λ satisfying

    λ b < d(b−1)+1.                                                 (1)

For every W of size N=bd, double-count (d−1)-faces within W of missing d-subsets:

    d |H∩binom(W,d)| ≤ λ binom(N,d−1).

Now choose a uniformly random partition of W into b blocks of size d, solely as a finite counting device. Each given d-subset belongs to the partition with probability b/binom(N,d) (symmetry and exactly b blocks). Thus the mean number of omitted blocks in a partition is at most

    b λ binom(N,d−1) / [d binom(N,d)]
      = λ b/(d(b−1)+1) < 1.

Because this is the mean of nonnegative integers over finitely many partitions, at least one partition has zero omitted blocks. Therefore every W is a union of b selected d-sets. Every smaller U≤bd extends to such a W, and restricting its partition to U gives at most b nonempty blocks, each either a selected d-set or a retained lower-degree subset. So the exact union family U_b is all subsets through degree bd, not merely the top layer.

This proof is deterministic existence by finite averaging: a partition can be found by explicit enumeration (constant per W for fixed b,d); no randomized native computation or source hypothesis. The maximal integer λ allowed by (1) is floor(d(b−1)/b), at least one for d≥3,b≥2. The strict inequality is material; a mean exactly one allows every partition to be blocked.

## 2. Explicit many omissions using residue classes

Label the h independent tag indices 0,...,h−1. Classify every d-subset by the sum of its indices modulo h. In one class each (d−1)-subset extends to at most one d-subset: the missing index must be its unique residue complement; if it already occurs the attempted extension is invalid. Any union of λ distinct residue classes therefore satisfies the local packing cap in §1.

Choose the λ largest classes (tie-break numerically). If Q is the number of omitted gates then

    λ binom(h,d)/h ≤ Q ≤ λ binom(h,d−1)/d.

The lower bound is because the mean size of the largest λ classes is at least the mean over all h classes; the upper bound is the packing incidence bound on [h]. This is an explicit construction for **every** h≥bd, no design-existence theorem required. For fixed b,d, Q=Θ(h^(d−1)); in particular d=3 saves quadratically many cubic gate coordinates versus all nonempty degrees≤3 (b=2 permits λ=1; b≥3 permits λ=2). It does not save a constant proportion of all d-gates asymptotically.

For comparison, the general necessary condition at each W is a partition avoiding H, so H cannot include the entire local link of any single vertex in a bd-set. Our sufficient packing condition is stronger than this necessary condition and is not asserted optimal. The averaging-based bound itself cannot be weakened to “mean≤1” without more structure: on W of size bd omissions consisting of every d-set containing one fixed vertex hit exactly one block in every partition. Such an obstruction is not claimed to satisfy the same local λ cap.

## 3. Actual exact direct-clause width saved

Under D536/PI210's direct encoding, independent names are a_i=m+1,...,m+h (corresponding to indices 0,...,h−1). Put the fixed all lower-degree non-singleton gates first, count A=Σ_(t=2)^(d−1) binom(h,t), and then top gates (count C=binom(h,d) in full library or C−Q after pruning), giving consecutive fresh names. All gates are forced by the actual direct clauses (-z∨x_i) for i∈I, and (z∨∨_{i∈I} -x_i). D536's exact original raw cost per gate size d is

    g(I,z)=24d+12+3(d+1)z+6 Σ_{i∈I} a_i.

The lower gates and tag units exactly coincide; renumber the retained top gates consecutively in any order (same coefficient for z, independent tag names fixed). The raw clause saving compared with every top gate is exactly

    ΔW = (24d+12)Q
         +3(d+1)Σ_(j=C−Q+1)^C (m+h+A+j)
         +6 Σ_(I∈H)Σ_(i∈I) a_i.                                 (2)

All terms are nonnegative and Q>0 with λ≥1. Formula (2) already includes shifted auxiliary names, not just the omitted literals. For fixed b,d and h tending to infinity, ΔW=Ω(h^(2d−1)) uniformly in m≥0: Q=Ω(h^(d−1)), C=Θ(h^d), Q=O(h^(d−1)), so the displayed top-name sum includes Q terms each Ω(h^d). For fixed m this is also Θ(h^(2d−1)); general m contributes Θ(Qm). This concerns only direct clauses and their unpadded serialized width. Shared-parent layouts, alternate encodings, actual target cut balance, exact tautology residues, D's positive eligible replies and original on-time posttests remain separately charged/checked. No minimum raw width among all higher-degree libraries is claimed.

The algebra of every genuine verifying new output remains exactly the retained monomial suffix, hence full rank Σ_(j=0)^(bd) binom(h,j) on a separately acquired actual successful sample with fewer than 2^(h−bd) holes, by PI210/G535. No outcome of the original native e is inferred from the matching argument. In particular the construction changes the legal positive targets and does not relate arbitrary old solver outputs before and after the change.

## 4. Controls

`experiments/library551.py` tests residue packing, exact omitted block expectation inequalities, actual partition existence on small full scans and sampled larger sets, explicit union closure on small libraries, and exact D536 Track_A serialized cost formula.

Control result: `packing layouts=11; top matching tests=1362; exact small union closure=5; native serialized width savings=21`.
