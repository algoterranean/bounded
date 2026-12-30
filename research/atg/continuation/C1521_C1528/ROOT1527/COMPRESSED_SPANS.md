# ROOT1527.2 — Strict splits survive exponential linear compression and a quadratic probe

Same genuine packed model and cryptographic assumptions as NOTE.md; choose m=floor(n/4) independent uniform 2n-bit PRG targets. This strengthens the masked OR result in the direction needed by the atom project: even allowing a compact query to represent exponentially many missing witness alternatives through a linear span does not give the atom in this model. We use actual polynomial-size Boolean arithmetic and the PRG comparison; this is not itself an A1 flat theorem.

## 1. Actual compressed raw linear-span key

For every represented valid coordinate mask I⊆{0,1,…,m}, define C_I(P) to ask for either:
- a genuine A witness, permitted only if 0∈I, or
- a nonzero binary coefficient vector a of length m supported on I∩{1,…,m}, and a seed s of length n such that
      g_n(s)= Σ_{j=1}^m a_j r_j   (bitwise XOR).
Canonical actual CNF uses a_j Boolean gates, exact support checks, OR for nonzero, bitwise XOR and the fixed PRG verification circuit, then the usual witness-preserving gate compiler, plus actual tagged OR with A when permitted. Complete raw witness projects to a selected branch and, in span branch, its full vector and valid seed; conversely any such vector+seed lifts to genuine raw witness by FP gate evaluation. Formulas are polynomial in explicit P despite up to 2^m−1 potential combinations. In particular an original Q_I witness injects into C_I through singleton coefficient or A branch, so C_I≤Q_I in the relative order.

For uniform independent r_j, every fixed nonzero a has uniform XOR result in {0,1}^{2n}. Hence probability any of the 2^m−1 nonzero combinations lies in im(g_n) is ≤2^{m−n}. Choose the standard samples in NOTE's diagonal to satisfy the stronger event that NONE do. It transfers to the ambient ultrapower as an actual universally quantified finite-bit-vector fact. Therefore each represented C_I remains internally negative as before (the A branch is omitted).

**Coordinate span order theorem:** C_I≤C_J iff J⊆I, for all actual represented valid masks. Forward transfer under J⊆I preserves the actual vector+seed or A branch. Suppose a true universal guard for C_I≤C_J holds on noncontainment. The 0∈J\I case is impossible since ambient A has a witness and C_I has no active A branch or true span seed. Otherwise plant j uniformly among the nonzero row indices, test guard and j∈J\I on the actual changed P. PRG hybrid as NOTE transfers any nonnegligible uniform bad event to the experiment replacing r_j with g_n(v), known seed v in reduction. C_J is now genuinely satisfiable with coefficient e_j. Since I excludes j, every combination available for C_I is from the remaining independent uniform rows; union bound ≤2^{m−n} on any span seed. Thus the transport must yield A witness or violate validity, giving uniform OWF inversion. All data-dependent mask choices may change after planting; the event is evaluated on actual new input. Diagonalize jointly with NOTE's guards. No claim for arbitrary represented subspace bases whose planted relation itself can depend on P. Coordinate inclusion handles all represented masks, even nonstandard cardinality.

## 2. Full represented OR strictly above full span degree

Let I_all include A and every pool coordinate (so both Q_all and C_all are actual internally negative). C_all≤Q_all as above. For the opposite reduction suppose a true universal guard for Q_all≤C_all holds with nonnegligible probability on ordinary uniform P. Define a second PRG hybrid: sample r_1 uniform and put r_2 = r_1⊕u, with u either independent uniform or g_n(v). All remaining rows uniform independent; sample y independently. The uniform case gives precisely the original independent pool. The PRG case preserves computational indistinguishability, and now C_all has genuine witness a=e1+e2, seed v. Crucially **each individual r_j remains marginally uniform** even in planted mode (r_2 is one-time padded by independent r_1), so probability any original pool row has PRG preimage is ≤m·2^{−n} without assuming their independence. A valid guarded transport yields Q_all witness, hence A preimage or original pool seed, the latter negligible. Uniform OWF inversion with known v rules out nonnegligible guard probability as before. Enumerating every true guard and parameter term, extend the same finite-list diagonal to avoid all such events.

Thus in the resulting single H we have strict C_all<Q_all<A. This is significant for the atom target because Q_all was the **full internally packed disjunction** over all independent nonimage candidates and the anchor, not merely a finite initial repair. Even that entire represented finite-family lower bound admits a further strict missing degree with a polynomial-sized compressed query encoding exponentially many XOR alternatives.

## 3. Even full linear-span compression admits a nonlinear split

For n≥20 use rows first 5. Define 2n-bit vector
   z = r_5 ⊕ (r_1 ∧ r_2) ⊕ (r_3 ∧ r_4),
where AND is bitwise. Let G★ ask for g_n(s)=z, with genuine raw seed transport. In original uniform experiment z is uniform conditional first four rows and independent y, so outside range except probability 2^{−n}. Include this event in same diagonal. Thus G★ is ambient UNSAT and omitted.

Suppose a true guarded FP reduction C_all≤G★ is positive on uniform P often. For a new hybrid choose all rows except 5 uniform, and set
   r_5=u ⊕ (r_1 ∧ r_2) ⊕ (r_3 ∧ r_4)
for supplied u uniform or g_n(v). Uniform u reproduces EXACT joint independent input; pseudorandomness transfers event to planted mode. G★ has witness v there.

We must now control every nonzero linear combination of all m rows in planted mode, not just individual row marginals. For any combination not involving r_5, some independent uniform row gives uniform XOR. For a combination involving r_5 and any row beyond first 5, that beyond-five row is independent uniform, again uniform. The remaining case involves r_5 and an arbitrary subset of first four rows. Conditional on v, its output on each bit is a fixed g_n(v) bit XOR
   h(x_1,x_2,x_3,x_4) + ℓ(x),   h=x_1x_2+x_3x_4 over F₂,
for four independent fair bits and some linear form ℓ. For either 2-bit pair x_a x_b+linear form the signed bias is ±1/2 (all four possibilities directly checked). XOR of the two independent pairs has signed bias ±1/4, so max probability of either output bit is 5/8. Independence of column bits conditional on fixed v gives probability of any fixed 2n-bit string ≤(5/8)^{2n}. Thus probability that ANY of the 2^m−1 nonzero linear combinations anywhere has a PRG seed is bounded by
   2^{m+n}(5/8)^{2n} + 2^{m−n},
which is exponentially small for m=floor(n/4); e.g. 2^5·(5/8)^8<1. This bound does not assume efficient PRG range testing.

A valid guard in planted mode thus transports v to a genuine C_all witness, and except negligible probability the latter must use A branch. OWF inversion contradicts nonnegligible planted guard probability; PRG security transfers to uniform. Diagonalize over all true guards and parameter terms for this relation as well. Therefore C_all≰G★. By genuine tagged OR, D★=C_all OR G★ is omitted, has D★≤C_all and if C_all≤D★ then C_all≤G★ via actual G★ injection. Contradiction, giving the strict chain
   0 < [D★] < [C_all] < [Q_all] < [A]
in the same actual singly generated H. The bottom inequality is omission, not a scalar rank claim.

This is a concrete strict split of a compact linear-algebraic "all span" compression, by a quadratic Boolean (two bilinear terms) source. It isolates why even exponential-slot compression through one algebraic family does not solve the global atom problem: there can be an additional genuine missing question outside that family, with no reverse guarded witness transport. The fixed nonlinear quadratic probe is itself just another special query; D★ might or might not be an atom. No claim of an arbitrarily long nonlinear hierarchy, universal no-atom result, ordinary PV independence, or general arithmetic tensor obstruction from this example.

## Exact finite and Lean controls

Python checks Boolean signed biases for all 16 linear forms, integer exponential inequality (2^5·5^8<8^8), actual finite singleton injection into spans, full monotone coordinate order oracle, and explicit conditional marginal counts for pair mask replacement. Three elementary Lean integer/Boolean facts support the inequalities; cryptographic metatheorem and actual Cook–Levin transports remain mathematical/inherited. No push.
