# E373 — Activity-sensitive simultaneous switching and wide raw gates

Loop17. Extends E316's simultaneous connectivity switching by charging the number of *active* child predicates on encoding graphs rather than physical fan-in. As a consequence arbitrary first-layer gates reading almost quadratically many raw matching bits can be allowed, and arbitrary wider sparse-value gates can be mixed at subsequent layers. This is a genuine circuit-presentation extension, not another reindexing of E365 parity profiles. It does not establish a lower bound for unrestricted unbounded parity/threshold or close the bounded-multiplier F=Θ(L5) gap in arbitrary joins.

## 1. Moment-sensitive switching lemma

Use precisely E316a's full layered matching promise G(N,k), restriction R(N,k,ell), positive width-r disjunctions f_1,...,f_J, and integers s≥1 with s≤N/3 and 4r²s²k<ell. For a uniform full graph G, let

    b(G)=#{j : f_j(G)=1},         B_s=(E_G b(G)^s)^(1/s).

Then, for an absolute C, the probability of failing to obtain a **single** common vertex-direction query tree of height at most 4r²s for the J outputs is at most

    [C r (2k)^r ell^(r+1) max(1,B_s) / N]^s.                 (1)

In particular a deterministic bound b(G)≤B lets us replace J by max(1,B) in E316 even if J is polynomial or larger in N. A family of pairwise mutually exclusive output predicates (e.g. one-hot row) costs one. If each predicate may be complemented relative to a fixed baseline vector, apply the lemma to the deviations from baseline and recover every original output by reversing the flips; complements of child decision trees have positive width-r disjunctions, as in E316.

**Proof.** Keep E316's bad event, independence witnesses, canonical selection, trimming T to T', and partial paths U exactly unchanged. Every bad rho has at least an e^(−1)ell^(−rs) fraction of its full completions encoding it, by the same path extension count. Fix such an encoding graph G. In the decoder at each stage, there is an original selected term still contained in the current partially deleted graph. Its child label belongs to the set A(G)={j:f_j(G)=1}, since the term is true on original G (the current graph is a subgraph). A(G) is known to the decoder from G and the fixed list of predicates. Supply the rank of the chosen label in this set, not its absolute index among J. This costs b(G) choices. Within its child, use the first currently contained term in the fixed order and select the indicated outside-rho∪T' edge, exactly as E316; that term exists and must have such an edge because the chosen child is not identically one under rho∪T'. The path deletion and retained T' layer indices work identically, recovering s distinct live paths. Nontriviality is still per chosen child, not a statement about their union.

Thus for fixed G the number of bad restrictions it encodes is at most

    (C_0 r)^s (2k)^(rs) b(G)^s binom(N−s,ell−s).

If b(G)=0, it encodes none. Average over uniform G. The incidence measure for (rho,G completing rho) is uniform whether first sampling rho then a completion or first sampling G then ell of its N full paths: every rho has (ell!)^k completions and every G exactly binom(N,ell) compatible restrictions. The probability that a bad rho is encoded is at most

    (C_0 r)^s (2k)^(rs) E b(G)^s · binom(N−s,ell−s)/binom(N,ell).

Divide by the lower encoding fraction e^(−1)ell^(−rs), use binomial ratio≤(ell/(N−s+1))^s≤(3ell/(2N))^s, and absorb constants. This proves (1). On a nonbad rho, E316's common maximal jointly consistent independent-term collection and vertex queries are unchanged, hence all children are determined in ≤r rounds of at most 4rs queries. The proof requires no efficient enumeration of A(G) in the encoding argument. J is finite but otherwise not charged in the decoder; this is a counting injection, not a decoder running-time claim.

The moment version is useful for rare high-support events as well: if b≤B except on fraction δ of full graphs and always b≤J, then B_s≤B+J δ^(1/s). This is a sufficient bound via E b^s≤B^s+δ J^s. At later restrictions the distribution used is uniform on the relevant residual matching promise, not the original unconditioned distribution. One cannot assume sparsity moments automatically persist under arbitrary restriction histories.

## 2. Concrete wide-gate front: almost W² raw bits per arbitrary gate

Let a first-layer arbitrary Boolean gate inspect J distinct raw matching-edge bits in G(W,k), with k≤(ln W)^2. Negated bits and repetitions may be folded into its truth table; constants also harmless. Let b be the count of selected raw edges present on uniform G. For integer t≤s≤W/2, (b)_t counts ordered t-tuples of distinct selected true edges. If such a tuple is inconsistent, its probability is zero. Otherwise let t_j be the number of its prescribed matching edges at layer j. Uniform independent perfect matchings give exact probability

    prod_j 1/(W)_(t_j) ≤ (W−t+1)^(−t).

Consequently E(b)_t≤(J/(W−t+1))^t≤(2J/W)^t. Expanding the ordinary moment in falling factorials,

    E b^s = sum_(t=1)^s S(s,t) E(b)_t
           ≤ s^(s+1) max(1,2J/W)^s,

since S(s,t)≤t^s≤s^s. Taking s-th root gives

    B_s ≤ 2s max(1,2J/W).                                  (2)

This is for arbitrary selected positions across all matching layers, not a random gate wiring assumption.

Fix 0<epsilon≤1 and permit **every first-layer arbitrary gate to read up to W^(2−epsilon) distinct raw matching bits**. Ordinary unbounded AND/OR/NOT remain unrestricted in the usual sense. Later layers are E349 ordinary and arbitrary small-fan-in gates, or arbitrary gates with baseline deviations ≤K on the actual residual promise (or the moment version of this bound as specified below). Let M≥W² count gates and wires after all endpoint copies; U=ln W, T=1+ln M/U. Apply at the first stage

    r_0=1,
    ell_0=floor(exp(epsilon U/8)),
    s_0=ceil(8T/epsilon).

If ln T=o(U), then s_0=W^{o(1)}≤W/2, 4s_0² k<ell_0 eventually. By (2),

    ln max(1,B_(s_0)) ≤ (1−epsilon)U + O(ln(s_0+2)).

With r=1, the logarithm of the switching base in (1) is therefore

    ln C + ln(2k) + 2 ln ell_0 − U + ln max(1,B_(s_0))
       ≤ −3epsilon U/4 + o(U) ≤ −epsilon U/2.

For ordinary unbounded OR use its union width-one disjunction and J=1; AND via complement, NOT exactly. All first-layer gate failures are at most exp(−s_0 epsilon U/2)≤exp(−4TU), and the M-gate union bound picks one successful common restriction. It leaves u_1=ln N_1≥epsilon U/16, a_1=U/u_1≤16/epsilon and r_1≤4s_0.

For subsequent stages take E349's ell_i, s_i, r_(i+1), and a_i recurrence, where ln K bounds either the actual arbitrary fan-in or the effective moment activity B_(s_i) after any earlier chosen restriction. The initial vector log(r_1+2),log(a_1+2) is O_epsilon(1+ln T). Thus E349's same spectral argument, with a larger fixed C_epsilon depending only on epsilon, gives

    H=C_epsilon(1+ln T)lambda^D,   lambda=(3+sqrt 5)/2,

dominating all x_i,y_i through D. Sufficient hypotheses are exactly of E349 form:

    H=o(ln U),     ln(K+2)=o(U exp(−H)),     exp(H)<k≤U².

They imply ln T=o(U) as used above. At later stages the base estimate is identical with B_(s_i) in place of physical fan-in: all small gates obey the current promise bound, and union bound over M gates selects a common restriction. Previous trees do not grow. Residual width≥2 and height<k contradict exact PMM by the unused-layer transposition, after copying endpoints as in E316. Gate moments can be assumed for every possible preceding restriction history satisfying the size/width bounds, or certified along one actual inductively selected sequence of common-good restrictions whose current residual moment bounds hold (not isolated certifications for incompatible choices); a deterministic all-input sparsity condition is enough. No unconditioned average over earlier restrictions is silently substituted for the needed residual bound.

Thus the E349, E357, E365 size/depth/fan-in lower bound examples persist for circuits with these new extremely wide arbitrary first gates. For example, fixed depth, polynomial size, k=floor(U/2), arbitrary first-layer raw fan-in W^1.99, and later arbitrary subpower near-power caps of E349 are excluded. This is stronger than the old arbitrary-small-fan-in gate-presentation restriction and does not follow by replacing the wide gates with truth tables of allowed size. A gate on all W² entries of a matching is not justified: J/W is then W, losing the required first-stage bound. Indeed such a gate can compute arbitrary properties of a whole permutation.

For a structural **native witness obstruction**, apply the same result whenever an actual circuit computing a checked positive trace admits the specified wide raw front after L22 serialization and the endpoint projection. It is essential to verify that the first-layer large gates truly read raw matching variables or their literals after serializer composition; general arbitrary gates reading computed descriptor fields need not meet this. This is not a statement about arbitrary full proof witnesses.

## 3. Composition-closed sparse-value extensions and approximate degree

There is also a directly closed named class extension using sparse-value gates at *any* level. In a padded circuit require each special arbitrary gate, possibly of superpolynomial physical fan-in within the charged wire budget, to have a fixed baseline vector z such that on **every external Boolean input** its incoming vector differs from z in at most B(u) coordinates. A usual cap may also permit unrestricted arbitrary gates of fan-in≤B(u). Use E365's size exp(O(U L4^a)), fixed depth, polynomial output and effective B≤exp(U exp(−cF(u))) with an admissible profile F. Alternatively use the E349/E357 resource regimes and their original padding closure.

This is a semantic restriction on the entire gate-input function, not just on the gate's truth table, and may depend on the chosen circuit; no efficient certificate-verification procedure claimed. Composition preserves it because each special gate receives its original subcircuit external bits, and the condition holds for all of those inputs (including malformed padded encodings if present). Polynomial replication and length multiplexing preserve it as well; newly introduced selectors are ordinary gates. Size/wires and output bounds remain as before. The effective cap B is stable under E365's padded comparison. The named universal hull therefore satisfies old V⁰ and bounded checking/selection closure, and realizes all earlier E365 axioms for the chosen profile. On the hard PMM promise the deviation property persists through every restriction. Reverse baseline bits before applying (1) (the tree representations of child complements have the same width). E349 with effective cap B excludes PMM and hence bare L⁺ by the unchanged checked witness extraction. The all-external-input sparsity requirement is deliberately stronger than merely assuming actual hard inputs have sparse gate values: the latter alone would not justify term-hull composition.

**Finite-field degree survives this enlargement.** For an arbitrary Boolean function f of J bits whose actual input vectors are within B Hamming distance of a fixed baseline z, flip coordinates with z_i=1. For every subset S⊆[J] of size≤B choose coefficients a_S by finite Möbius inversion from f's values on 1_T with T⊆S (after flipping):

    a_S = sum_(T⊆S) (−1)^(|S|−|T|) f(z xor 1_T).

Over any field the polynomial sum_(|S|≤B) a_S prod_(i∈S)y_i agrees with f on every vector y of support size≤B; on such a vector all terms outside its support vanish, and inversion recovers f exactly. Thus this gate has an exact degree≤B polynomial **on its actual sparse input domain**, with no arity charge. Baseline flips preserve degree. In the standard random-form approximation argument, if all ordinary gates are correct on true Boolean predecessor values, inductively every sparse gate is evaluated on its true sparse vector, so exactness there suffices; no claim outside the domain. Consequently the E365 F₃ approximate-degree bound and L364 F₂ bound with dedicated XOR survive with effective arbitrary cap B. The same parity and count separation axioms remain unavailable in these larger named sparse-value semantic hulls. One may also allow rare deviations above B for approximation only when their probability on the relevant free cube sums to ≤1/16 over such gates, choosing parameters to leave the remaining error budget for ordinary gate approximation. This last observation is not a compositional hull claim.

These are strictly broader *allowed circuit presentations* (a single gate may have fan-in far over the old cap on semantically sparse predecessors), not a proven strict inclusion between minimized function classes, or an additional old-language axiom separating the enlarged hull from the previous one. The result nevertheless gives a stronger structural test for possible full-trace witnesses. In particular a physical wire count or large fan-in alone is not a sufficient escape from the lower bound if the actual activity is sparse.

## 4. Unconditional upper cut for arbitrary finite joins of PI188 stages

A separate consequence clarifies what can be proved about joins crossing s≥p. Let J be the old-language join of any nonempty finite list of stages T_(s_i,p_i) or V_(s_i,p_i,q_i) of PI188. Define S=max_i s_i, P=min_i p_i, and Q=min among present q_i if any. If no counting coordinate is present, omit it. Allow S≥P; if Q present then P<Q because each count-containing stage has p_i<q_i, and taking its index achieving min Q gives min P≤p_i<Q. Use the same fixed-depth polynomial-output semantic class with size exp(O(U exp(C L5^S))), dedicated XOR cap exp(U exp(−c L5^P)), and arbitrary Boolean cap exp(U exp(−c' L5^Q)) if Q exists. Without Q use arbitrary cap at P. All PI188 witnesses and common A4 are realized by the original path expansion and exact guard circuits, irrespective of the comparison S versus P. Padded closure and finite witnessed extraction remain valid, because neither invokes switching. Thus F₃ approximation excludes full parity from this join and excludes every stronger parity guard P_(p')^5, p'<P. Exactly as PI188,

    ln Δ≤O(U exp(−c L5^P)+L2+L5^S)=o(U),

and on the guard at p'<P the log-degree/log-r ratio tends to zero. With count coordinate Q present, F₂ approximation ignoring dedicated XOR excludes full count and every stronger count guard at q'<Q by the same calculation. If no Q is present arbitrary gates at P plus the F₃ obstruction already suffice for proper upper separation. In all cases J is strictly included in TV⁰ since full parity is a TV⁰ theorem. This result extends to arbitrary (even undirected) unions of PI188 stages by finite-proof containment: each proof uses a finite list and hence has some finite S and positive P, still excluding full parity. If no stage contains a counting axiom, the F₃ parity omission also excludes full count by bounded repacking; with count stages the F₂ proof applies to finite lists. Thus their entire old-language join is a proper subtheory of TV⁰. The proof does **not** give L⁺ nonproof for a crossing finite join (S≥P). If S<P, PI188 already does.

The same strict upper argument works for joining the E365/L364 parity/count unions with the PI188 stages: in each finite proof choose maximum product-size exponent S among its PI188 stages, the asymptotically smallest effective parity profile and arbitrary-gate profile among the finitely many named parity/count grants (dedicated XOR exact), and then approximate. All relevant profiles locally satisfy F=o(L2), F→∞; the log-size double logarithm remains O(L2+L5^S). This excludes full parity/full count without requiring F≫L5^S. However PMM exclusion still needs a compatible size versus **effective** fan-in margin; nothing here gives it for arbitrary crossing joins.

## 5. Limit and next concrete direction

The activity-sensitive lemma offers a genuinely different way to pay for large gates: joint true-output multiplicity or high moments, not their syntactic fan-in. It also proves a broad raw-input front theorem unconditionally via matching factorial moments. The remaining challenge for arbitrary parity/count tier joins is to prove a structural activity bound after arbitrary composition, rather than assume it. A parity gate on many derived dense Boolean predicates may have large activity (even after a fixed baseline flip); sign-changing truth tables could still cancel, but (1) does not exploit such cancellations. The F=Θ(L5) barrier for arbitrary dense gates remains; no general ACC⁰/TC⁰ or full bounded-arithmetic endpoint lower bound is claimed, no external priority claim, and the new switching theorem is not Lean-formalized.
