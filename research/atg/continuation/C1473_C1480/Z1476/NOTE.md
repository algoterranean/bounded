# Z1476 — Actual E selector sectors and a unit-precision obstruction to naive tensor-power Boolean labels

**Scope.** ROOT1471's approximate rank and adelic criteria target L1469's actual finite ordinary-equational diagrams E, rather than stronger standard U model feasibility. Here analyze a natural nonrelativizing matrix realization of the actual PV selector identities and mixing (including fresh Skolem output maps), with arithmetic selector `M(B,X,Y)=BX+(I−B)Y`. We prove that the actual ground mixing equations themselves force approximate Booleanized labels to be almost commuting idempotents, hence finite Boolean sectors after small rank repair. We then show a precise strict per-copy obstruction: independently tensor-powering nontrivial complementary Boolean labels violates an actual E NOT/mixing consequence by an asymptotically full-rank integral primitive defect that survives every prime/precision. This is not a generic SAT-width argument; it comes from elementary ordinary source selector equations, before any checker-specific source coverage. It rules out a tempting ATA approximation scheme, not arbitrary noncommutative/p-adic models, and does not prove the desired noncollapse. No push/commit.

## Z1476.1 Actual source equations force commuting projection labels in the natural arithmetic selector

Let Δ be any finite ordinary E diagram. For the finitely many Booleanized ground conditions b=sg(t) of interest, augment Δ with the following genuine ground instances of the ordinary PV identities already included in L1469's E; no new semantic SAT assertion. Include standard constants 0,1 and actual selector identities:

    M(b,b,0)=b,  M(b,x,x)=x,  M(b,1,0)=b,
    M(b,0,1)=¬b (the last derivable from NOT mixing and truth values below).

The equation `M(b,1,0)=b` is an ordinary PV theorem by splitting on b=sg(t), so may be added directly or derived using the earlier equations. For each pair of Booleanized labels b,c add the actual selector-mixing instance for the **function symbol M** with selection by b and argument tuples `(c,1,0)` and `(c,0,0)`:

    M(b,M(c,1,0),M(c,0,0))
       = M(M(b,c,c),M(b,1,0),M(b,0,0)).          (E-MIX)

Also add mixing for the actual Boolean NOT function f=not and tuples 1,0:

    M(b,not(1),not(0)) = not(M(b,1,0)),
    not(1)=0,  not(0)=1.                        (E-NOT)

These are genuine fixed ground instances of the same source E equations, not new arbitrary operator laws. Ground terms c,b may themselves involve old source functions or the fresh Skolem s; mixing for M/NOT uses them just as elements of the term algebra. Their values may be completely nonstandard. No use standard universal checker truth. A finite augmentation of Δ cannot make original noncollapse easier; a successful approximate construction for unrestricted ordinary E must handle these elementary ground tests as well.

Consider an approximate matrix realization over field K_n, dimension n, with constants 0,I (or rank-close to these, absorb their errors), actual selector represented by shared map `M(B,X,Y)=BX+(I−B)Y`. Other old and Skolem maps may be arbitrary shared rank-Lipschitz maps as in ROOT1471, not necessarily coordinatewise or polynomial, and NOT need not be prescribed affine. Each displayed equation residual and each relevant application defect has rank ≤ε_n n, ε_n→0. Number of these ground instances fixed. Arithmetic selector is uniformly rank-Lipschitz with one unit per argument: change B keeping X,Y gives `(B−B')(X−Y)`; change X or Y gives left multiplication by B' or I−B', and telescope. Thus elementary ground substitutions propagate O(ε_n n) residuals, constants independent of n, places or field.

Write B,C for matrices assigned to b,c. The first equation becomes `B²≈B` (rank difference O(ε_n n)). In E-MIX, the four elementary selector applications become C,0,C,B,0 at respective positions, so equality reduces to `BC≈CB`. In E-NOT, mixing and exact Boolean truth values give `not(B)≈I−B`. Crucially this last relation is forced by actual mixing even if one did not initially choose the natural affine NOT map. For an exact matrix realization these identities are exact. Therefore in this particular natural selector algebra approximate Booleanized tests cannot have freely noncommuting large-rank defects while satisfying these finite actual E constraints. This theorem is conditional on the displayed matrix form of the selector, not a claim all possible approximate operator realizations must use it.

## Z1476.2 Uniform finite-sector rank rounding

**Idempotent repair lemma.** For any B over any field, set K=ker(B²−B). K invariant under B (commutation with its polynomial). On K, B restricts to an idempotent. Extend that restriction to an exact projection P on whole space by choosing complement L and setting P=0 there. Then P−B vanishes on K, so rank(P−B)≤rank(B²−B). No eigenvalue perturbation/numerical condition/characteristic restriction.

**Simultaneous repair lemma.** Let B_1,…,B_m be the finitely many Booleanized labels, each idempotence defect and pair commutator rank ≤r. Then there are exact commuting projections P_1,…,P_m with rank(P_j−B_j)≤C_m r, constant depending only on m. Proof: individually repair by lemma; commutators of repaired labels still have rank O(r), since products with low-rank correction have low rank. Inductively assume first j−1 exact projections commute. They give mutually orthogonal joint sector projectors R_σ=∏_{i<j} P_i or I−P_i, sum I, at most 2^{j−1}. For next individually repaired projection Q replace by block-diagonal D=Σ_σ R_σ Q R_σ. Its change is Σ_σ (I−R_σ)Q R_σ, each summand's rank ≤rank([Q,R_σ]); the commutator with sector product telescopes through ≤j−1 factors and is bounded by sum of ranks([Q,P_i]). Previous rank corrections worsen these by only O_m(r). Hence rank(D−Q)≤O_m(r). D commutes with all prior projections. Its idempotence defect rank≤3 rank(D−Q) (expand D²−Q² and D−Q). Round independently inside each prior-sector block by the first lemma; sum of block defects equals global rank defect. New projection commutes with previous ones and differs from B_j in O_m(r). Induct. This yields dimension- and characteristic-uniform rank bound. No guarantee constants polynomial in unbounded number of tests; the ground diagram and test list are fixed in n.

Consequently all Booleanization labels of the finite diagram admit common exact sectors up to o(n) rank. There are at most 2^m orthogonal sector projectors; some nonzero sector R has rank≥n/2^m. On R rows each Booleanized label is rank-close to a pure 0 or 1 (normalize by sector dimension), and the distinguished constants remain separated by full relative rank. This is not yet a standard integer assignment or a full ordinary PV model: other term labels need not be Boolean or scalar, and all operation maps need only satisfy supplied equations. It does isolate a precise obstruction to gaining consistency from *fractional or noncommuting truth labels alone* in this natural selector realization.

### Sector congruence on a finite extended diagram

One may enlarge Δ by finitely many conjunction/NOT and sg identities to name a Booleanized sector term b_σ for each chosen test pattern. Ordinary Boolean mixing forces corresponding approximate labels to be products of their repaired projections, using the same argument as E-MIX; e.g. for AND, `M(b,and(1,c),and(0,c))=and(M(b,1,0),M(b,c,c))`, and `and(1,c)=c`, `and(0,c)=0` follow from mixing with c and Boolean truth tables. Thus sector label ≈R_σ (fixed finite composition). Include actual mixing for b_σ and each old or fresh Skolem function application pair relevant to Δ (hybrid tuples added as nodes). For labels X,Y define sector equivalence `rank(R_σ(X−Y))=o(n)` along fixed subsequence with dim sector≥cn. If input pairs are sector-equivalent, their hybrids `M(R_σ,X_i,Y_i)` rank-close to Y_i; uniform rank-Lipschitz maps and mixing imply `R_σ(f(X)−f(Y))` low rank. Thus projected equivalence is a congruence for these supplied application pairs. For equality-test nodes, if eq(x,y) pure1 on sector then actual E equation `M(eq(x,y),x,y)=y` forces sector equivalence. Conversely if x,y sector-equivalent, mixing of eq with sector on `(x,y)` and `(y,y)`, together with eq(y,y)=1, gives eq(x,y) pure1 on sector. This is exactly the elementary finite Boolean truth/equality extraction after resolving sectors, not a generic standard integer model. One must include the indicated finite ground mixing and Booleanization identities in candidate approximate diagram; cannot assume sector compatibility of omitted applications or arbitrary source maps. ROOT1471's rank criterion already yields noncollapse if approximate maps exist; this lemma explains structural form such maps must respect in the natural selector realization.

## Z1476.3 Exact integer obstruction to naive tensor-power complement labels

The simplest potential ATA construction assigns local matrix labels to terms at a prime and takes independent tensor powers, keeping one label tensor per old term, in hopes of cheap per-copy arithmetic residuals. For actual E selector/NOT equations this can fail maximally even when original Booleanized labels are exact projections and all their original local identities hold.

Let P be an integral n×n idempotent with proper nonzero rank r; C=I−P. They are complementary orthogonal projections. On N-fold power with both truth labels powered independently, take `B_N=P^{⊗N}` and `C_N=C^{⊗N}`. Anchor one is `I^{⊗N}`, zero is zero, and target selector remains natural `M_N(B,X,Y)=BX+(I^{⊗N}−B)Y`. Actual E-NOT mixing at amplified b requires its complement label approximately `I^{⊗N}−B_N`; assigning independently powered original complement C_N yields defect

    D_N = I^{⊗N} − P^{⊗N} − C^{⊗N}.

The tensor distributive identity gives

    I^{⊗N} = Σ_{σ∈{0,1}^N} P_{σ_1}⊗···⊗P_{σ_N},
    P_0=C, P_1=P.

D_N is the sum of all **mixed** word projections (neither all zero nor all one). These are pairwise orthogonal, so D_N idempotent, rank

    rank(D_N) = n^N − r^N − (n−r)^N,
    normalized rank = 1 − q^N − (1−q)^N, q=r/n∈(0,1).

For N→∞ at fixed mixed q this tends to 1, not 0. More fundamentally over integers any idempotent gives a splitting `Z^n=im P⊕ker P`; both free and choose integer bases, so P integrally unimodular-conjugate to diag(I_r,0). The same tensor conjugation makes D_N diagonal 0/1. For N≥2 it is nonzero, every nonzero Smith invariant factor is 1, and some nonzero maximal minor has determinant ±1 via integral equivalence (the nonzero-minor rank persists mod every prime; an original-coordinate maximal minor need not individually be ±1, but the determinantal divisor is 1). Thus D_N has coefficientwise minimum p-adic valuation 0 for **every** prime, rank n^N−r^N−(n−r)^N after reduction mod every prime, and a split-free image of that rank mod any prime power. No hidden denominator cancellation or exceptional prime makes it small. This is a strict arithmetic failure of the natural tensor-power assignment for the actual E-NOT identity, not generic SAT computational hardness.

In particular for the standard two-site matrix invariant F=log rank over Q, any integral local approximant Y congruent to D_N modulo p (hence modulo any p^a, a≥1) has rational rank at least rank(D_N mod p)=n^N−r^N−(n−r)^N. Therefore

    liminf_N F(Y)/N ≥ log n = F(I),

uniformly in choice of p. Such complement residual cannot have the strict per-copy geometric saving `F(Y)≤Ns+o(N)` with s<log n required in this natural matrix-rank case of ROOT1471's actual mapped-residual ATA criterion. If using a different placed invariant, only the rank/valuation obstruction is proved unless its stated geometry dominates this flattening rank. No claim that a general genuinely nonzero low-geometric approximant unrelated to this naive powered-label representation is impossible. But independent powers of locally exact truth labels do **not** give even local rank/precision feasibility for the actual enlarged E diagram.

The missing sectors cannot be dismissed by the fixed-many summand law: there are exactly 2^N−2 nonzero mixed word terms (when both ranks positive), so log of count is Θ(N), not a negligible per-copy error. For m commuting selectors with positive sector dimensions n_σ, powering each homogeneous sector only gives fraction Σ_σ (n_σ/n)^N, tending zero if more than one sector has positive fraction. Actual full identity requires all sector word patterns (including mixed labels across copies). A tensorization that *first selects a single pure sector* and renormalizes its identity avoids this particular defect, but then its purity and noncollapse must already have been established from source approximate models; it is not a proof that independent local sectors can be amalgamated into new ordinary-PV consistency.

### Robust rank version with jointly growing N and matrix dimension

For n×n matrices X,Y, by telescoping tensor powers

    rank(X^{⊗N}−Y^{⊗N}) ≤ N n^{N−1} rank(X−Y).

Thus if approximate Booleanized labels B_n,C_n are rank-close (fraction ≤η_n) to repaired complementary projections P_n,I−P_n, the complement defect after powering differs in normalized rank by at most 2Nη_n from the exact D_N projection. Whenever Nη_n→0 and repaired split fractions stay in [κ,1−κ] for fixed κ>0, rank defect tends to 1. If Nη_n does not tend to zero, no preservation from this estimate; tensor power may amplify perturbations. If one sector fraction approaches 0 fast enough relative N, this obstruction may vanish, as expected from near-pure values. These qualifications matter for ATA double limits: fixed-n exact analysis alone does not supply a growing-dimension upper bound. Approximate rank repair over a field need not be integral; the p-adic Smith/unit statement above is asserted for exact integral complementary idempotents, not automatically for rank-repaired arbitrary local field labels.

## Z1476.4 Consequence for actual ordinary E and next source task

This is a source-local arithmetic obstruction independent of NP≠coNP, PH noncollapse or external P≠NP. It directly uses selector mixing in ordinary E and therefore applies even before actual Q checker equations. It shows why a natural attempt to use local mixed Boolean truth labels as tensor-power models cannot bypass congruence noncollapse: their complementary pieces must be accounted for together, and fixed-summand ATA cost/precision control is invalid if it drops exponentially many mixed sectors. The rank stability result also indicates that noncommutativity of Boolean test labels alone provides little additional leverage for natural left-selector maps; successful local approximate models need meaningful nonstandard **non-Boolean** term values and shared operation/Skolem behavior within sectors, or a genuinely different selector realization that still satisfies actual E mixing. This does not exclude approximate matrix models built from separately established compatible partial algebras, alternative tensor encodings with sector bookkeeping, or proof-specific local/global approximants for actual checker function terms. No such model constructed for every finite Δ. The remaining positive goal is to produce source-derived arithmetic labels/maps meeting E's full selector-mixing constraints (including s), actual Q equation, and strict residual budget simultaneously, without already knowing finite noncollapse. No claim ordinary PV₁+D consistency or unrestricted independence established.

## Verification

Lean abstract checks use actual selector-mixing formula to derive idempotence, commutation and complement identities in arbitrary symbolic algebra with matrix-style zero/one branch rules (not full linear algebra formalization). Python exact finite-field projection repair and joint-sector controls, integer complementary tensor powers and prime/unit-rank checks. Matrix asymptotic/Smith/robust estimates external elementary algebra. No push/commit.

### Z1476.5 Scope of strict comparison and exact alternative sector bookkeeping

The high-rank/unit-precision argument applies to the complement residual **itself** and its identity-map comparison. ROOT1471's wider ATA criterion may map a residual through further linear proof-path operators that drop rank or geometry; this note does not prove every such mapped image retains high rank. It does prove that naive independent label powers are not even locally rank-valid for this actual E equation, and cannot supply direct strict low-matrix-rank approximants to this untransformed defect at positive precision. Any full mapped-residual rescue must exploit a particular actual path/map or different label tensorization with honest sector accounting; the raw defect bound alone is not a universal A1 no-go theorem.

A Boolean-preserving amplified choice is possible by retaining all mixed sectors and defining each new Boolean test as a sum of the joint tensor-word projections satisfying its assigned Boolean value (for example B⊗I^{⊗(N−1)} and C⊗I^{⊗(N−1)} simply read first copy). These are exactly complementary, but the first-copy rank fractions remain q and 1−q; both positive-rank projections together span the space, and the determinant/precision obstruction does not yield any new strict comparison. More ambitious sector selection/labelling must also carry the actual non-Boolean operation values and shared Skolem mixing; satisfying Boolean atom partitions alone is not a finite E model. This is the precise opening left for source-derived ATA rather than claiming no arithmetic construction can work.

Pinned Lean 4.26.0: five declared support theorems, three selector identities axiom-free, two elementary mixed dimension arithmetic checks standard propext/Quot.sound, no sorryAx. Python replay: 720 idempotent repairs, 240 joint commuting repairs, 40 mixed-word counts, 20 integral modular rank checks, 120 tensor perturbation controls. Actual arbitrary PV/Q operator construction remains external and open. No push/commit.
