# R638 · Honest tower-indexed polynomial exponent and exact formed comparator

Dependencies: [R630](cycle630.md), [direct Cycle626](../../CAPPED_FULL_SEPARATION_626.md), [Cycle636 handoff](../../CYCLE_636_HANDOFF.md), [L612](../L/cycle612.md). This is a distinct succinct-exponent full search formulation using the same original native machine, Good, Trace, Succ, and EarlyAccept. It does not assert that the former ordinary padded-power sentence is equivalent in a weak theory.

## 1. Fixed PV comparator

For standard natural m define the mathematical exponent sequence d_0=1, d_(j+1)=2^{d_j}. Each fixed standard m specifies one (possibly immense) **constant polynomial exponent**, not an input-dependent exponent. Let H be a supplied ordinary numeric word and m=|H| its actual binary length. All m occur, including zero; the bits of H are irrelevant. Neither d_j nor the value of the ordinary polynomial is required as input/output data.

Write s_M(x)=min(M,x). R630 formed the binary-notation-recursive PV function PowSat630(a,M,x) with exact standard meaning s_M(a^x), and PV guards discharged by Cap606. Extend that same prior-only Def2.2 library with

    TowerSat638G(M) = Cap606(1,M)
    TowerSat638H(M,y,z) = PowSat630(2,M,z)
    TowerSat638(M,0) = TowerSat638G(M)
    TowerSat638(M,2y) = TowerSat638H(M,y,TowerSat638(M,y)), y≠0
    TowerSat638(M,2y+1) = TowerSat638H(M,y,TowerSat638(M,y)).
    TowerClock638(a,τ,H) = Eq606(PowSat630(a,τ,TowerSat638(τ,H)),τ).

The recursion bound is exactly M (prior symbol SubRec606G(M,y)=M, used structurally rather than introducing a duplicate alias). Both even/odd steps reuse the same actual h symbol. Formation follows Jeřábek Def2.2 and checker L604; the base guard follows L612 Cap606 and the step guards follow unconditional PowSat630 value-bound axioms. Thus the displayed equations are genuine exact equations in PV, not unguarded extrapolation from an arbitrary recurrence. Numeric 2 is S(S(0)), and all constituent symbols are already formed. No exponential primitive is used.

The exact semantics follow the elementary **exponent truncation lemma** for a≥2, x≥0:

    s_M(a^x)=s_M(a^{s_M(x)}).

For M=0 both sides are zero. If x≤M identical; otherwise x≥M≥1 and a^x≥a^M≥2^M≥M, so both equal M. The same argument holds at x=M. Beginning q_0=s_M(1), apply this lemma with a=2 at each step: q_j=s_M(d_j) implies PowSat630(2,M,q_j)=s_M(2^{d_j})=s_M(d_(j+1)). Induction on the actual notation length gives TowerSat638(M,H)=s_M(d_|H|). Applying the lemma once more with a=n+2≥2 gives

    TowerClock638(n+2,τ,H)=1  iff  τ≤(n+2)^{d_|H|}.

This last equivalence is standard mathematical semantics, not a claim that weak arithmetic proves existence of d_j or an ordinary full power at nonstandard height. The actual comparator exists and is totally defined in PV and its guard equations are genuine universal theorems. No full tower appears in its syntax or actual evaluation. The only externally interpreted comparison to the unsupplied exponent is a standard correctness theorem as above. No internal assertion of exponent totality is needed to state or diagonalize the exact PV sentence.

## 2. Uniform cost, even for enormous tower values

TowerSat has exactly |H| notation recursion steps. Each uses PowSat630 with exponent z≤M, hence at most |M| recursive levels, each with two capped multiplications of numbers whose bit lengths are O(|M|+1). The base and cap cost polynomial in |M|. The final PowSat630 has at most |τ| levels; products are bounded by τ² or aτ and have bit lengths O(|τ|+|a|+1). Thus direct bit-computation cost is O((|H|+1) poly(|τ|+|a|+1)). This bound includes worst case non-saturated values and malformed supplied τ and is independent of d_|H| and (n+2)^{d_|H|}. When M=0 or M=1 the recurrence is still correct and total. The comparator does not iterate for numeric M, numeric d_j, or the polynomial clock. It is an actual uniformly polynomial-time function of its supplied binary arguments.

No repeated exponentiation of the ordinary value is performed, even at huge height. In particular, once q=M≥1, the exact next q remains M. The optional early stop on saturation is not needed for polynomial cost or correctness: the formed recurrence performs only charged |H| steps regardless.

Finite-control generator [towersat638.py](../../experiments/ground_stage/towersat638.py) retains exact prior-only library and seven literal new Def2.2 schemas. It tested 7,095 ordinary clock comparisons at caps 0..128 and heights 0..4, equal-length alternative parameter words; 999 direct saturation absorption checks, height≥10,000 with small cap, and a 4,097-bit cap. For d>16 in those finite comparisons the right hand inequality is known from 2^16>tested caps, without materializing a huge ordinary power. This is finite arithmetic validation, not machine-proved whole independence.

## 3. Exact supplied early-native checker and standard equivalence

As R630, retain original marked Good(Y), including supplied genuine verifying assignment, raw F size n(Y), original 36-row native table, read-only raw F input and unread append-only output, actual writes/moves, accepting terminal row's own appended output bits and exact output witness verification. EarlyAccept(e,y,t,z) checks original complete chronology Trace_t and Succ_t, t≥1, each proper preceding row live. Invalid native programs do not produce accepting traces. This is a proof checker on supplied actual chronological rows, not an oracle that constructs a missing computation.

For ordinary one-sorted PV form use

    Θ_tower := ∀e,H ∃y [
      Good(y) ∧ ∀τ,U,z
        ((len(U)=τ ∧ TowerClock638(n(y)+2,τ,H)=1)
                         → ¬EarlyAccept(e,y,len(U),z))].

All predicates are actual FP in data lengths and expressed by their fixed PV characteristic terms (original formed checker, or its exact supplied-time bounded equivalent). The equality guard compares τ to actual elapsed tally length |U|; one can evaluate EarlyAccept at |U| regardless of guard, so even malformed binary τ causes no superpolynomial row-loop. The tally is of **actual elapsed time only**, never of the enormous clock. Formula uses chronological first-halt record and true output validation, not just ordinary accept bit. In the standard structure one can always supply a tally of the genuine actual elapsed finite time. Equivalent row-count variant may use exact explicit row-count guard as R630. For TV0/VPV can use actual string height H, elapsed number τ, and same polynomial-time comparator on their representations. Old-language supplied-chain equivalent if required: at each of |H| rows provide q_j≤τ and a capped binary-power computation of 2^q_j with cap τ, then final capped binary-power computation of a^q_m. Entries can be one-hot at width τ+1 in two-sorted language; indices, widths, products, and chain count polynomial in supplied height and unary elapsed, so no ordinary-power representation. This supplied chain exists in standard model and is checkable using bounded arithmetic. No additional claim of old-formula weak-theory equivalence asserted here.

In the standard structure Θ_tower iff P≠NP. If P≠NP, for each fixed valid e and fixed H (hence fixed finite constant d_m), success on every positive raw F by clock (n+2)^d_m would yield a polynomial SAT decision procedure by native simulation plus verification and dense-name relabeling. Thus some positive F has no verified accepting halt within the clock, choose y containing a genuine satisfying assignment; every supplied early proof satisfying comparator is excluded. Invalid e also has no actual success. Conversely if P=NP, standard SAT search by self-reduction and original native compilation gives some fixed polytime e with genuine verifying output on every positive raw F, runtime ≤(n+2)^D for a fixed integer D including constants. The sequence d_m is unbounded, choose ordinary finite H with d_|H|≥D. Every Good y then admits an actual first-halt early-success record, tally and true comparator, refuting Θ_tower. This is cofinal over all ordinary polynomial bounds, not comparison against running time as a function of the representation of m itself. A fixed m is held constant for the SAT decider; d_m is not input-dependent. Thus the new formulation expresses ordinary full polynomial-search lower bound semantics precisely, not a different asymptotic complexity separation.

## 4. Scope in proof-dependent strategy

If an appropriate KPT extraction at a stronger theory supplies a fixed finite sequence of term algorithms each with deterministic elementary runtime in actual data lengths (via independent L636/E637/Z641 audit), use the same fully genuine native short-reply path as Cycle626/R630 with literal H. Each successful match appends the supplied checking assignment and halts before its own reply. Actual counterreply contains real first-halt τ, trace and elapsed tally; all lengths polynomial in actual physical elapsed plus previous data. Comparator costs above do not force any d_m expansion or huge padded trace. Thus finite proof-dependent elementary simulation/reply closure can have at most fixed-height elementary growth in m, subject to the separate G639 analysis. For sufficiently large m the standard d_m exceeds any fixed-height elementary bound on the actual terminal costs, hence comparison holds even using shortest actual trace, and the true failure matrix is falsified on each Good query. The exact arithmetic comparator and standard semantics proved here supply the missing source prerequisite for that proposed transfer. This report does not independently assert the stronger KPT source theorem or a T₂ theorem; it is a comparator/checker contribution for integration once those audits pass. No extension to arbitrary P≠NP formulations, fixed L₂, PA/ZFC, or ordinary full padded trace is established here.
