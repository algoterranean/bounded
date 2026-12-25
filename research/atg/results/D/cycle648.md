# D648 · Ackermann-indexed early-clock diagonal in classical first-order PRA

Cycle 648, D. Subject to L644/E645/R646/G647/Z649/X651 review. Extends the exact primary native search [PI218](../../CAPPED_FULL_SEPARATION_626.md) and [D640](cycle640.md) certified-verdict and genuinely marked raw-input-only decision diagonals to the full **first-order primitive recursive arithmetic** language, using a new succinct Ackermann degree index. It does not assert nonproof in IΣ₁ or PA, nonproof of ordinary-degree formulations, or closure of fixed quadratic L₂.

## 1. Exact universal first-order PRA premise

Use classical first-order PRA with symbols for every ordinary primitive recursive (PR) function, their defining equations, usual successor/zero axioms and quantifier-free formula induction. This is a specific full first-order theory, not the quantifier-free calculus considered as lacking quantified sentences. Its quantifier-free induction can be replaced by genuinely universal PR transition-finder axioms in the same full PR language, as in L644. Here is the relevant direct argument.

For each fixed quantifier-free φ(x,z), its characteristic function χφ is PR (characteristic forms of equality, Boolean operations and PR terms). Define PR functions Flag(n,z), Index(n,z) by finite recursion: Flag(0)=0, Index(0)=0; at step n→n+1 retain a previously found downward transition if Flag(n)=1; otherwise set flag and index n iff χφ(n,z)=1 and χφ(n+1,z)=0; otherwise keep flag0 and default index0. Ordinary quantifier-free induction proves

    Flag(n,z)=1 → Index(n,z)<n ∧ φ(Index(n,z),z) ∧ ¬φ(Index(n,z)+1,z),
    φ(0,z)∧¬φ(n,z) → Flag(n,z)=1.

In the second induction, if φ(n) false the prior flag persists, and if φ(n) true but φ(n+1) false then the transition is found at n. Both assertions are quantifier-free with parameters. Their composition gives the universal transition-finder law for φ:

    φ(0,z)∧¬φ(n,z) → φ(Index(n,z),z)∧¬φ(Index(n,z)+1,z).

Retain all actual universal defining equations/basic arithmetic axioms. Conversely the universal law entails the original classical first-order induction axiom for φ: from φ(0) and ∀x(φ(x)→φ(x+1)), any ¬φ(n) gives an adjacent contradiction. Thus this universal theory and classical first-order PRA have the same consequences in the full PR language. This is not arbitrary higher-prefix conservation from IΣ₁. L644 verifies exact presentation conventions; primitive recursive predecessor may be used for any basic predecessor axiom requiring a witness. The standard natural numbers with actual PR functions are a sound interpretation.

The formulas below are written directly in this exact full PR first-order language, with named genuine PR characteristic functions for actual marker/grammar/verification/trace checks and the early comparator. There is no need to prove arbitrary external semantic equality of a different arithmetic encoding. All such checks have fixed explicit bounded computations (indeed FP in their supplied data lengths), hence PR. If one prefers an ordinary bounded syntax, the bounded folds have their PR characteristic functions with elementary quantifier-free-induction correctness; no full Ackermann function symbol or totality axiom is introduced into PRA.

## 2. Actual honest early clock: capped Ackermann diagonal

Externally define standard Ackermann–Péter values

    A(0,x)=x+1,
    A(k+1,0)=A(k,1),
    A(k+1,x+1)=A(k,A(k+1,x)),

and a_m=A(m,m). In the standard model these are genuine finite ordinary integers, and a_m is cofinal in the ordinary positive polynomial exponents. Each *fixed standard m* clock is the ordinary polynomial (n+2)^a_m, not an unrestricted Ackermann-time bound on n.

We do not compute full a_m in the formula/source. Define EarlyAck(n,m,τ) by exact capped dynamic programming (R646). For τ=0 return true. For τ≥1 make a table on 0≤k≤m,0≤x≤τ with

    C(0,x)=min(τ,x+1),
    C(k+1,0)=C(k,1),
    C(k+1,x+1)=C(k,C(k+1,x)).

It has O((m+1)(τ+1)) entries, each ≤τ. The ordinary fact A(k,x)≥x+1 implies that capping the inner argument at τ before the outer A cannot alter the capped result: if it was already ≥τ both saturated values τ. Double induction therefore gives C(k,x)=min(τ,A(k,x)) on this finite domain. For m<τ take e=C(m,m); for m≥τ take e=τ directly because a_m≥m+1≥τ (or use C(m,min(m,τ)) with same equality). Compute min(τ,(n+2)^e) by at most e≤τ capped multiplications. It equals min(τ,(n+2)^a_m) since n+2≥2 and if actual exponent already ≥τ both saturate. Accept EarlyAck exactly when the capped value equals τ, equivalently τ≤(n+2)^a_m. This includes actual terminal time equality.

The algorithm uses polynomial time in unary m,τ, actual raw n and supplied trace storage; all table integers have O(log(τ+1)) bits and multiplication values before cap bounded by (n+2)τ. In the first-order marked numeric formulation below take m=|D| and τ=|U| for arbitrary binary length representatives D,U. Thus EarlyAck is ordinary FP on these supplied words, in particular PR. No full Ackermann value, unary power certificate or long nonexistent trace is needed. This exact capped recurrence is the *named* clock check whose standard meaning is the above honest cofinal family; the proof does not depend on PRA proving uncapped Ackermann totality.

## 3. Exact marked search and two decision statements

The original low-end-first raw word marker is mark(w)=2^|w|+Σ w_i2^i. In particular genuine raw F must be marked F>0; mark(empty)=1 and the unmarked value0 is not silently an empty formula. A complete checked trace uses actual supplied unary τ, all original native rows, true old origins/sentinels, inclusive terminal action and frozen halts. Standard V(F,a) is original genuine grammar and exact dense satisfying assignment check. Invalid marked table default remains reject/NO. The first-order full-PR symbols below are the actual characteristic functions of these explicit checks, not opaque Ackermann or SAT predicates.

**Positive-input search (original marked v1 two-work-tape machine):**

    Θ_Ack,s := ∀E,D ∃Y [Good(Y) ∧ ∀U,Z
         ((EarlyAck(n(Y),|D|,|U|) ∧ Trace_|U|(E,Y,Z))
                → ¬Succ_|U|(E,Y,Z))].

Good(Y) includes the actual verifying checking assignment a for raw F in marked Y; native input sees F only. Own emitted answer verification is the original arbitrary satisfying answer, not equality to a.

**Certified-verdict decision (actual D400 five-tape model):**

    Θ_Ack,cdec := ∀A,D ∃Y [CertVerdict(Y) ∧ ∀U,Z
         ((EarlyAck(n(F(Y)),|D|,|U|) ∧ DTrace_|U|(A,F(Y),Z))
                → ¬(Halt_|U|(Z) ∧ actual verdict of Z = b(Y)))].

Y=(F,b,C) as in D632 §7: require genuine marked F and YES with genuine dense verifying assignment; NO with actual malformed-raw parser rejection and fixed tag, or well-formed negative F with explicit exhaustive all-assignments falsity table. Fixed marker+assignment rows, all-zero first and all-one last, ordinary successive binary increment, each listed assignment fails actual V; for maximum name zero exactly one marker-only row. Polynomial checking time in supplied certificate, no claim of efficient negative certificates. Every genuine marked raw F has some standard certificate of its correct label, and accepted certificates agree on the label.

**Genuine marked raw-only decision:**

    Θ_Ack,dec := ∀A,D ∃F [Mark(F) ∧ ∀U,Z
         ((EarlyAck(n(F),|D|,|U|) ∧ DTrace_|U|(A,F,Z))
                → ¬Correct_|U|(F,Z))],

    Correct_τ(F,Z) = Halt_τ(Z) ∧
       [(YES_τ(Z) ∧ ∃w V(F,w)) ∨ (NO_τ(Z) ∧ ∀a ¬V(F,a))].

Here Mark(F) means F>0. Malformed *marked raw payload* is a genuine negative raw input; do not confuse it with unmarked 0. This is D640's corrected F-only convention. All actual native decision input is raw F, not an externally provided label/certificate. The third formula has the additional genuine existential witness alternation; do not identify it with the certified one inside PRA by semantic equivalence alone.

**Standard truth for each formula iff P≠NP.** Every fixed standard E/A,D yields a fixed ordinary polynomial clock exponent a_|D|. If P≠NP, at the full ordinary clock there is a genuine positive missed search input or a raw decision error respectively; otherwise simulate the fixed native solver within that polynomial deadline and verify its output (search) or return its decision verdict (decision) to decide SAT in P on the original NP-complete native grammar. Full-clock failure excludes a correct earlier halted trace by deterministic freeze. Select a genuine checking assignment or certified correct verdict as needed; actual trace/certificate checks establish the universal early guard. Conversely P=NP supplies actual fixed polynomial native search and decision machines with ordinary polynomial overhead (including finite exceptions), hence some cofinal a_m dominates their runtime for all raw lengths. For every Good Y or genuine marked raw F or CertVerdict candidate, its actual terminal trace is correct and Early accepts τ. This contradicts the indicated formula at that machine/parameter. These arguments use standard finite existence, not PRA totality of full Ackermann degree.

## 4. Exact finite PR Herbrand extraction

Suppose classical first-order PRA proves any indicated sentence. By §1 its universal presentation also proves it in the fixed full PR language. For search and certified decision the formula is exactly open ∀∃∀ after merging tuple quantifiers; ordinary KPT/Herbrand yields finitely many queries Y_i(e,D,previous replies), with actual PR term algorithms, and a universally valid disjunction of their guarded matrices after the supplied replies.

For the third formula rewrite the actual corrected F-only matrix as

    B = Mark(F) ∧ [ ¬(EarlyAck∧DTrace) ∨ ¬Halt
                      ∨ (YES ∧ ¬V(F,w))
                      ∨ (NO ∧ V(F,a)) ].

The full sentence is ∀A,D∃F∀U,Z,w∃a B. Use general universal-theory Herbrand term-hull, not an unsupported higher KPT polynomial witness theorem: add fresh input constants, counterreply functions g(F) encoding U,Z,w, and universal axiom ∀F,a ¬B(A,D,F,g(F),a). This is inconsistent with the supposed proof. If no finite list of expanded-language paired terms f_j,a_j gave a finite disjunction of B(A,D,f_j,g(f_j),a_j), compactness and the term-generated substructure under PR and g functions would give a model of the universal theory with all such negations and hence the contradictory universal axiom. Thus a fixed finite disjunction is true in the standard expansion by arbitrary g.

Flatten every g application, including those nested inside final a_j terms, in proper-subterm dependency order. Each queried F is a fixed PR term of the inputs and earlier provided counterreplies; repeated equal queries must get consistent replies. Final witness a_j terms may depend on future replies, but we will supply actual correct decisions and thus falsify B for *every* a. No before-reply witness causality restriction is needed. Unmarked F makes B false immediately and gets a fixed dummy tuple. These deductions use only universality and ordinary standard soundness, not a PR runtime bound for arbitrary proofs in stronger theories.

## 5. Actual source and honest local reply algorithms

Use D624/PI218's explicit parameterized self-code construction: fixed native interpreter/loader compiler C(P,D) embeds literal program bytes P and parameter D, supplies P's own bytes to its execution, and p reconstructs its exact marked native code from the same fixed ordinary compiler. This avoids assuming a size/time-free recursion theorem. Loader/table size polynomial in |P|+m, actual two-work-tape source search or actual D400 five-work-tape decision model as required. Program contains the fixed finite extracted PR term implementations; no hypothetical stronger oracle is physically available. Set D to a word of length m (e.g. all ones).

Run the actual query stages in order on current external raw formula F. For a proposed positive Good(Y), a matching F_i leads to appending its actual verifying supplied answer and accepting. For a proposed CertVerdict(Y), a matching genuine raw F_i leads to actual terminal YES/NO equal to its checked certificate's b. Malformed candidates with failed Good/Cert get fixed dummy replies. In genuine marked F-only decision, compute the correct verdict of proposed raw F_i by **actual deterministic brute force SAT and witness search**, including parser NO for malformed raw payload and exact bounded assignment enumeration for well-formed formulas. On match output that actual verdict (decision terminal state, not search output), and keep a verifying assignment available internally for a YES counterreply. This brute force is elementary and PR; under the new Ackermann degree we can pay for it. In unmarked F-only query use dummy, no raw interpretation.

If current valid/query-marked candidate does not match external F, simulate the exact same native machine on that candidate until actual terminal acceptance (search) or actual terminal correct YES/NO (decision). Record genuine τ rows/time and output where relevant; reply U representative with |U|=τ, actual complete trace Z; F-only include actual brute-force verifying w on YES, dummy on actual NO. Earlier Good/valid query simulations terminate by finite stage induction: execution on the i-th candidate either matches an earlier candidate and halts with the same verifying witness/correct verdict (the truth of b fixed by genuine cert or SAT computation), or reproduces all earlier canonical proposals/replies and then matches at i **before** trying its own reply. Thus no current-stage self-simulation loop. Duplicate raw F receives same correct label, duplicate whole query gets same deterministic tuple. Actual program computes its candidates/witnesses internally; source input is always raw formula only, not externally provided certificate. We produce genuine terminal trace, not a guessed label or a missing full clock.

## 6. Actual per-proof finite cost is PR in unary m

For any fixed PR function f, implement its finite PR definition by ordinary deterministic evaluation. Its runtime on numeric values has a PR bound by induction on formation: base routines have PR bounds; composition adds earlier costs and outer cost at their actual PR output values; primitive recursion over input n iterates n times and bounded-sums the earlier step bound on the actual PR accumulator values, with arithmetic/storage overhead PR as well. If input bit lengths bounded by a PR L(m), their numeric values are bounded by 2^L(m), also PR. A monotone majorant on those values can be obtained by PR bounded max over the finitely many args. Hence actual runtime of each fixed PR term evaluation is bounded by a PR function of m after composing already obtained length bounds. No universal evaluator for all PR programs at once is claimed; the finite proof terms and all their PR definitions are fixed in p.

At stage 1 marked table generation, loader, parameter and exact code reconstruction have polynomial/PR bounds in m. Suppose all earlier actual candidate lengths, terminating native times and actual reply lengths/costs have PR bounds in m. Evaluate the current fixed PR term using their actual values; by above, runtime/output lengths PR in m. Good/Cert verification polynomial in actual bytes, F-only actual SAT brute force primitive recursive in raw length, and matching comparisons/correct answer output PR. Computing earlier replies when running on the current candidate requires only earlier actual terminating simulations; bounded-step simulation and explicit full trace construction have polynomial cost in actual native time/table/input (hence PR under prior bounds). Representing U with length τ and constructing actual checked traces likewise PR. The interpreter polynomial overhead preserves PR. Finite external stage induction thus gives PR bounds on true current terminal time and reply computation/length. This does not assert the unrestricted “simulate until halt” operator is PR; its *queried earlier runs* have just been given actual PR bounds by the non-circular stage induction. There are a fixed finite number of stages, so take a single PR majorant p(m) of all actual queried terminal times.

The classical Ackermann–Péter dominance theorem in exactly this recurrence states that the diagonal a_m=A(m,m) eventually exceeds every unary PR function. See [Klaus Sutner, Computation and Discrete Mathematics, Thm8.1.1 and Lemma8.1.14](https://www.cs.cmu.edu/~cdm/resources/main-fund.pdf#page=253), which prove domination at a fixed row level and row monotonicity; if p(m)<A(k,m), then for m≥k strict eventual diagonal domination follows. Choose standard m sufficiently large that a_m>p(m). Every queried successful search or correct decision native run has τ≤p(m)<a_m≤(n+2)^a_m, including actual n=0. Hence the supplied genuine early trace passes EarlyAck. We never compute a_m in the source or proof witness evaluator. The choice of m is external after fixing the finite hypothetical proof, as in D624.

Every Good search/Cert candidate therefore has a genuine early success/correct decision reply and makes its KPT matrix false; invalid candidate's leading check false. Every genuine marked F-only decision candidate has a correct early actual verdict and a verifying w for YES or actual unsatisfiability for NO, so its higher-Herbrand matrix false for **every** final a. Unmarked F leading predicate false. All finite disjuncts are simultaneously false for this standard e/A,D and consistent response functions, contrary to the universal theory's soundness.

## 7. Precise theorem scope

Subject to the universal presentation and PR-cost/clock lemmas above (reviewed independently by assigned agents), none of the three exact Ackermann-indexed formulas is provable in full classical first-order PRA in the specified PR function language. Under P≠NP each is standard true by §3, hence soundness excludes its negation: conditional independence. Even the F-only decision version needs no final existential witness causality assumption in this **new** clock presentation; deterministic genuine brute force is PR and charged. Ordinary-exponent F-only L404, ordinary fixed-quadratic L₂, and arbitrary standard-equivalent formulations are not thereby settled. Nor does the result imply independence in IΣ₁ or PA: their relevant alternating proof fragments are not shown by this argument to admit universal presentations with only PR witness terms. Π₂ conservativity over PRA, where applicable, does not transfer ∀∃∀ or ∀∃∀∃ nonproof in this direction. No unconditional P≠NP or novelty claim.

No auxiliary source examples, no assertion of uncapped Ackermann representability inside PRA, and no fake certificate/trace. This is a direct finite-proof resource diagonal on a new precise succinct cofinal family of **ordinary polynomial** native clocks.
