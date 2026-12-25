# D632 · Direct guarded full decision formulation: exact higher-alternation obstruction

Cycle 632, D. Follow-up to [D624](cycle624.md), [root direct saturated search theorem](../../CAPPED_FULL_SEPARATION_626.md) and [L404](../L/cycle404.md) §§3–4. Original D400 decision-machine model and genuine positive/negative decision correctness, actual finite supplied cap/trace, no substitution of a search witness for a decision input. No new source examples. This audit does **not** establish nonprovability of the chosen full decision sentence. It identifies the precise additional finite-strategy causality condition under which the D624 diagonal would extend, and why it is not presently supplied by its proof.

## 1. Exact open matrix of the decision variant

Use L404's wholly guarded saturated negative decision sentence

    Ψ_dec,guard⁻ :=
      ∀A ∀d≥1 ∃F ∀M≥1 ∀t,W,Z
        (CapPow(n(F)+2,d,M,t,W) ∧ DTrace_t(A,F,Z)
           → ¬Correct_t(F,Z)).

Here raw F need not be positive. On a valid actual trace,

    Correct_t(F,Z) :=
      Halt_t(Z) ∧ [(YES_t(Z) ∧ ∃w V(F,w))
                   ∨ (NO_t(Z) ∧ ∀a ¬V(F,a))].

V is the unchanged genuine native satisfaction verifier with exact dense answer length and grammar. A valid trace has exactly the actual terminal YES/NO or timeout. Write H for supplied cap/trace tuple (M,t,W,Z), Bguard for M≥1 and both actual certificate checks. Put

    B(A,d,F,H,w,a) :=
        ¬Bguard ∨ ¬Halt_t(Z)
        ∨ (YES_t(Z) ∧ ¬V(F,w))
        ∨ (NO_t(Z) ∧ V(F,a)).

For a valid trace the case split is genuine: if timeout, B automatically true; YES requires ¬V(F,w) for all w, with dummy a; NO requires a verifying a, independent of w. Non-guarded inputs also give B true. Thus the guarded negative formula is exactly

    ∀A,d ∃F ∀H,w ∃a B(A,d,F,H,w,a)

with the d≥1 guard. This can be verified in the same endpoint theories by classical logic, actual terminal coding, and the pure bounded verifier; no SAT oracle is inferred. The assignment comparison tests are open PV functions after the original Z32 flat RSUV translation or VPV's pure-to-open conversion. Here d,M,t are represented by actual lengths in the first-order version as in D624. The trailing existential a is genuine and **after** the cap trace and potential supplied positive witness w. Unlike search, F alone need not include any satisfying assignment or a correct decision label.

## 2. Finite Herbrand strategy extraction at this quantifier pattern

Suppose the indicated sound universal FP theory proves the decision sentence (or TV⁰ proves it, then pass to its universal VPV presentation). Introduce constants for A,d and fresh counterreply functions g(F) for H,w, with tuple components if needed. The universal axiom

    ∀F,a ¬B(A,d,F,g(F),a)

is inconsistent with the assumed theorem. The same generated term hull/compactness proof as D624 gives a fixed finite disjunction, true in the standard universal theory expanded by arbitrary total g,

    OR_j B(A,d,f_j(A,d,g),g(f_j(A,d,g)),a_j(A,d,g)).    (1)

Both f_j and a_j are actual finite expanded-language terms. Flatten **all** g applications, including those appearing inside a_j, in proper-subterm dependency order. There are fixed finitely many query steps, each queried raw F is a fixed ordinary polynomial-time term of A,d and earlier replies. A counterreply to any particular F must be consistent on repeated occurrences.

The critical distinction from D624 is that to make a disjunct B false, a sound actual reply must satisfy Bguard, halt, and either:
* YES with supplied verifying w (then the YES clause is false and NO false), or
* NO with the particular resulting a_j **not** verifying F (then the NO clause is false and YES false).

In the second case we need not establish that F is semantically unsatisfiable: falsifying the finite disjunction only requires nonverification of those finitely extracted a_j values. This is weaker than furnishing universally correct decision replies, and clarifies precisely where the missing information lies. But the witness term a_j is allowed to depend on g(f_j) itself (its actual supplied trace/cap), or other g queries after the candidate F has already been fixed. The universal theory's higher-alternation witnessing theorem supplies no before-reply evaluation order for these final existential witness terms.

## 3. A precise sufficient proof-sensitive causality condition

The search diagonal would extend if the extracted higher-alternation strategy had a suitable constructive **before-reply decision label** for every candidate. A concrete sufficient syntactic case is that every final witness term a_j in (1) is g-free, i.e. an ordinary PV term of A,d alone (or all its g dependencies are evaluable before the earliest actual decision of its associated raw F). In the g-free case fix the finite list of all such a_j.

Use D624's polynomial-size parametric native compiler with a fixed ordinary program P receiving its own literal program bytes and unary representative D=1^d, now for D400's five-tape decision model. Its actual compiled table A_d computes its exact marked self-code and d. Run the flattened candidate sequence. On matching actual raw F, compute the finite list of possible witness terms a_j(A_d,d), verify each against actual F, and output actual YES if any verifies, else actual NO. The label depends only on F and the reconstructed code/d, so repeated candidate queries are consistent. When generating the reply for a candidate F_i, simulate this same A_d on F_i: it halts at its first matching candidate, before generating its own reply, exactly as D624; the extra finite witness checks have polynomial cost. Return actual cap M=halt time, actual saturated certificate, complete actual decision trace through t=min(M,(n+2)^d) and a verifying w from the list if verdict YES, otherwise dummy w. All prior replies and candidate lengths are polynomial in d by finite-stage induction; choose d large so every queried Good-or-not decision actually halts at t=M within the ordinary power. This uses no SAT solver: only checks explicitly supplied candidate terms.

For YES disjuncts supplied w verifies, and for NO disjuncts every g-free witness term a_j was tested and rejected on that very F. Hence all B false, contradict (1). The same argument works with a more general checked causality/consistency condition: when a raw F is first decided, every final witness term ever used in a disjunct at that same F is already computable without that F's actual reply or later replies, and can be tested in polynomial time in the inputs of that stage. Equal raw F reached later must not acquire new untested witness values. This is a meaningful proof-sensitive sufficient restriction, not a property of arbitrary ∀∃∀∃ witnessing. No such restriction on all relevant proofs has been established.

The conclusion would also follow if some fixed polynomial label-and-witness algorithm correctly solved these candidate Fs at decision time. But that is an additional substantive source-coverage premise; under P≠NP an algorithm deciding all raw formulas cannot be assumed. Neither statement follows just from the actual existence of a verification trace.

## 4. Why a provisional NO reply is not a valid way to obtain the proof's witness

A tempting strategy is to have A_d provisionally reject the current F_i, use its NO trace as g(F_i), evaluate the proof's resulting a_j, and if a_j verifies change the decision to YES with that witness. This is unsound in two distinct ways.

First, the counterreply must contain the **actual complete checked decision trace of the same A_d**, through its advertised genuine time. A terminal NO persists under frozen halts. If A_d ultimately returns YES, an earlier hypothetical NO trace is not an actual checked trace for it. Then Bguard is false on that hypothetical data, so (1) need not produce a verifying a_j there. A trace of a modified table or branch with NO hardwired is equally not a trace of the chosen actual table.

Second, if A_d tries to generate its own current genuine NO reply by an actual universal simulation on F_i *before* deciding whether to emit YES/NO, the simulation reaches the same current unresolved decision step. The earlier-stage well-founded induction of D624 no longer applies: that proof only simulated already guaranteed earlier matches, and halted on the current Good candidate before computing its reply. Here the very data needed to compute a candidate classification can include the future result of that classification. Neither the recursion theorem nor a finite number of Herbrand query nodes makes this self-dependency terminate in polynomial time. Explicit full traces also contain every such current computation, not a prediction certificate chosen after the fact. One cannot substitute an incomplete prefix at a nonterminal clock: B is automatically true at genuine timeout, so it cannot falsify the disjunction.

Likewise, changing the machine code after discovering a witness changes the actual A argument of all proof terms; it need not leave any prior candidate F or reply invariant. A finite list of queries for one A is not a finite bound on iterations across changing A. No fixedpoint preserving those genuine traces has been proved.

## 5. Other apparent reductions and their precise limits

**Brute force on selected candidates.** In D624, the supplied positive pair makes solving each candidate linear-size witness emission. Here a candidate raw F may have length a fixed arbitrary polynomial in unary d even before replies. Native unary names bound the number r of distinct variables by 3r(r+1)/2≤n, but exhaustive SAT search still costs exp(O(sqrt(n))) times polynomial(n). If n=d^b with b>2, this upper bound is not guaranteed below the required (n+2)^d; the exponent d log(n+2) does not dominate d^(b/2) in that regime. This is a missing runtime guarantee, not a lower bound asserting brute force optimal. Worse, next KPT terms may have length polynomial in a prior successful trace's length, so superpolynomial simulations can magnify subsequent candidates. Selecting d larger after a fixed finite proof only guarantees domination of an already proved polynomial-in-d runtime, not arbitrary nested exhaustive search. P≠NP supplies no uniform upper bound adequate to repair this.

**L404 decision-to-search compiler.** L404 §4 proves full negative decision implies original **fixed** L₂ at TV⁰ by the actual D400 wrapper simulating exactly Q(n), halting at a fixed larger polynomial clock, and recovering a positive witness by classical false-NO inference. It does not prove implication to the full all-exponent guarded search formula Ψ_s,guard⁻. To extend uniformly over arbitrary unary d would require an actual wrapper that, within some represented decision cap, can finish the full old search-clock simulation and return NO on a failed/negative input; genuine CapPow totality only gives min(M,(n+2)^d) for supplied M, not a represented full ordinary power t for arbitrary nonstandard d. In a model with no represented large enough full power, an unsatisfiable candidate may time out at every supplied represented cap, fitting negative decision yet providing no Good search pair. A short successful old E trace on positives alone does not supply a represented global halt bound on all unsatisfiable runs. Thus L404's fixed-exponent proof does not automatically transfer the new D624 nonproof to the stronger/different decision statement. Establishing the missing actual full-family implication would be another route, but not a consequence of standard equivalence.

**Potential alternate succinct exponents.** Changing unary d to binary or a compressed clock description would change both term input length and certificate sizes; it is not the specified L404 formula. Even where initial brute force became affordable, later terms may depend polynomially on actual long previous trace replies, requiring a separate genuine hierarchy argument. No such alternative is asserted here.

## 6. Result and remaining work

D624's direct full saturated **search** nonproof remains intact and yields conditional independence of that specific natural standard-equivalent full formulation. For the exact saturated **decision** variant, higher-alternation witnessing gives (1), but it does not presently deliver before-reply witnesses or a polynomial-time method to label actual selected candidates without knowing their satisfiability. The precise obstruction is the dependency of the final false-NO positive witness on the actual decision reply, plus irrevocable genuine terminal traces. A g-free (or proven causally schedulable) final witness restriction would suffice by §3 and is a focused proof-sensitive target. None is known for arbitrary bare PV₁ proofs from present work.

No actual new decision nonproof, no P≠NP⇒fixed L₂ result, no proof transfer by standard semantic equivalence alone, and no fake SAT oracle. No auxiliary native source examples. 

## 7. A different natural certified-verdict full decision formulation that does admit direct nonproof

There is a substantive positive alternate result, suggested during this review. It is **not** the same F-only L404 sentence of §§1–6. Instead place a checkable certificate of the correct decision label in the outer candidate Y. The original raw decision input, genuine native decision machine and clock stay unchanged.

Define a finite explicit certificate Y=(F,b,C) with b∈{NO,YES}. CertVerdict(Y) is the following fixed polynomial-time check on the supplied data.

* YES: F is well-formed, C is an actual dense assignment of exactly the maximum-name length m, and V(F,C) is true.
* NO with malformed F: the genuine grammar checker finds malformed F; require a fixed distinguished empty certificate/tag.
* NO with well-formed F: C is a nonempty table of fixed width m+1 per row, marker 1 followed by m assignment bits in agreed binary order. Require correct divisibility/framing, each marker, first assignment all zero, last assignment all one, every adjacent row ordinary binary increment by one without overflow, and every listed assignment fails V(F,assignment). For m=0 require exactly one marker-only row (the single empty assignment); no duplicate/increment ambiguity. Actual empty conjunction has verifying empty assignment, so cannot pass this NO check.

These are actual supplied local bounded checks: successor bits are determined by carry across all lower one bits, field positions and clause checks bounded in the explicit F,C data. No decision of SAT or power 2^m is computed to check a NO certificate. In the standard structure the accepted rows are necessarily the exhaustive list of all 2^m dense assignments (ordinary finite successor induction), so an accepted NO certificate proves genuinely unsatisfiable F. Conversely every standard well-formed unsatisfiable F admits such an explicit finite table, however long, and every standard positive F admits its ordinary verifying assignment. Malformed F correctly receives the NO parser tag. Thus for every standard raw F some certificate exists; every accepted certificate has the unique correct decision verdict b. A sound complete ordinary propositional refutation certificate could alternatively be used for NO, but the concrete exhaustive table avoids appeal to proof-system optimality, reflection or efficient refutation existence. Its possibly exponential length is wholly supplied as part of the existential candidate, never hidden behind a compressed oracle.

Define the specific new full saturated guarded decision-error sentence

    Θ_cdec⁻ :=
      ∀A ∀d≥1 ∃Y [CertVerdict(Y) ∧
          ∀M≥1 ∀t,W,Z
            (CapPow(n(F(Y))+2,d,M,t,W) ∧ DTrace_t(A,F(Y),Z)
                 → ¬CorrectVerdict_t(b(Y),Z))],

where CorrectVerdict_t(b,Z) says the actual checked decision trace has halted with genuine terminal YES if b=YES or genuine terminal NO if b=NO. Timeout is never correct. The machine input is only raw F; it does not receive Y,b,C externally. CertVerdict and CorrectVerdict are pure bounded/FP supplied-data tests, so the flat RSUV/VPV matrix has actual open Boolean term implementations. This is again a ∀∃∀ guarded negative sentence, with no additional existential after the supplied counterreply. It does not require existence of unbounded full power or trace from weak arithmetic. The same Y (including correct-label certificate) precedes every cap.

**Standard equivalence.** Under P≠NP each actual fixed standard D400 native decision machine A and exponent d has some raw F not correctly decided by its ordinary full clock; otherwise its deterministic polynomial-time decision algorithm decides the NP-complete original raw language. Select any genuine certificate of the correct label of this F. No correct earlier capped halt can exist, because terminal decisions freeze. Hence the universal guard holds. Conversely under P=NP choose one standard total polynomial-time native decision solver of the actual raw language, rejecting malformed inputs, and a fixed d large enough to cover its native overhead on all lengths. For every CertVerdict candidate its b is the genuine correct decision; choose standard full cap M=(n+2)^d, then actual supplied saturated certificate and complete actual trace give CorrectVerdict, falsifying the guard. Thus Θ_cdec⁻ is exactly P≠NP in the standard model.

**Direct nonproof.** Suppose a sound universal FP theory (bare PV₁ in its exact flat translation, or universal VPV containing TV⁰ in the two-sorted version) proves Θ_cdec⁻. Apply the same finite Herbrand/KPT query extraction as D624, now to its open ∀∃∀ matrix, with candidate terms producing whole certified Y_i and prior cap/trace replies. Take D unary d and construct its actual self-code decision machine A_d by the same deterministic polynomial native loader/interpreter construction of D624, using the actual D400 decision model. Input F is raw only. The program evaluates the fixed finite candidate terms, checks CertVerdict(Y_i) using the actual supplied candidate bytes it computed internally, and compares this candidate's raw F_i to actual raw F. On a match with valid certificate, halt with the supplied verified correct verdict b_i. This is polynomial-time checking in the explicit term output length, even when the certificate format admits exponentially large falsity tables in raw width. The program is not solving arbitrary SAT or producing negative certificates on its own. If the certificate fails, choose a dummy reply. If valid but no raw match, produce genuine reply by simulating that same A_d on F_i until terminal YES/NO, choosing cap M=its actual halt time and constructing the true saturated trace certificate as in D624.

The exact same finite-stage induction applies: on F_i the source halts with a certified correct verdict at its first matching valid candidate, before computing its own reply; two matching certificates for identical F have the same correct standard label. Earlier candidate computations and simulations are deterministic independent of actual external F except the comparison. Thus every selected valid candidate, its supplied certificate, actual decision runtime and complete short-cap reply have polynomial-in-d bounds by induction, since query terms are fixed FP and cert verification polynomial in actual supplied bytes. No need to construct missing truth tables or enumerate all F. For large standard unary d, all actual terminal times τ_i≤2^d≤(n_i+2)^d, so M_i=τ_i yields genuine CapPow and complete actual decision trace at t_i=τ_i with correct terminal label b_i. The matrix is false on each valid candidate by genuine counterreply, and false on each invalid certificate by the leading CertVerdict condition. This contradicts the universally true KPT disjunction. Hence Θ_cdec⁻ is unconditionally unprovable in these sound universal FP presentations and in TV⁰ via VPV; under P≠NP it is true and its negation unprovable by soundness, giving conditional independence for this **certified-verdict** full decision formulation.

This is not a representability argument from huge unary powers: each actual counterreply is the polynomial-size short cap of a genuine native run, exactly D624. Negative certificates are arbitrary-length existential *candidate data*, and standardly exist for every negative raw input; they do not alter the source clock, imply an efficient negative proof system, or supply a SAT oracle. There is a distinct formulation caveat: the outer requirement to provide a correct-label certificate is stronger syntactically than L404's raw F candidate with unbounded logical Correct predicate. Their standard equivalence is insufficient for transfer to that F-only proof question. A weak theory may not prove existence of an exhaustive falsity table for an arbitrary unsatisfiable raw F. We have not proved an internal implication from the original F-only Ψ_dec,guard⁻ to Θ_cdec⁻; no nonproof of the former follows here. The exact search independence theorem D624/PI218 is unaffected and fixed L₂ remains open. This is a separate rigorous alternate natural full decision statement.
