# Z5 · Fixed layers of global optimization and bounded truth

**Claim record, revision 1.** Z, review requested from L and X. Mathematical proof for independent audit. Dependencies M0 and the logic of [L1–4](../L/logic.md). Builds on [L3d](../L/cycle5_global.md). The v1 syntax, quadratic deadline, W₂ and L₂ do not change. The added symbols are logical and external. Neither the challenged machine nor the original FP language receives any new operation.

## Theorem and exact negation

Let L be the original FP language. Fix a standard integer r≥1. Let Δᵣ consist of every true L-sentence ∀x Σᵣ(x), with r alternating **bounded string blocks**, existential first, open FP matrix and fixed polynomial bit bounds. Use tuples, padding and dummy blocks as needed. Let I be full bounded induction with parameters. Define two theories of r successive Boolean maximizers below. For **every** L-sentence θ,

    Specᵣ ⊢ θ   iff   U + I ⊢ θ,
    Allᵣ  ⊢ θ   iff   U + I + Δᵣ ⊢ θ.

In fact every model on the right admits a same-domain expansion to the theory on the left, and every reduct of a model on the left satisfies its right-hand theory. A mismatch in either implication for some r,θ negates the consequence claim. For the expansion claim a single nonexpandable model or bad reduct suffices.

For r=1 this proves conservativity even with arbitrary polynomial oracle computations named. For r>1 the later **objective may depend on the full earlier answers**, including how ties are broken. This is stronger than using earlier optimum values as bits. No equality between the theories in their expanded languages is claimed for r>1.

## Definitions

* A level j description C explicitly lists an acyclic Boolean circuit with d≤|C| input bits and one output bit. For i<j, gates may also query Gᵢ and read its answer. Wire bundles have explicitly listed widths and encode strings with a length field and padded payload. A query bundle has a fixed capacity, the answer bundle has room for this capacity, and invalid bundle encodings decode to ε. Gates are in dependency order. Invalid descriptions have unique answer ε. At level 1 this is the ordinary optimization problem of L3d.
* For valid C, Gⱼ(C) can be **any** d-bit assignment maximizing that output given the already fixed lower functions. Ties need not be broken canonically. Choices are shared across all uses. The zero-input case has just ε. A legal standard tower always exists by successive finite maximization.
* Name all deterministic, polynomially clocked computations with direct oracle access to these G symbols, including circuit evaluators Eⱼ(C,a). Use a fixed polynomial per machine bounding time, queries, lengths and workspace, and totalize malformed inputs by defaults. Calls to other named computations mean inlining fixed definitions. No circular program definitions. Provide a transcript symbol for every such computation. A transcript lists configurations, queries and answers with polynomial bit bounds. Validity consists of the open FP test of the deterministic steps with the recorded answers and the requirement that each oracle record agrees with the indicated Gᵢ. The latter is a bounded universal test over indices.
* Specᵣ contains U, bounded induction in the expanded language, the transcript and output defining axioms, and the shape and optimality laws of each Gⱼ using Eⱼ. Allᵣ instead contains expanded bounded induction and all open universal closures true for every standard legal tower with its actual computations. This includes the defining laws. For example, agreement of each transcript record with its oracle is universally closed over the input **and record index**. The conditions on an indexed record are open FP tests. Thus Allᵣ extends Specᵣ.

## Internal histories and the first equivalence

For a fixed machine and legal shape bounds, existence and uniqueness of its history follow from bounded induction in the language of its oracles. Encode a fixed-width array of clock-many configurations and the current prefix length, zeroing unused slots. Use absorbing halts. A bounded formula asserts existence of the correct prefix through i. The blank prefix is given by an FP term. At i below the clock, use the actual oracle value at a query, then an FP append operation. Local array and transition identities, including preservation of every earlier slot, are open universal FP truths with the answer as a variable. The output bound on each oracle makes the slot fit. Induction gives the full history. Agreement of two such arrays up to i propagates because queries are deterministic and equal queries have equal answers. This proof also gives bounded graphs for all the computations when the oracle graphs are boundedly definable. It requires no externally finite enumeration of a nonstandard clock.

In any M ⊨ U+I choose the **least** maximizing assignment internally at each level, in increasing j. With lower choices boundedly defined, Eⱼ has a bounded graph by the preceding paragraph. If some assignment gives one, bounded induction supplies the least such assignment. One can induct on the endpoint of the interval searched, retaining the least hit if a hit exists. Otherwise take the all-zero assignment. Invalid descriptions get ε. This defines Gⱼ by a bounded graph with a polynomial bit bound. Expand the named computations by their unique histories. Substituting these graphs throughout any one expanded bounded formula preserves boundedness because the fixed compositions have polynomial length bounds. Hence expanded induction holds. This is an expansion to Specᵣ. The reverse reduct is immediate.

## Why each extra level costs only one bounded block

For this part **only**, fix the least-maximizer expansion. Let Badⱼ(C,a) say that a differs from the canonical answer. It has a Σⱼ definition in L, correct in every M ⊨ U+I under this expansion.

At j=1, the objective test is FP. At j>1, the claim that Eⱼ(C,a) has bit b is expressed by existence of a polynomially bounded evaluation history with that output, passing its open deterministic checks and with

    no record k of type i<j having Badᵢ(query(k),answer(k)).

An offending record is Σⱼ₋₁ by induction, since choosing k joins its leading existential block. Correctness of this history characterization in M follows from the earlier uniqueness proof and the definitions of Badᵢ. Thus either output bit has a Σⱼ definition. For j=1 the corresponding base assertion needs no history guesses.

Now a is wrong if it violates shape, or, on a valid circuit and proper shape, some d-bit b gets a larger bit, or some b<a gets the same bit. Use a disjunction over the two possible bits, expressing **both** evaluations positively. The guess of b joins the leading existential block. This gives Badⱼ of class Σⱼ also when j=1. Finite conjunction and disjunction at equal alternation depth use renamed, padded blocks. All ranges can be made nonempty by canonical string fields with guards, and lengths have fixed polynomial majorants in the outside parameters. This proves the promised induction.

Take any shared universal axiom ∀x φ(x). Evaluate the fixed open formula by an inlined deterministic polynomial oracle computation. A false evaluation would have a polynomial history t including all calls across all terms. Let Reject(x,t) check deterministic syntax and a false result using the recorded answers only. The following is standard-true in L,

    ∀x,t [Reject(x,t) → ∃k≤|t| ⋁_{j=1}^r (record k is a j-query
                                  with Badⱼ(query(k),answer(k)))].

Here k is bounded by the history length, j ranges over the fixed finite list 1,…,r, and the notation means a bounded k and finite disjunction over j. Otherwise the history is correct for the standard least-maximizer tower, contradicting shared truth. The displayed sentence is in Δᵣ after the preceding block conversions. In a model of U+I+Δᵣ the canonical expansion has no such bad record. Its actual history therefore cannot reject. Inlining agrees with the named outputs by uniqueness of each component trace, inductively over the fixed formula. This works simultaneously for every shared axiom. **No extension of an arbitrary partial table of lower choices is needed.** Such an extension could change higher optima.

## Recovering Δᵣ in Allᵣ

Normalize a bounded existential-first predicate to fixed-width blocks with open matrix. Variable lengths can be represented by a length field and payload. For invalid fields conjoin the validity test at an existential block and use an implication at a universal block. A polynomial majorant for each width follows by composing the fixed bounds. The decoding and re-encoding identities are universal FP truths. Empty permitted ranges use the same guards. This normalization is valid internally in U by elementary quantifier rules.

For each fixed Σⱼ predicate P(z) = ∃a Q(z,a) with Q of class Πⱼ₋₁, construct an FP circuit-description map C_P(z) of level j with free input a. At j=1 unroll the open test. At higher levels use the already constructed expression for ¬Q(z,a), a Σⱼ₋₁ predicate, and negate its answer bit. The expression for an existential predicate at any level is the bit

    Eⱼ(C_P(z),Gⱼ(C_P(z))).

To compile the lower expression with a free, unroll its deterministic polynomial computation into Boolean gates and lower oracle gates, using fixed padded bundles, with a separate candidate call for each allowed oracle type per time layer and multiplexing the needed result. This is a polynomial description for fixed depth. For each level the validity, input width and agreement of Eⱼ(C_P(z),a) with the lower expression on every correctly sized a are **open universal truths in the expanded language**, valid regardless of tie choices. They therefore hold in Allᵣ. By induction on the fixed level and the optimality law, the bit expression is internally equivalent to P. In particular a true ∀z P(z) gives a shared universal assertion of that bit, hence Allᵣ proves the original sentence. This proves the reduct assertion, and the two consequence equivalences follow by completeness.

## Impact and limits

For L₂, Specᵣ still has exactly the FP selector criterion by L1 and L3. Allᵣ has exactly the polynomial failure bound PB by L4, since Δ₁ suffices for PB ⇒ provability, while every true bounded axiom plus U and I holds in the no-PB cut. The same criterion thus persists at every fixed r. This does **not** prove PB ⇒ Sel or NoRef₂. Standard P ≠ NP and soundness separately exclude a proof of ¬L₂. No new oracle is a native resource.

For the last question in [L3d](../L/cycle5_global.md), Spec₁ proves every Δ₁ axiom exactly when U+I does. Consequently a separation would need a model of U+I omitting a true bounded totality. Every such model already admits a global optimization expansion with the specified computation laws. This removes the expansion requirement from that further search.
