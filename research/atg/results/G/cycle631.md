# G631 — Why the adjustable-exponent KPT diagonal does not yet imply the fixed quadratic endpoint

The reviewed Cycle626 theorem excludes bare proofs of the exact wholly guarded saturated full SAT-search lower-bound Ψ, in bare PV₁ (flat length translation) and TV⁰/VPV. Under P≠NP it is independent there. The original fixed marked quadratic L₂ remains a separate target. L404 establishes Ψ→L₂ internally at the stated endpoint; this is the **wrong implication direction** for transferring nonproof of Ψ to nonproof of L₂. The converse, or a direct contradiction from a hypothetical bare proof of L₂, is still missing.

This memo tests literal full-clock padding/recoding and the direct self-code diagonal. It gives two exact quantitative obstacles and a conditional transfer criterion, not a new source example or a universal impossibility theorem.

## 1. The original fixed-clock quine has no final adjustable exponent

Assume temporarily bare PV₁ proves original L₂. By L72/PI203 and ordinary witnessing, a fixed PV term r returns a genuine checked quadratic failure tuple on every valid marked table in the standard structure; correctness is bare-proved, not merely true. The term may contain an actual full native failed trace and a genuine positive pair (F,a). Use Cycle626's explicit parameterized native self-code constructor E_D=C(s,s,D), where the program recomputes its exact marked code e_D and computes its supplied candidate r(e_D), compares the actual raw native input to F, and if equal appends the supplied genuine checking answer (and accepts). The checking witness is computed internally by the term; it is not on the actual raw input tape.

Let n_D=|F| and τ_D be the actual number of native updates to acceptance on that matched F. If

    τ_D ≤ (n_D+2)^2,                                                (1)

then this genuinely successful original fixed-clock trace contradicts r's failure check. This gives a concrete sufficient condition for the self-code route, but the adjustable exponent argument only proves τ_D≤p(|D|) and n_D≤p'(|D|) for some proof-dependent fixed polynomials after explicit compiler overhead. A bound on n_D from above is not a lower bound. The full-exponent proof instead chooses d=|D| so 2^d>p(d), automatically dominating even the smallest raw F; there is no corresponding implication to (1).

For the literal Cycle626 compiler that initializes all |D| data bits on blank work tapes before running the interpreter, with no pre-initialization accept branch, even a fixed genuine small positive native F₀ has a constant quadratic clock, while that initialization alone uses Ω(|D|) actual updates (at most two physical work cells written per update). For sufficiently long D this literal wrapper misses F₀ under Q. A fixed-clock refuter is allowed to select such a genuine miss. One can change the compiler to special-case short inputs before initialization, but no universal floor strong enough to imply (1) is thereby obtained. PI182's checked explicit blacklist construction yields at most a logarithmic-in-table-length uniform floor at polynomial size; excluding every raw input up to a polynomial floor by that explicit method requires an exponentially large serialized dictionary. The direct diagonal therefore cannot merely be run with d fixed at 2.

Offline hardcoding r's output in the native table would remove its online computation cost only if the hardcoded table's **own literal code** were the input to r producing precisely that hardcoded answer. A semantic recursion theorem for arbitrary machine programs does not supply such a literal fixed point or a small resulting code. Indeed for the ordinary compiler that solves a supplied explicit candidate, a correct refuter must avoid that very candidate. No fixed-point theorem guarantees equality of that string-valued composition. The Cycle626 self-compiler intentionally solves this literal issue by recomputing its code and candidate online, paying the real cost. Removing that cost needs a new proof-sensitive argument.

## 2. Partial full-clock padding: an unavoidable off-image reply for polynomial compiler sizes

Consider the natural attempt to transform a high-exponent machine E and parameter d into a quadratic wrapper A_(E,d). On a specially padded positive raw input G, decode the shorter positive original raw F, simulate E on F, and lift its verifying answer to G. To accommodate a full ordinary d-clock by ordinary nonaccelerated simulation within the quadratic deadline, the padding image must satisfy at least the length inequality

    (n(F)+2)^d ≤ (n(G)+2)^2,

and actual simulation overhead, decoding and output can only demand more slack. Thus every such padded image word has

    n(G)+2 ≥ (n(F)+2)^(d/2) ≥ 2^(d/2).                              (2)

This observation is purely about full-clock fit; it does not assert that every actual successful high-exponent run needs its full clock.

Fix an ordinary E. Suppose the explicit marked wrapper table A_(E,D) can be compiled in polynomial time in the unary parameter length d=|D| (as would be required for a direct uniform PV term construction with that representation). Its actual serialized length is bounded by a fixed polynomial in d. Under the hypothetical bare L₂ proof, the extracted fixed PV r on this table returns Y of length polynomial in that marked table length, hence polynomial in d. In particular its extracted actual raw n(G)≤poly(d). By (2), for all sufficiently large ordinary d this reply is **necessarily outside** the proposed full-clock padding image. This is independent of the exponent of r; exponential eventually dominates every fixed polynomial. It uses actual raw lengths, not a nominal padded bound on a separately represented field.

So a proof-derived fixed-quadratic refuter cannot supply literal exponentially long padded challenges on a polynomial-size wrapper sequence at large unary exponents. Merely simulating E successfully on the padded image does not prove that the off-image actual quadratic failure implies anything about E's original d-clock on a positive F. A wrapper handling arbitrary off-image positives by a separate fast method would require an additional genuine SAT-search theorem. Expanding the explicit wrapper exponentially to admit large replies abandons the uniform FP-in-d compilation needed for this proof-transfer construction; it does not by itself create a contradiction or pay r's online time.

If the padding lower bound is relaxed by a factor C(d) in the clock inequality, the same exponential-versus-polynomial obstacle holds whenever the **minimum padded length still grows faster than every polynomial in d**. In particular polynomial overhead factors do not eliminate it. We do not assume it for arbitrary aggressive acceleration (which may skip most of a high-exponent clock), or for an exponent-dependent exponential acceleration allowance; those require a different argument.

## 3. Total full-clock compression of every challenge would decide SAT

There is a second, semantic barrier to avoiding the off-image issue by requiring every positive raw G to decode into a sufficiently short original positive challenge. State the concrete attempted recoding assumptions explicitly:

* A uniform deterministic time-polynomial decoder R(D,G), on every genuinely positive original raw G, returns a positive raw F and any polynomially sized auxiliary data for reconstruction; D is the exact unary-size exponent parameter with d=|D|. On negative/malformed G it may return arbitrary data.
* A uniform polynomial-time lift L(D,G,F,w,aux) maps a genuine verifying witness w of F to a genuine verifying answer for G in that positive case (enough that at least one such w lifts correctly).
* There exist fixed ordinary constants α,β such that the decoded F for every such positive input satisfies a full-clock compression bound

      (|F|+2)^d ≤ 2^(αd) (|G|+2)^β.                               (3)

For ordinary full-clock simulation fit take α=0,β=2; this statement even permits a larger fixed polynomial in G and a fixed-base exponential-in-d factor. Polynomial-in-d factors are absorbed into such a factor. The assumptions are deliberately about literal actual raw lengths and reconstructed genuine answers, not about arbitrary SAT predicates or a guessed checking answer provided externally.

**Theorem.** These assumptions imply P=NP.

Proof. Given any raw G of length N, choose d=ceil(log₂(N+2)) and its actual d-bit representative D, and run the polynomial decoder. For positive G, (3) implies

    |F|+2 ≤ 2^α (N+2)^(β/d) ≤ 2^(α+β).

Thus the decoded F has constant raw length independent of G. The original unary-name verifier has assignment length bounded by actual raw length; enumerate every candidate assignment of this constant-size F, retain the genuinely verifying ones, run the lift, and verify the resulting answer against original G. Accept iff one verifies. For positive G the decoder/lift guarantee ensures one does; for negative or malformed G verification prevents false accept, regardless of what the decoder returns. One can reject oversized decoder outputs before enumeration since they cannot arise on positive G under (3). All work is polynomial in N (d=O(log N)), and the native raw SAT language is NP-complete. Hence P=NP. The same proof permits a polynomially enumerable portfolio of constant-size decoded F's with at least one genuine lift on positives.

Consequently under the very premise P≠NP of interest, a uniform total full-clock compression/witness lifting reduction of this explicit kind cannot supply the missing proof transfer. This does not rule out an E-specific or proof-sensitive construction that does not satisfy (3), that uses a principled actual early accepting simulation instead of full-clock length, or that extracts failure by a different mechanism rather than decoding/lifting every positive G. Nor does it rule out a fixed-d padding scheme in isolation; the decisive step is uniformity over adjustable unary d. This is a barrier to a precise attempted recoding, not an unconditional impossibility of the original endpoint.

## 4. Exact remaining sufficient bridge

A genuinely new proof-sensitive bridge would suffice: for arbitrary marked E and unary d, a PV construction (or construction specialized to a hypothetical bare proof of L₂) that uses the original checked quadratic refuter to produce Y with Good(Y) and exclude **every supplied actual successful capped trace of E at that d**, under the unchanged original literal checkers. If bare L₂ implies that exact wholly guarded Ψ, Cycle626 immediately yields original bare nonproof; under P≠NP soundness then yields fixed-quadratic independence. A projection from any actual quadratic miss of a constructed wrapper to such a Y, with genuine universal-check preservation proved internally, would be enough. No such projection is shown here. Ordinary partial padding alone has the off-image failure quantified in §2, while the natural total full-clock compression workaround has the semantic barrier §3.

For direct self-code, proving (1) on some actual selected candidate of the hypothetical witnessed r would likewise suffice. This might require a theorem exploiting the **bare correctness proof**, not just r's external FP behavior; PI195's conditional true-refuter scenario is still a warning against assuming absence of all ordinary selectors. The all-exponent KPT theorem remains a real and independent result for the exact natural full saturated formulation. It neither makes every fixed clock formula independent nor makes arbitrary standard-semantic formulations interchangeable.

No synthetic controls or new profile geometry are relevant to these mathematical obstacles.
