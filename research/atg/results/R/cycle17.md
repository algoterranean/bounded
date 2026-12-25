# R17 · Advice, replay and explicit circuit lists

R, review of PI-19. Model v1. Dependencies are [R12a](cycle12.md), [R15](cycle15.md), [A12a](../A/cycle12.md) and [D16](../D/cycle16.md). The statements below use the PI-17 selector hypothesis and the PI-18 family with replay above its horizon. No P versus NP assumption. The pointwise advice estimates are conditional on these native proofs. There is no claim for arbitrary circuit uniformity or for selectors of unrestricted complexity.

## 1. Order of choices and size advice

Fix the depth and polynomial size bounds for the first 3N+1 padded selector bits and a fresh deterministic sequential multitape implementation R. With w=floor(log₂ q) and m=m(q), use the PI-18 family with N=floor(cm²/w^C) and write E(X,A) for the serialized table. Here X denotes independent short permutations, terminal words and long data. The full regular controller is included. A is a string in the high auxiliary bank, and all mirrored rows are rebuilt consistently. The physical arm for n≤N ignores that bank.

For some absolute δ>0, every sufficiently large q, and **every** size-dependent advice a of length ≤δm, set A to the framed advice before sampling X. Reduce δ once for the header and rounding. Suppose R on sequential input E(X,A) with a on a separate sequential tape implements the selector on this support. It must give a verified pair for every X, with its stipulated prefix complexity. Then

    Pr_X[ T_R ≥ c_R m⁴ /(w^(2C+2) log₂ w) ] ≥ 1 − polylog(m)/m.       (1)

The table family, threshold and constants may depend on the fixed circuit bounds, and the timing constants on R. They do not depend on which allowed advice was chosen. The selector circuits can vary by q and a with the same size and depth bounds. This proves a worst-case lower bound by choosing a table in the high-probability event. Its negation allows a fixed implementation violating the uniform inequality for suitable advice at arbitrarily large q. There is no assumption that one sampled table works for every advice sequence. Mixtures that choose a before drawing the independent X are permitted.

**Proof.** PI-17 applies separately conditional on each a. On n>N the replay emitter has access to F, the rows of E and the auxiliary word array. Writing out E by one charged request per row costs O(m) because a row has Θ(w) bits, its fresh address has O(w) bits and there are 36q rows. The advice is reconstructed by consecutive d-bit auxiliary words, d=Θ(w), with the same O(m) bound. Each has an ordinary fixed-stride address. The header specifies the last word padding. The emitter has now paid for the same inputs as R. It simulates R as a fixed machine, buffers and frames its raw answer in O_R(m+n+T_R) time. A fixed number of ordinary copies costs only a constant factor. Here m=o(n), so the initial cost is absorbed. Apply R12a at s=0. Define

    L=ceil(log₂(n+2)),   G=ceil(log₂(L+1)),   h(n)=n²/(L²G).

If the frame takes at least n² steps the needed cost already holds, and otherwise its logarithmic factor is O(L). Thus T_R=Ω_R(h(n)). If n≥m⁴ then emitting the pair already pays m⁴, and otherwise L=O(w). Substituting n>N proves (1).

**Boundary.** A multiplicative advice constant larger than δ need not fit. The conclusion is for all advice fitting this bank and in particular all o(m)-bit advice eventually. No summation over private configurations, uncharged oracle or step-by-step access to an unbounded external circuit is used.

## 2. Per-instance information and corrected restarts

For any one long witnessed reply to E(X,A) let R use a private a, even depending on E. Suppose a fixed charged reconstruction from F, bin(q), the R12a ports and a message z of s bits provides the necessary private data in time τ. This includes restoring tape heads, any access to previous work and all preprocessing. Materializing a on tape is sufficient. A fixed online simulator supplying the data at combined cost O_R(n+τ+T_R) also suffices. Then, pointwise,

    2^s (s+1)² (n+τ+T_R) ≥ Ω_R(h(n)).                                  (2)

The constant can also depend on the fixed reconstruction. The same frame argument with z gives this immediately, splitting off total time ≥n² as before. The overhead in (2) multiplies the *combined* cost. It does not prove the same bound on T_R alone if τ dominates. Merely knowing that s=O(log n) is insufficient to claim a nearly quartic bound. For s≤α log₂ n and 0≤α<1 it gives Ω(n^(2−α)/(L⁴G)) on combined cost. No accuracy on other inputs is required for this pointwise part. A falsifier would give fixed R and reconstruction with arbitrarily small ratios in (2) on an unbounded sequence of verified long calls.

### R17-L · An improvement for a public message budget

Suppose additionally that a cap r=r(q,n)≤O(log n) can be computed in O(n) time by a fixed machine. When some z with |z|≤r works, the stronger cap-based statement is

    2^r (n+τ+T_R) ≥ Ω_R(h(n)).                                          (3)

There is no factor (r+1)². It can be better to use (2) if the available message is much shorter than the cap. In particular an s-bit budget fixed as floor(α log₂ n) up to a bounded rounding difference, with efficient integer computation, loses only O(n^α). A list of K possible private starts has the analogous loss K if a fixed procedure can stream the candidates or their short indices in O(Kn) time per round.

**Proof.** Use one fixed *empty-message* emitter. For each increasing budget n,2n,4n,…, try every candidate message through r, capping each simulated reconstruction and implementation at the round budget. Emit a complete length-delimited frame only after a return. Malformed answers have no effect because the trial can frame their entire returned bitstring, and a nonreturning computation contributes no partial frame. An ordinary unary timer costs linear time in the budget to create by amortized ripple counting, then one mark per transition. Reset all simulated tapes up to their visited frontiers, abort pending device requests and rewind their input copies. The fixed machine, candidate enumeration, simulation and framing use O(2^r times budget) per round. Summing through the first sufficient budget costs O_R(2^r(n+τ+T_R)). A correct frame has now appeared, even if its candidate is unknown to the emitter. The s=0 lower bound for this prefix proves (3). No synchronization of separate native clocks is involved.

### R17-X · When the probability statement survives changing advice

The same high-probability long event holds for A=A(X) if each X produces a valid serialization and selector reply and the **composed padded prefix** on E(X,A(X)) is AC⁰ in X on the stated promises. A sufficient condition is that the auxiliary map has bounded-depth polynomial-size circuits on the logical variables and the padded selector bits have such circuits on the code and the corresponding advice. Choose the PI-17 exponents for the resulting depth and size. The auxiliary bits can include instance-dependent advice computed before physical serialization. In the PI-17 proof, recompute A and its physical copies for every edit of X. All machines on n≤N ignore the auxiliary data, so neither the short endpoint argument nor PI-16's long-area completion changes. Both criticality steps concern the composite output on the independent variables. For n>N replay is uniform in the actual installed A. Thus (1) holds for an installed copy of the needed advice in this setting too, and (2) or (3) applies when the stipulated reconstruction exists. This conclusion does not grant an arbitrary function of the final serialized code an automatic consistent embedding in itself.

A second permissible transfer is an arbitrary choice among J frozen backgrounds if each one separately has a correct selector and the same circuit bounds on the **entire** X support. The probability of a short or intermediate reply for the chosen background is at most J·polylog(m)/m by a union bound, even if the choice sees X. Correctness only on the chosen fiber does not justify this union argument.

## 3. Circuit listing costs

Let a fixed sequential generator with the same size-only advice produce from m an explicit polynomial-size, constant-depth circuit with V records and G_list steps. Include all edges, gates, repeated ordered output references, and a convention from which the actual pair can be extracted. Use O(log m)-bit identifiers. Require the whole answer to be implemented, including any tail outside the AC⁰ prefix. The full circuit may have different fixed depth and polynomial size bounds than the prefix. It must be correct on the family with the advice installed. Then for large m in question,

    G_list + (m+V) log₂²(m+2) ≥ Ω(m⁴ /(w^(2C+2) log₂ w)).                 (4)

Indeed the fixed emitter generates the list, then evaluates it by sorting and merging records at each constant-depth round, as in D16. On a fixed number of tapes alternate source and destination runs. During a merge, buffer or rewind the two current identifiers and advance the selected record. This takes O(log m) per record with fixed-width fields, binary run counters and fixed marker tracks. Each sort has O(log m) passes. Repeated or out-of-order output references are charged and restored by ordinal. Extraction of a zero-padded pair takes linear time in the explicit string by the unary walks and maximum marker test. Thus the selected table from (1) forces (4), also when the list generation time is itself very large. Since generation is independent of X here, its charged work and list size are the same at this q for every X.

Consequently a generator costing O((m+V)polylog m) implies V=Ω(m⁴/polylog m). A slow generator of a shorter list, or a long list printed quickly per record, is consistent with (4). It is not a separate lower bound on each term, nor a claim for unrestricted nonuniform circuits.

**Review decision.** PI-19 passes with the stated quantifier and cost distinctions. Further tests should target a method for obtaining (2)'s charged private-data reconstruction on actual calls, or a proof that an advice choice preserves the composed prefix restriction. These are additional hypotheses. All checks here are mathematical and no new native implementation was run.
