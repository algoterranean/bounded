# Z315 · Zero-overhead hard trace amplification from short native success

Cycle 315. Dependencies [Z306](cycle306.md), [E307](../E/cycle307.md), [D310](../D/cycle310.md), [PI-36](../../proofs/graded-traces.md), [L22](../L/cycle22.md), [PI-181](../../proofs/short_trace_degree311.md). Use exact marked native v1 (36 rows per state, actual one-cell input moves, two work tapes, inclusive deadline Q(n)=(n+2)^2, append-only output at most one bit per update, arbitrary verifying assignment). This removes the **entire native time slack** in Z306's conditional compressed short-success assumption. The remaining *state-scale* assumption is not known from P≠NP or P/poly. This is not an unconditional independence theorem for the bare SAT lower bound.

## A prefix-completion fact specific to the native raw CNF grammar

Suppose F is a positive native CNF word of length n>R, and 1≤t≤floor(R/64), R≥64. There exists another positive native raw CNF word G such that

* length(G)≤4t+32≤R, and length(G)≥t;
* its first t raw bits agree with F;
* its greatest variable name exceeds t.

Proof: copy the first t bits of F and the at most two additional bits needed to reach a full token boundary. This legal syntactic prefix has length at most t+2. Every completed clause is simultaneously satisfiable (restrict a satisfying assignment for F); an unfinished clause need not be satisfied by that restriction. If the last complete token is a sign, append one unary stroke and a literal end; if it is a unary stroke, just append a literal end. If the prefix ends on a closed clause, open another clause. Otherwise it is in an opened clause, possibly with one or more completed literals. Append the positive-sign literal with fresh name j=t+4, in the original unary index grammar, terminate that literal and close the clause. Its sign, j index strokes, terminating token and clause close cost 3j+9 bits; the earlier completion or opening adds at most six bits. The aggregate is in fact at most 4t+29, and the looser 4t+32 bound covers all cases. All previous names fit below j: each completed index was unary, and the only added stroke in the completion of the previous literal (if any) follows an actual sign with no preceding index strokes. The new clause is satisfied by assigning bit j to one and using the original positive assignment on completed old clauses. If the fresh literal is in a partly copied clause, its truth suffices irrespective of the newly completed partial literal. New variables not previously assigned can have arbitrary other values. The new maximum j exceeds t; thus every verifying answer has exactly j bits (not less, even if values on unused lower variable names are don't-cares). This uses the v1 rule for answer length, not a general statement for alternative SAT witness encodings.

An exact bound of four is not essential; any fixed multiple gives an equivalent asymptotic scale. The positive completion is standard existence and an explicit native grammar construction, not a short solver: only copying few extra prefix bits and the obvious fresh literal is needed, with no search for a verifying assignment by the native table.

## Early halt obstruction for actual short-success tables

Let S be any actual valid native table which solves every positive raw CNF of length ≤R **within its full Q(n)**. There is no spare-time hypothesis. On every positive F of length n>R, its native execution is live at each time 0≤t≤H=floor(R/64).

Indeed if it first halts at any time t≤H, it previously scanned at most the first t raw bits, since head starts at the true left sentinel and can move by at most one cell per update. In fact t−1 is sufficient; we use t. It sees no right sentinel within these updates. Choose G by the prefix-completion fact above. Both runs agree in all scanned symbols and hence, by determinism including both hidden work origins, are exactly identical through t. The right sentinel of G is also beyond the possible scanned positions; the true left sentinel is the same. Because length(G)≥t, its native clock allows t updates. If S rejects F at that update, S rejects G. If S accepts, it has emitted at most t bits including the final accepting update, but every verifying answer for G has length j=t+4. Thus S also fails the positive G at its full clock (halt freezes, no later bytes appended). Both contradict the stipulated all-short success. The argument covers every early halt, including early *accepted* output that might be a correct witness on some long F. It does not claim S never halts between H and R, or that it necessarily fails on long F.

The hard endpoint therefore need not test the length of F, scan the input, rewind, reject long words, or read additional cells. An all-short solver itself cannot have a too-early terminal computation on a long positive formula. This is a genuine unpadded-time resource consequence of the native word encoding.

## Exact product amplifier with unchanged transition clock

Fix a rational 0<α<1 and Bα as in Z297. Suppose there exist unbounded standard integers R, ordinary valid native tables S_R with q_R states, and

    log R / (log(q_R+2))^α → ∞                         (Eα-zero)

along that family, such that each S_R solves every positive raw word of length n≤R within **Q(n)**, rather than Q(n)−2(n+1) as required by Z306. No uniform generation is assumed.

Let H=floor(R/64) and independent a∈{0,1}^H. Build a new table E_a with live states (u,i,b) for each original live state u of S_R, i∈{0,…,H}, b∈{0,1}; identify its unique start copy (u_start,0,0) with the designated initial state. For each of the 36 scan rows copy the original physical actions verbatim: same work writes, same head moves, same append action, same actual halt status. If the original row is terminal, redirect to the shared accept/reject destination; no extra update. If the successor u' is live and i<H, use live destination (u',i+1,b⊕a_{i+1}); at i=H use (u',H,b). All state names and destination width are fixed across a. Each variable bit of each destination field is a literal or constant of exactly one a_j. On terminal rows, no parity information is required. The decoder remaps all names without changing the original hardware time, output words or head positions. This constructs an actual native legal table, including all irrelevant legal/default rows, with size

    |E_a|=O(q_R (H+1) log(q_R(H+1)+2)),

uniform polynomial overhead in R+q_R, including 36 rows and the destination fields. The computation is one ordinary transition of S_R per transition of E_a; label projection gives the identical original run at every time. Product evolution does not add any scan, work cell, output bit or rewind.

All actual successes of S_R are therefore preserved at their exact original clock Q(n); all genuine failures are preserved too. In particular, no good formula through R can witness L⁺ for E_a. On any good n>R, by the early halt lemma S_R and E_a are live at time H. Their full native deadline Q(n)>H. In every actual genuine failing trace, the stage-H component of the new live state is b=⊕_{j≤H}a_j, obtained in exactly H native steps independent of which formula and verifying assignment were supplied. This is not a new clock or an inflated raw challenge; the full trace is the old input's own Q(n).

For the V⁰(2) version replace b by a count c∈{0,…,i}, update c←c+a_{i+1} in every live step before H, and freeze it at H. This adds O(q_R(H+1)^2) states, still within polynomial overhead. Every variable destination bit is again a literal or constant of one a_j. At time H the OR of live state indicators with c>H/2 gives strict majority on a; no bare parity lower bound is asserted for the parity-gate theory. If S_R is terminal on a short formula after or before H, the original success is still preserved; any forgotten accumulator value on terminal transitions is irrelevant because such a trace cannot witness L⁺.

## Bare L⁺ conditional nonproof and state lower-bound converse

Under Eα-zero, the same finite-term extraction and PI-36 finite-field approximant argument as Z306/E307 proves

    V⁰+Bα ⊬ L⁺,
    V⁰(2)+Bα ⊬ L⁺.

They remain valid with all standard fixed-program grants at the same/lower scale, Z297's certified bounded-program variant and compatible true bounded universal axioms, by the corresponding small-gate term hull. For a hypothetical proof, finite-term extraction produces on every standard table some good pair and *actual* full failing trace. If some E_a has no genuine failure, that alone contradicts the proof's soundness. Otherwise take any passing witness term for each E_a and inspect the fixed time-H live state; a shallow OR of the appropriate new state indices gives the exact hard bit. The term witness selection and test are polynomial-size fixed-depth circuits in the charged marked E_a size M, including the full candidate output dimensions. No external search among all inputs, positivity testing, or need to know which long challenge is selected occurs. The presumed proof must supply at least one passing full trace; uniqueness makes every passing trace's hard-state projection agree. The compiled E_a itself is a literal/constant substitution in the independent bits a (nonuniform S_R fixed across a). Thus composition gives a fixed-depth small-gate circuit for parity (for V⁰+Bα) or strict majority (for V⁰(2)+Bα). As in PI-36, its approximation degree over F₃ respectively F₂ is

    exp(O((log M)^α)) = o(sqrt(H)),

because log M=O(log(q_R+2)+log R), H=Θ(R), α<1, and Eα-zero. The 7/8 approximating-degree contradiction is exactly the finite-field argument of PI-36; the endpoint is on a genuine live trace and no endpoint extraction from an arbitrary polylogarithmically short run is claimed. This also avoids the short-miss probabilistic-degree barrier E307a by the hypothesis that none of those short failures exists.

If additionally P≠NP, standard truth of the bare L⁺ sentence follows (any actual solver for all positive formulas would decide SAT by verifying its own answer), and soundness excludes its negation. This is conditional two-sided independence of the original *bare positive* formulation in these intermediate theories with the new, weaker envelope premise. It remains a theorem about the stated two-sorted theories; no PV₁ or NoRef₂ transfer follows.

Conversely, a proof in one of those theories would fix the constants of the small-gate degree bound. The same algebra as Z306 then forces for some c>0 and all sufficiently large R

    q_R ≥ exp(c (log R)^(1/α))

for **every** ordinary actual native table solving all positive input widths n≤R at the full quadratic deadline Q(n), irrespective of spare clock. This is a sharper conditional lower bound than Z306's restricted slack-solver bound. No such finite state lower bound follows unconditionally here.

The two premises Eα-zero and Eα-slack have the explicit implication Eα-slack⇒Eα-zero, with no assertion that the converse is false or true. The concrete advance is that no slack conversion is needed to get the conditional nonproof. It also removes the extra 2n+2 visible-event margin in the application of a D310-style offline compiler: any one actual multi-length transducer satisfying the state-scale bound and at most Q(n) actual native events on each positive input suffices, and a length-specific D310 dispatch can now spend 2n+2 of that full budget rather than needing to leave a second scan/rewind slack. In other words, if such a family of length-specific transducers needs up to Q(n)−2n−2=n²+2n+2 visible events after dispatch, that condition is sufficient under the new theorem. It does not lose visibility of the final accepting transition or silently accelerate input moves.

## Scope and significance

The proof leverages two syntactic features of the native SAT problem, unary name indices and exact output length. A long positive input cannot be distinguished from some short positive completion of its observed prefix until a sufficient number of steps has elapsed, and its too-early terminal output cannot accidentally solve *all* those completions. One genuine consequence is full exact-clock preservation, instead of the previous scanner's overhead which could turn genuine short successes into missed pairs. The conditional bare L⁺ argument is a timed product with a hard function on independent code bits, not a modification by a length-floor guard. It would not follow for a different witness format allowing the input to supply an answer template, arbitrary random input access, or unbounded emitted output per native update; those would defeat the early halt argument.

This does not produce compact all-short solver families, does not follow from NP⊆P/poly, and asserts no relation from this premise to P≠NP. The two-sorted hierarchy of trace axioms and the guarded independence results remain as before. For negative-tail L⁻ or mixed formulations, a separate short success tableau inhabiting the actual term hull remains necessary; the timed product does not itself name those tableaux. The result specifically concerns the full positive failing-trace witness, where uniqueness is enough for the completion argument.

Finite control [zero315.py](../../experiments/zero315.py) checks 1,758 positive prefix completions (exact raw grammar and witness verification), and 800 actual serialized parity/majority product runs against their original tables, with 3,819 checked live endpoints and projection of physical configurations. These test the concrete completion/product operations, not the compressed short-success hypothesis or any proof-theoretic nonproof by experiment.
