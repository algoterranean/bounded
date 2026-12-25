# E669 — Ordinary binary clock: bypass costly term evaluations by actual early search replies

This cycle keeps R630's exact ordinary binary numeric exponent early-success formula; no new clock family, no compressed or altered trace, and no SAT speed assumption. The new theorem excludes a concrete class of proof extractions with at most one long shortcut miss, and quantifies a necessary long-reply feedback in any hypothetical fixed-level proof. It does not establish that every proof has this shortcut property, so unrestricted ordinary independence above PV remains open.

## 1. The resource is actual native reply time, not external candidate generation

Use exactly the original marked native search, raw CNF syntax, Good including a genuine checking witness, two true work origins, unread append output, inclusive terminal row and native emitted-answer verification. For R630's binary-exponent early formula, the numerical exponent d itself is supplied in ordinary bits. The universal reply is actual elapsed tally U and complete chronological trace Z (and numeric τ=|U| if present). Its comparator checks τ≤(n+2)^d in fixed FP by capped binary squaring; no full d-row chain is needed. Fix ordinary d=2^ℓ, with binary bit length ℓ+1. Every such choice remains an ordinary polynomial clock in actual raw n. The compiler can recover ℓ from this literal parameter and its actual self-code has size polynomial in ℓ.

If a fixed T₂^i proves the exact sentence, Buss KPT (E637) gives k fixed terms h_j in FP^{Σ_i^p} whose standard sequential disjunction is universally true. Each fixed h_j has polynomial output bit length in its actual inputs and a deterministic implementation of time 2^{p(S)} for a fixed polynomial p in the supplied bit length S, by exhaustive simulation of its fixed PH queries. Crucially the teacher computing the canonical candidates externally may take as much time as needed. The clock guard requires only that the **actual native E_d on each selected positive F_j** successfully halt within its own clock; it does not charge the external construction of the whole disjunction's counterexample. In PI218 we charged h_j evaluation to E_d because it recomputed the proof-directed list on every raw input. This cycle decouples those costs on a recognizable subset of candidates.

## 2. Actual front-loaded native shortcut and canonical dialogue

Fix any rational δ=a/b with 0<δ<1 and a,b positive standard integers. Include in the actual source p, *before* the proof-directed evaluator, the following deterministic raw-input search shortcut S_ℓ:

- parse raw F using the original legal CNF syntax, collect its distinct unary names, and count r;
- if r^b≤ℓ^a, enumerate all assignments to these r distinct variables, checking all clauses exactly;
- if a satisfying assignment is found, append a complete dense verifying assignment of the exact maximum-name length (using fixed default bits at unused names), and accept; otherwise continue to fallback. On malformed formula the shortcut may simply skip.

All arithmetic here is ordinary fixed computation on actual integer counters; the threshold is decidable with fixed powers. The actual maximum legal unary name is at most raw length n. Distinct variable collection, evaluation of one assignment and dense output use a polynomial in n+ℓ+2. Thus for every Good pair with r≤ℓ^δ the real native shortcut succeeds, including empty CNF with r=0, and its actual runtime after the fixed compiler/interpreter overhead is at most

    (n+ℓ+c)^c · 2^{c ℓ^δ}

for a fixed c. The check on r>threshold only parses/counts and skips, without enumerating exponentially many assignments. All outputs are verified assignments of the actual raw formula, independent of its supplied checking assignment. No SAT speed hypothesis is used. One can add any fixed uniformly recognizable and correctly solvable tractable syntax to this shortcut; the proof below uses its exact verified success/range property, not any claim every formula is tractable.

If the shortcut does not accept, use the genuine PI218/R630 proof-guided fallback: compute exact marked self-code e=mark(C(s,s,D)), actual ordinary d=2^ℓ parameter, loop j=1,...,k, evaluate fixed h_j using deterministic PH simulators, compare raw F to Good F_j, and emit its genuine supplied assignment before own reply if matched. Else simulate exact same compiled E_d on candidate F_j and supply true first accepting elapsed τ_j and full trace; non-Good gets dummy. Fix s=code(p) externally as usual. The shortcut is part of the actual legal compiled table and visible to the h_j's; no opaque code/advice is hidden.

Canonical sequence is defined from h_j(e,d,H_<j) by finite induction. If Good candidate is solved by shortcut, actual E_d on F_j simply accepts before reaching any fallback. Otherwise it enters fallback, reproduces earlier canonical replies unless matches earlier positive raw F, and accepts at its own comparison before own simulation. Thus every actual candidate reply exists and canonical τ_j is genuine. Duplicate raw words are harmless; a shortcut acceptance for a repeated raw word also verifies. Non-Good gets dummy. The external teacher may evaluate h_j much more slowly than the actual machine's shortcut acceptance: this is legal because the counterexample argument charges the latter native execution, not the computational cost of externally producing a mathematically existing genuine witness. This distinction does not hide time spent inside any fallback run: that run really computes all earlier/current h_j and any necessary previous simulations.

Call a Good canonical candidate **easy** if shortcut accepts; call it **fallback** otherwise (in the concrete threshold shortcut, an actual positive with r>threshold is fallback). We count only Good candidates. The statements below concern the actual canonical path of this modified native program, not hypothetical candidate sequences from the old program without it.

## 3. One fallback anywhere suffices, regardless of all PH term evaluation costs

**Lemma.** If for arbitrarily large ordinary ℓ the actual canonical path just defined has at most one fallback candidate, the putative T₂^i proof is impossible. In particular this requires no ordinary deterministic D or QP bounds for the extracted functions.

Proof: First note that h_j output length is polynomial in its actual input length (including e,d and all prior traces), even when h_j deterministic computation itself is exponential. The exact complete first-accepting trace and elapsed tally sizes are polynomial in |e|+|Y_j|+τ_j+1. Let B_j be a size bound on all canonical candidates/replies up to stage j, not on the teacher's computation time; B₀ is polynomial in ℓ. Fix constants for the finitely many h_j output bounds and actual trace generation.

Until the possible first fallback, each Good formula is shortcut-accepted in time polynomial(n_j+ℓ) times 2^{O(ℓ^δ)}. Since n_j and all outputs have polynomial length in ℓ+B_{j−1}, and the full trace is polynomial in this runtime and same inputs, one may take

    B_j ≤ (ℓ+B_{j−1}+c)^c · 2^{c ℓ^δ}

for a common larger fixed c. Dummy replies cause no problem. Hence log B_j=O(ℓ^δ+log ℓ)=O(ℓ^δ) for every such j, since k is fixed. This bound is on data and actual native reply times; the external PH candidate evaluations can be much slower and are not charged to shortcut runs.

If candidate j is the sole fallback, all earlier h and current h_j inputs are now of lengths ≤2^{O(ℓ^δ)}. On its own raw input the actual native fallback evaluates these h's using fixed deterministic exponential PH simulators, recomputes earlier shortcut replies as necessary, and compares/emits the current assignment (or matches an earlier duplicate). Total time including polynomial native interpreter and full previous reply simulation overhead is bounded by

    τ_j ≤ 2^{2^{O(ℓ^δ)}}.

Its full actual trace and elapsed tally have sizes at most a fixed polynomial of this and its own candidate/table size, still ≤2^{2^{O(ℓ^δ)}}. Every later Good candidate, by hypothesis, uses the shortcut. Its candidate length may be polynomial in this large prior full trace, but its own actual native time is again polynomial in that length times 2^{O(ℓ^δ)}, independently of its externally expensive h computation. Iterating the size recurrence for finitely many remaining stages preserves the double-exponential bound 2^{2^{O(ℓ^δ)}} on all later *actual* times and data lengths. This includes the possibility that the sole fallback is first or last. With no fallback the earlier single-exponential bound suffices.

Because δ<1 and constants/k fixed, for large ℓ

    2^{2^{O(ℓ^δ)}} < 2^{2^ℓ}=2^d ≤(n_j+2)^d

for every Good raw length (even n_j=0). Thus its actual early trace falsifies its guarded matrix. Non-Good candidates falsify theirs regardless of reply. All extracted disjuncts false on genuine standard tuple, contradiction. □

Consequently a putative proof must have **at least two actual shortcut-fallback candidates for every sufficiently large ℓ**, for this fixed threshold δ and the actual code including it. This is stronger than E661's obstruction requiring at least two unrestricted *term computations*: all k h_j may be expensive PH calculations and still the present argument succeeds if only one of their actual native reply computations uses fallback.

## 4. Quantified long-reply feedback: even many short fallbacks are harmless

The preceding proof gives a sharper necessary condition. There exists a fixed ε>0, depending on k and the proof's finite actual polynomial bounds, such that in any canonical path of a hypothetical proof for all sufficiently large ℓ there is an actual fallback candidate *before another fallback* whose native elapsed time exceeds 2^{εℓ}=d^ε. It is not enough merely to produce two formulas outside the small-variable shortcut if the earlier fallbacks have short actual traces.

Precise sufficient converse for the contradiction: assume all fallback candidates other than the last have actual elapsed τ_j≤2^{εℓ}, with sufficiently small fixed ε. There need not be a bound on number outside shortcut other than fixed k. Let B_j again bound all data sizes. There is a common fixed integer c≥2 such that for an early fallback with this elapsed bound,

    log B_j ≤ c(log(ℓ+B_{j−1}+2)+εℓ+1),

using only polynomial output-length and actual trace/tally length bounds. For an easy candidate the analogous inequality has ℓ^δ in place of εℓ and an enlarged c. Therefore before the last fallback,

    log B_j ≤ C^k(log(ℓ+2)+ℓ^δ+εℓ+1)

for some fixed C, by repeated elementary inequalities (increase C to absorb constants). No assumption about the external runtime of these prior h_j evaluations is used, only their output sizes and the given earlier *actual native elapsed* bounds. In particular late fallback term inputs have bit lengths polynomial in this B.

When E_d runs on the last fallback raw F, it may need to evaluate all earlier/current PH h terms and replay all earlier replies, including earlier fallbacks. Its actual interpreter and all those simulations cost at most fixed polynomial overhead of the deterministic PH evaluation time and data sizes plus earlier elapsed times. For a fixed b enlarged to cover those algorithms,

    log τ_last ≤ (ℓ+B_{last−1}+c)^b + poly(ℓ)+O(1).

Choose ε<1/(8b C^{k+1}), and then take ℓ large so logℓ+ℓ^δ negligible relative to εℓ. This yields log τ_last ≤2^{ℓ/2} eventually (enlarge conservative constants if needed). Its actual trace/candidate data then log length ≤2^{(say) 2ℓ/3}, since full trace length fixed polynomial in elapsed+input. Every later Good candidate is easy by definition of last fallback, so each later ordinary shortcut/trace-size recurrence multiplies log size by a fixed constant and adds O(ℓ^δ+logℓ), for fixed k. Hence all later log times <2^ℓ eventually as well. Earlier easy and short fallback times clearly also fit. All actual Good traces then within ordinary d-clock, all KPT matrices false. Contradiction.

Thus any successful proof reduction genuinely has to force an **earlier long actual trace, followed by another candidate which does not admit the shortcut**, at arbitrarily large ordinary binary exponent values; otherwise this argument refutes it. The quantitative statement is proof-specific (ε depends on putative proof), and the converse is not claimed: long early traces do not guarantee the later candidate is unanswerable. It is an exact necessary resource for this proposed proof/configuration, not a lower bound on all SAT algorithms.

## 5. Limits and exact open next step

A uniform polynomial-time partial search shortcut for an additional genuine syntactic class can be incorporated before fallback and broadens the easy set. The above argument needs only its correct actual output and fixed overhead bounds; it can be any independently proved shortcut, possibly chosen from the proof's syntactic information, and the candidate condition then must hold for the actual code with this helper. Declaring the extra class to contain candidates after the fact is not a proof: changing the code can change h_j's outputs. In particular we have no theorem that every proof admits a shortcut that solves all but a final selected candidate. Trying to hardwire predicted oracle answers or candidate assignments into the self-code poses a real fixed-point issue: the list depends on the very table being changed; an arbitrary oracle transducer can inspect an advice bit and demand the opposite answer, so there is no generic consistent static advice assignment. This simple fixed-point obstruction rules out that route without an additional robustness theorem, not all possible proof-specific advice techniques.

Our theorem is for R630's *ordinary binary early* syntax. The actual capped rectangular d+1-row certificate at a binary exponent d=2^ℓ would itself require ≥d length at each previous reply even if the trace were easy, destroying the small ℓ-based data bound. Thus no automatic transfer of the multi-fallback result to that rectangular formulation. Nor does standard equivalence supply a proof transfer from the ordinary unary early formula to binary early at weak endpoints. All comparisons are for the exact original early verifier and actual supplied elapsed tally.

A next sufficient actual theorem could normalize KPT extractions so that all nonfinal fallback traces are short d^ε (with ε proof-dependent as above), or make a proof-selected native shortcut accept those earlier candidates quickly, while preserving its own self-code dependence. This exploits actual reply sizes, not global PH/SAT deterministic speed; later external oracle evaluations may remain arbitrarily costly. We do not know such a normalization. E661's global SAT-in-D assumption gives ordinary higher nonproof already; this proof-local condition offers a distinct target to remove that assumption. No unrestricted ordinary higher nonproof, fixed quadratic L₂ result, PA conclusion, or exotic clock escalation.

## 6. Race both actual solvers and use the full (n+2)^d clock

At parent request, a genuine stronger branch bound uses the actual raw n rather than replacing base n+2 by 2. Modify the native source once more to run two deterministic virtual computations in dovetailing order:

- exhaustive assignment search on the distinct names of raw F (unrestricted r), producing the full dense answer;
- the exact self-code and proof-directed fallback evaluator above, whose earlier simulations are of the **actual raced compiled E_d**, not the old fallback-only machine.

The fixed ordinary interpreter stores each simulated computation's own work configuration and virtual append buffer; the real raw input is read-only, each virtual input head is simulated, and no physical output is emitted until a complete verified assignment is available. Interleave steps and when one supplies a successful answer verify its dense assignment against the actual raw formula, then append it for real and halt accept. A rejecting branch cannot prevent the other branch continuing. For Good raw input exhaustive search eventually succeeds; for malformed/negative raw words no incorrectly certified success is introduced. Fixed native implementation on the two physical work tapes uses ordinary polynomial multitrack/multitape overhead in elapsed virtual steps plus table/input/output lengths. In particular completion time is bounded by a fixed polynomial of the *earlier successful branch's* steps and sizes, not their sum to completion. The other branch has run at most the same number of virtual steps before this stopping time. The actual accepting trace includes the final real append and output verification.

As always the finite canonical sequence is defined for this exact new table, with e reflecting the race. Earlier reply induction still works: on F_i the exhaustive branch may finish first; otherwise the fallback reproduces earlier actual replies (or matches an earlier duplicate), reaches current match and supplies genuine answer. Its simulated runs on earlier candidates are of the full actual raced program, and their recorded elapsed times bound their actual simulation costs. Thus both potential success bounds are legitimate even though the executed branch may be different. The previous §3/4 arguments remain valid with "easy" meaning small enough r to ensure the stated exhaustive bound (race can be faster still): proofs only required an upper bound on actual native time, not literal shortcut-first execution.

Let n_i be the raw length and r_i distinct positive unary variable names in a Good candidate. Let S_{i−1} be the sum of bit lengths of actual e,d and all earlier candidate/reply records plus fixed positive padding. Since d=2^ℓ and e polynomial in ℓ, S₀ polynomial in ℓ. In particular S_{i−1} includes every previous genuine elapsed τ_j tally and full trace. A fixed polynomial-output bound of the extracted FP^{Σ_i} terms gives

    n_i ≤ (S_{i−1}+c)^a,
    |Y_i| ≤ (S_{i−1}+c)^a.

Actual good trace reply size satisfies

    |H_i| ≤ (τ_i+S_{i−1}+|Y_i|+c)^p

for fixed a,p,c; no compressed trace substitute. Any actual ℓ-bit setup overhead and complete dense output length≤n_i are included.

Exhaustive branch parse/name-count/satisfiability checks and final dense output cost ≤poly(n_i+ℓ+2)·2^{O(r_i)} in native simulation. More precise than counting all maximum-name assignment bits: enumerate only the r genuinely distinct appearing names, fill unused indices arbitrarily, length maximum name ≤n_i. Fallback, if it reaches its own match, evaluates earlier/current terms with actual input length ≤S_{i−1}+c (for h_i its own fixed list inputs), using deterministic exhaustive simulations of fixed PH predicates. Actual previous reply simulations cost polynomial in previous elapsed times, code and candidate lengths (all charged by S_{i−1}); current raw comparison and output sizes polynomial in S_{i−1}. Thus its virtual time bound is 2^{(S_{i−1}+c)^b} after enlarging fixed b. If it matches earlier, this only shortens. Taking race overhead into account, for fixed constant K and fixed b we obtain

    log₂(τ_i+1) ≤ K min{ r_i+log₂(n_i+ℓ+c), (S_{i−1}+c)^b }.

Constants/polynomial overhead can be absorbed in K,b because each branch's bound also dominates its necessary input/output length. These inequalities bound actual acceptance time of the particular raced native code, not a hypothetical oracle machine.

The genuine clock fits as soon as **either** branch meets

    K[r_i+log₂(n_i+ℓ+c)] ≤ d log₂(n_i+2)
        or
    K(S_{i−1}+c)^b ≤ d log₂(n_i+2).

There is a useful structural obstruction to any candidate failing both sufficient tests. Distinct positive unary names cost at least the encodings of names 1,...,r up to fixed token factors, since every distinct name occurs at least once. Thus n_i≥c₀ r_i² (for an appropriate fixed c₀>0). If actual τ_i exceeds (n_i+2)^d, both upper bounds must exceed d log₂(n_i+2). For large ℓ, uniformly over n_i≥0, the term K log₂(n_i+ℓ+c) is at most (d/2)log₂(n_i+2) (use log(n+ℓ+c)≤log(n+2)+O(log(ℓ+c)) and d=2^ℓ). Consequently

    r_i > (d/(2K)) log₂(n_i+2),
    n_i ≥ c₁ d² (log₂(n_i+2))² ≥ c₂ d² (log₂ d)²,

with fixed positive c₁,c₂ eventually. The other bound forces S_{i−1}+c>(d log₂(n_i+2)/K)^{1/b}; combining n_i≤(S+c)^a also yields S+c≥n_i^{1/a}. Thus a possible failed candidate must have both a genuinely large unary-name count/raw formula and an already large prior full transcript. Any candidate with n below a suitable fixed multiple of d²(log d)² is automatically solved within its own clock by the exhaustive branch, even if its generating PH term is expensive. This uses actual candidate-dependent n, not the coarse uniform 2^d test; no external SAT hypothesis.

For long candidates the fallback criterion can alternatively be written log₂(n_i+2)≥K(S_{i−1}+c)^b/d. But the same polynomial output-length bound gives log n_i=O(log(S_{i−1}+c)). Therefore large raw n cannot in general compensate an arbitrary exponential-in-full-transcript replay: the sufficient fallback inequality itself requires roughly (S+c)^b=O(d log(S+c)) even at the maximal permitted polynomial candidate length. This does not assert runtime lower bounds for PH evaluation, only a limitation of the available upper-bound argument. A proof-specific improvement could show the real expensive computation is much less than this general exponent, or prevent the joint long-transcript/large-variable situation. We have neither such theorem.

One additional data-only corollary: if all earlier actual elapsed replies for a current stage are ≤d^η for a sufficiently small fixed η>0 (depending on k,a,p,b and interpreter constants), finite iteration of output/tally/full-trace polynomial bounds gives S_{i−1}≤d^{O(η)} (the ℓ-sized initial input is absorbed for large ℓ). Choose η small enough that K(S+c)^b<d eventually. Then the fallback branch necessarily fits even the smallest base-2 clock. Thus a genuinely failed Good candidate must be preceded by at least one actual elapsed reply >d^η and satisfy the large raw/variable thresholds above. This is consistent with, and complements, §4's stronger sequence-of-fallback criterion. It is an actual necessary feedback obstacle for this code, not a proof that all candidate lists avoid it. No unrestricted ordinary higher nonproof claimed.
