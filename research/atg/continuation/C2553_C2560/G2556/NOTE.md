# G2556 — exact advice/workspace barrier to canonical hard-pair proof extraction

## Main advance

G2548 reduced actual ordinary PA nonrefutation to canonical sound SAT-finder failures and ruled out uniformly output-polynomial-time hard-pair generators. This cycle proves a stronger **information-plus-workspace obstruction**, which does not assume a running-time promise: any fixed deterministic extractor, even with input-dependent advice and potentially looping bad advice, cannot output a genuine canonical hard pair while its advice and internal computational workspace fit a precise logarithmic budget. It uses actual deterministic finite-configuration counting, a carefully paid exhaustive-advice simulation, and the existing original SAT witness check.

This supplies a concrete target for ATA/compressed-proof mining: if an extraction theorem for PA proofs of ¬D could normalize its hard-pair witness generation to such small paid advice/workspace, it would contradict the canonical hard menu, hence prove bare PA nonrefutation. No such extraction normalization has been established; unrestricted PA-provably total processes may far exceed this resource limit. No extra guard variants, ETH, or claim of an actual PA+D model.

Eight new Lean theorem declarations/prints verify deterministic orbit no-repeat, the finite state bound given its explicit counting interface, and exact weighted advice-space paid inequalities. The ordinary machine configuration count, actual specialization and PA proof-to-search metatheory are external, not kernel arithmetization.

## 1. Exact canonical hard-pair target

Use G2548 ordinary D, actual raw marked historical SAT grammar and repeated-clause padding. U_d on raw F length n, B=n+2, is the fixed monotone-in-degree finder enumerating all legal ordinary search programs numerical code e≤B, each degree 1≤d'≤d, padding t≤B^d; actual pad preserves dense witness, outputs verified against original F. It is sound even on erroneous/looping programs (paid clock). In particular if one admitted ordinary program e≤B succeeds directly on F at degree≤d, U_d succeeds via t=0. The finite semantic admission theorem was checked in LogMenu2548.lean.

A **canonical hard pair** for d is (F,w) with an actual legal raw F, actual dense marked satisfying w, yet U_d(F) fails to output a verified witness. Ordinary PA proves

    ¬D ↔ ∀ d≥1,N ∃ canonical hard pair (F,w) for d with |F|≥N.

Reason: D gives actual ordinary SAT-to-search routine, enters the menu for all sufficiently large input lengths and high enough internal degree. Converse eventual correct retrieval by one internal U_d yields D, using a finite table for shorter inputs and one fixed ordinary polynomial clock for U_d. This exact ordinary arithmetization argument was detailed in G2548; arbitrary-model archived BinaryTDec translation to independent ordinary machine definition remains separate.

Thus if PA proves ¬D, the explicit unbounded search R(d,N) enumerating raw words length≥N and brute witnesses, testing actual U_d paid failure, is PA-provably total. It returns one genuine hard pair. External P≠NP gives external totality, not PA-provable totality. The task is to understand proof extraction resources without assuming the desired nonproof.

Fix N(d)=H(d)=2^(2^d) so every returned F has n≥H(d). This simple PR lower length ensures any ordinary wrapper specializing a fixed interpreter/extractor with binary d has numerical machine code e_d≤2^{poly(log(d+2))}≤n for sufficiently large d. This is standard finite-table specialization (hardwire O(log d) description bits via at most polynomially many states); if an unusual numbering is used, retain the exact code-size hypothesis instead. No self-reference to e_d in the source extractor.

## 2. Actual finite configuration bound

Fix a deterministic transducer R on read-only input (binary d, binary N(d), advice u), finitely many work tapes with fixed alphabet, write-only **append-only output** not readable by the machine and no output-position test except via its counted internal storage. It may fail or run forever on some advice. Workspace s means total visited work cells (or sum of bounded tape radii; either yields constant-factor count); include actual finite control, work contents, heads, and read-only input heads in internal configuration. Do not omit any register affecting continuation.

**No-repeat lemma.** If this deterministic run halts for first time after T steps, its T+1 internal configurations through halt are distinct. Output content/position does not affect transition under the stated model, so it is correctly omitted. If configuration at i recurs at j>i, then after T−j further steps the configurations still agree; one halts at T and the other halts at i+T−j<T, contradiction. Lean orbit_add, no_repeat_before_first_halt, first_halt_config_bound check the exact orbit proof with explicit finite counting interface; no well-order axiom for arbitrary external sets.

For m read-only input length and workspace cap s, number of possible internal configurations is ≤

    C0 (m+2)^C0 2^{C0(s+1)}

for a fixed standard C0 depending on R, tape alphabet and finite control. Indeed each work head lies within a window of radius s around its initial position, work content choices ≤constant^(O(s)); finite tape/head/radius factors polynomial in s absorbed into exponential. Read-only heads have m+O(1) possibilities each. This upper bound is effective: simulate each advice up to this many internal steps (plus a harmless constant) while enforcing the cap, discarding nonhalting runs. Every genuinely halting run within cap is reached by no-repeat. A fixed ordinary physical simulator with bounded-work enforcement, clock counter, input preparation and output checking has fixed polynomial overhead in cap, input and step count, so increases C0 to another fixed C1. Output may be streamed into wrapper buffer; if formula/witness fields exceed the target legal length bound, discard that attempt. On valid target output F length n, dense witness length≤n+marker, total bytes polynomial n. The wrapper itself has no required small workspace, only paid polynomial-time bound. If the R machine can read its own output or access hidden uncounted storage, the count must include that storage; the theorem does not apply to such omitted resources.

For R without advice, input length m is ≤poly(n) since N(d)≤n and d≤n (indeed binary N(d) length 2^d+1). Consequently its halting time T≤B^K 2^{Cs} for fixed constants C,K (absorb 2^C etc), B=n+2. G2548 actual short-program admission lower bound on any cofinal hard-pair extractor time T>B^{Ω(d)} now implies

    s = Ω(d log₂ B)

along the prescribed N(d) outputs, for all sufficiently large d. But the stronger theorem below handles arbitrary variable advice and no totality promise.

## 3. Exact weighted advice/workspace barrier

**Theorem (ordinary paid resources).** For every fixed extractor R as above there are fixed standard constants C,K and d0 such that for d≥d0, if some finite advice u (length ℓ) makes R(d,H(d),u) halt within workspace s and output a genuine canonical hard pair (F,w) length n≥H(d), then

    ℓ + C s > (d-K) floor(log₂(n+2)).

We are free to increase C,K,d0 to cover actual fixed simulation/serialization overhead. This is a necessary lower bound for any such *successful extraction*; no uniform output length limit or truth/success promise for other advice.

Proof by contradiction on a candidate hard pair satisfying the opposite budget. Let B=n+2 and L=(d-K) floor(log₂ B) (d≥K). Construct the ordinary wrapper e_d specialized to d and the fixed R. On input actual F of length n, compute B,L and N(d), enumerate advice lengths ℓ'=0,...,L. For each length enumerate every binary advice u' of that length, enforce workspace cap s' = floor((L−ℓ')/C), and simulate R(d,H(d),u') up to the explicit internal configuration count from §2. Truncate/discard outputs of unrepresentable length; if a run outputs the matching F and an independently verified original marked assignment, return that witness. Other advice may loop, fail, or lie; safe caps ensure finite run, checker ensures no false witness. The particular claimed advice u has ℓ≤L and s≤floor((L−ℓ)/C), so its halting output is reached and succeeds (or another matching valid witness does first).

Actual paid accounting for an advice layer ℓ': input length m≤poly(n) for each advice because ℓ'≤L≤d·log B≤poly(n) since d≤n. Computation of H(d) in binary, enumeration of indices, output comparisons, dense verifier, fixed universal simulation and caps have fixed polynomial physical overhead. Choose C to absorb the exponent from finite config counting and fixed polynomial simulation overhead; per candidate cost ≤B^{K0}2^{C(s'+1)}. All 2^{ℓ'} candidates cost at most B^{K1}2^{ℓ'+Cs'}≤B^{K1}2^L. Number of layers L+1≤poly(n), absorb into fixed B^K. Since 2^{floor(log₂ B)}≤B,

    B^K 2^L ≤ B^K B^{d-K} = B^d.

The Lean weighted_layer, log_budget and weighted_paid check exact integral budget inequalities, with the actual physical constant-overhead count explained externally. e_d code≤n+2 for d large by N(d) choice. On this F, e_d appears in U_d menu at t=0, degree d. It returns a valid witness. That contradicts canonical hard-pair condition. The theorem follows.

This is a genuine information/workspace tradeoff: even advice tailored to one output cannot make a fixed small-workspace extractor produce a hard witnessed formula below the weighted threshold. It goes beyond the previous output-polynomial-time condition by safely bounding arbitrary looping advice with configuration counting. It is **not** a universal lower bound on solving SAT, not a claim on arbitrary proof sources, and not a rank/geometry theorem by itself. For pure deterministic extraction ℓ=0 it enforces linear-in-d logarithmic output workspace. One must not misread this as excluding every polylogarithmic-space algorithm: (log n)^2 can vastly exceed d log n since n≥H(d), so only the actual budget is excluded.

## 4. Consequence for PA proof mining and ATG witness compression

Suppose a hypothetical PA proof of actual ¬D is converted into fixed extractor R generating hard pairs for every d,N (the sequential search is PA-provably total under that proof). If a further source-specific normalization produced those outputs at N(d), with auxiliary advice and work tape jointly o(d log n) (or below exact weighted bound), §3 would contradict it. Equivalently, any correct hard-pair extraction normalized to this class cannot be the result of a proof of ¬D. This gives an exact **sufficient proof-sensitive target** for bare PA nonrefutation: a theorem forcing all PA refutations of D into this resource class would be ruled out. The condition concerns actual original witnessed SAT outputs and code/clock admission, not abstract proof guard or equivalent extensional language.

This may interface with ATA if a geometric representation of a particular proof source provides a streaming extraction of the exact hard formula/witness, with actual paid advice and workspace (including decoder's own storage). Rank compression or short symbolic descriptors alone do not prove the workspace/advice budget. Actual historical finite fields/tensors may represent many coordinates implicitly; a valid compressed decoder must enforce the finite storage and paid step accounting above without using uncounted oracle access.

We cannot claim ordinary proof witnessing automatically has such a bound. PA-provably total processes can use arbitrarily large spaces and time compared with output. As elementary countercalibration to any *blanket* logarithmic-workspace witness normalization, choose an explicit deterministic language in a larger space class than logspace via deterministic space hierarchy, with a bounded-space algorithm capped by finite configuration count and hence PR totality provable in PA. Its Boolean answer relation is PR (not necessarily polynomial-time decidable unless full computation trace included) and PA proves totality of the unique bit; a general logspace answer-extraction normalization for all PA-provably total PR relations would collapse that known deterministic space separation. This observation does not rule out a tailored normalization for the canonical failure predicate, and no general proof-theoretic result is inferred. Classical bounded-arithmetic Student–Teacher witnessing only applies to its specified bounded formulas, not arbitrary PA Π2 witnesses.

No standard complexity premise known to give such a normalization or the required full weak local consistency has been found. Do not treat the space barrier as ordinary PA nonproof of ¬D. Standard P≠NP makes canonical hard-pair generators exist and forces them to violate some budget, not contradiction. Stronger cryptographic hardness constraints and true-Π1 models remain as G2524/G2548; bare PA needs a genuinely new proof-sensitive route.

## 5. Verification

- SpaceBarrier2556.lean: 8 declarations/8 printed axiom reports; orbit_add axiom-free, others only standard propext/Quot.sound. No custom axioms/sorryAx. Explicit counting interface for finite states not claimed a native machine formalization.
- Controls test concrete finite deterministic transition graphs with first halt and distinct trace, exact integral weighted advice/space budget, and abstract paid output-relative cost scale. No actual PA proof extraction or giant SAT instance simulation claimed.
- Prior Ben-David–Halevi PA approximation-rate and G2548 canonical menu are background. This finite config-cost argument uses classical machine counting and direct menu admission, not a novelty claim for general deterministic time/space relationships. Actual PA object-machine metaphysics and archived-to-independent checker equivalence remain separate (L2557 ongoing). No commit/push.
