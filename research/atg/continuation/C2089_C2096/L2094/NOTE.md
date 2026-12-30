# L2094 — Exploit the actual input-dependent clock: exclusion of linear-log-width first challenges in unrestricted three rounds

## Main result

Fix an ordinary three-round KPT source W for the original literal native D. Assume the usual exponential-rate version of ROOT2087's worst-case single-valued nondeterministic circuit hardness in E (SV complexity ≥2^{γm} eventually for a fixed γ>0). The Shaltiel–Umans transformation then supplies actual deterministic uniform signs h of seed length O(m), actual evaluation time 2^{O(m)}, and average-hardness against NP and coNP circuits of size ≥2^{c m}, agreement advantage η≤2^{−c m}, for some c>0.

There is a different literal degree-d candidate family, with public independent hard seeds at two rates m2,m3, and a fixed positive dyadic δ (depending on W and hardness/compilation constants), such that if W wins universally then

    Pr[W1 produces a legal first raw with assignment width > δ d floor(log₂ d)]
        ≥ 1 − O(η2+η3)

as d→∞. In particular a W whose first raw width is always o(d log d) on this family cannot win, regardless of later challenge widths, repeated keys, or access to all actual previous physical histories and genuine separate witnesses.

Unlike ROOT2087/R2057's early G branch, this does not require first recovery to be cheaper than a first hard sign. There is **no first hard sign**. A genuinely solved first query can be expensive, and the actual input-dependent degree clock pays that expense on large raws. Two later hardness phases then eliminate every eligible first-query seed up to negligible mass. A candidate whose first raw is too wide is deliberately left unresolved, so this is not general three-round exclusion.

## 1. Literal budget and code family

Use actual marked CNF raws of the original native interface. The historical parser uses unary variable labels, so its admissible assignment width is at most raw bitlength (C1201/native_wrapper1130.py; C1505_C1512/A1510/closure2sat.py exact parse/width/Val). Enumeration of all such marked width-k assignments plus validation costs 2^{O(k)}poly(raw length). This is not an assumption of compressed binary variable-index parsing.

Let d=|u| and B_d=d floor(log₂ d). Call a legal raw **short** if length ≤floor(sqrt d). The actual inclusive physical clock is (|F|+2)^d. Any short legal raw can be solved exactly by ordinary enumeration at 2^{O(sqrt d)}poly(d) cost, including literal code size, and ordinary malformed/guard cases have their existing canonical behavior.

On any longer legal raw there is enough physical clock for a fixed constant fraction of B_d in its base-two time exponent:

    log₂[(|F|+2)^d] ≥ (d/2)log₂ d.

For a fixed source W and fixed compiled code, all actual historical self-specialization, deterministic universal interpretation on explicit code, exact physical history recording, separate field packing, and W1/W2/W3 evaluation overheads are fixed-polynomial in the relevant paid bytes and times (original ROOT2047/ROOT2079 paper-level native interface, not newly mechanized here). Each actual native solver branch does at most a fixed number of such nested operations. Thus we can choose constants K1,K2,K3 bounding first computation/replay and masks, second computation/replay and masks, and final branch computation respectively; e.g. upper bounds of form 2^{K_i times relevant rate}poly(d,|F|). The exact K_i can depend on W, uniform h evaluation, parser, and fixed native implementation. Fix three positive dyadic constants δ1,δ2,δ3 so small and well-separated that

    K3 δ3 < 1/8,
    K2 δ2 < c δ3/4,
    K1 δ1 < c δ2/4,

and δ1<δ2<δ3. Enlarge constants to cover any fixed actual W replay nesting and code synthesis/circuit overhead before selecting deltas. Set L= floor(δ1 B_d), m2=floor(δ2 B_d), m3=floor(δ3 B_d). Floor errors and poly(d) costs have asymptotically negligible exponent, and sqrt d=o(B_d). All code lengths polynomial d including both seed fields.

For long raws of any length, even larger than the polynomial-in-d lengths queried by W, runtime can be bounded by fixed polynomial in |F|+2,d times 2^{K3 m3}, because a fixed number of source terms on canonical reconstructed prior packets have only the stated paid d/history costs; for arbitrary host F only ordinary parsing/comparison and final output are needed. For d≫that fixed polynomial exponent, (|F|+2)^{d/2} pays host polynomial overhead and 2^{K3 m3}poly(d)<(|F|+2)^{d/2}. Short inputs skip all expensive replay. Thus every legal host input meets its actual original clock, not just proof-challenged raws. For small d not meeting inequalities use arbitrary ordinary legal default; proof uses sufficiently large exterior d.

Define E(e,u) by actual W1(e,u)=(F1,w1): E holds if F1 is guard/malformed, short, or legal with assignment width≤L. This test is ordinary deterministic poly in public explicit code and u, even when it fails. On E choose canonical first separate witness if SAT by exhaustive width search (lex first), otherwise missing, and use actual native true sign. Importantly the machine doesn't need to physically print the satisfying assignment; original Q accepts the genuine separate witness. For each literal candidate, all code and seeds are public, including h2/h3 seed bytes, and W1 may inspect them.

Actual ordinary deterministic self-specialized e:

1. On any guard, use original guard behavior. On short legal raw F, exhaustively solve F and halt with genuine correct sign, without running W1 or any hard sign. Thus smallest host input runtimes are harmless.
2. On long legal raw compute W1(e,u). If F=F1, return true sign by exhaustive search when E; if not E, return ordinary arbitrary fixed NO (outside claimed success event). This branch never replays another input of e.
3. On other long legal raws, if E holds, replay the actual first computation on F1 under this very e (nonrecursive branch 1 or 2), including full literal physical terminal history. Independently reconstruct the deterministic chosen separate witness when SAT by the same bounded exhaustive search, build actual Q1 with W1's submitted challenge and canonical field. For a guard use original actual canonical reply. Since actual first sign is correct, Q1 passes. Compute W2(e,u,z1)=(F2,w2). If F=F2, emit h2. In all cases where not matched, emit h3. If E fails, simply emit h3 on other long raws without prior replay.

Short/guard or F1 repeat F2 bypasses h2; every other legal long F2 gets h2. On E every new long third raw distinct from F1,F2 gets h3. This is one actual literal code family, not a hypothetical re-signing of an existing history or changed-code identification, with no W3 replay in e and no SAT oracle. Actual e is physically total under the claimed asymptotic clock. Both delayed signs are computationally hidden only in the hardness sense, not secret seeds.

## 2. First eligibility mass before h2

For each fixed s3, vary s2. The actual first canonical passing packet, E, and W2 on E are deterministically computed below the paid h2 hardness threshold: first physical chronology width enumeration costs 2^{K1 L+o(B_d)}, first source/packing/replay polynomial growth already absorbed in K1. This is below 2^{c m2}. No h2 or h3 evaluation occurs in those steps, although their actual seed bytes may be used by W1 and W2. Outside E define W2 data by a harmless dummy for the test.

Let A be E and a fresh long legal second raw (not F1). Let B=A and SAT(F2). A ordinary FP in paid expanded context and B an ordinary NP predicate formed by one existential guessed marked width-correct assignment to the actual produced raw. Its explicit width and all verification/query construction sizes are bounded by 2^{K1 L+o(B_d)}, using fixed-polynomial actual W2 syntax and genuine first record. Both predicates and their complements are covered by ROOT2087 correlation. Write Δ(X)=Pr(X∧h2=1)−Pr(X)/2. Then |Δ(A)|,|Δ(B)|≤η2. The fresh correct eligible mass is exactly

    Pr(B∧h2=1) + Pr((A minus B)∧h2=0)
        = Pr(A)/2 + 2Δ(B) − Δ(A)
        ≥ Pr(A)/2 −3η2.

The other E seeds are short/guard/repeat F2, always correct. On them the actual physical second core is readily available, including canonical actual replay for F1 and explicit short search. Averaging over s3, let T be all E seeds with second correct true sign (or guard). Then

    Pr(T) ≥ Pr(E)/2 − 3η2.

For any T seed there exist actual passing first and second packets, using canonical first witness, independent genuine second witness if needed, and actual full histories. Correct true NO means W2's submitted challenge invalid without extra assumptions.

## 3. Final existential physical-feasibility test

For each fixed s2 vary s3. For b∈{0,1}, construct NP predicate P_b:
- require E, compute actual first canonical packet, compute actual W2;
- compute actual physical second core, which can only use first replay, short enumeration, or h2. Never h3 on this queried F2. If second YES guess a valid separate assignment, if NO require W2 submitted challenge invalid (the actual local Q condition, not an unverifiable global UNSAT judgment), and verify actual second Q;
- compute W3(e,u,z1,z2) from actual full packet bytes. For guard/short/F1 repeat/F2 repeat, use old exact legal local behavior or determined physical sign; for fresh long F3 use proposed sign b. On YES require a guessed genuine marked witness; on NO require submitted challenge invalid. Guard old convention. All local checks can be performed without actually evaluating h3, because native clock/branch semantics ensure the genuine final physical chronology exists for the actual bit. No third physical packet is guessed unphysically.

The actual W3 output and guessed assignment lengths and lower physical reconstruction size are ≤2^{K2 m2+o(B_d)} and fit h3 hardness circuit threshold 2^{c m3}, by coefficient choice and fixed-polynomial explicit source verification. Any P_b certificate when actual h3=b gives a genuine all-passing three-round dialogue, supplying the actual real third chronology (not needed inside the NP predicate). A universal winner implies P_b⊂{h3≠b}. As in ROOT2087, accuracy on P_b plus fair default, or its complement, forces Pr(P_b)≤2η3, hence union ≤4η3. This holds for every fixed s2 and after averaging.

Every T seed belongs to P0∪P1: use any genuine second witness, if needed; for third key whose sign already known this sign is ambient correct on repeat/short/guard, and a fresh long raw has at least one feasible proposed sign (its true ambient SAT truth). Thus Pr(T)≤4η3 and

    Pr(E) ≤ 6η2 + 8η3.

For sufficiently large d, L>sqrt d, so any legal short raw already has width≤L. All E complements are legal long raws of width>L. Rounding gives width>δ1 B_d exactly since integer width>floor(δ1 B_d).

## 4. Boundary, relevance, and verification

This is a source-dependent asymptotic first-width floor of order d log d on a new literal family, using the original input-length-dependent physical clock. It applies to unrestricted subsequent terms and genuine full histories. In particular it rules out first challenge strategies whose first *actual width* is O(d) or d·o(log d), even if their later queries/output/history sizes have much larger polynomial degrees. A circuit bound on first-source output length of order d is sufficient but not necessary; unary labels can make raw length far larger than width.

It does not exclude arbitrary ordinary polynomial-time W1 whose width can be d^k, k>1, or which produces a larger width on the modified code. This rate schedule uses exponential SV hardness, the stronger standard rate case of ROOT2087; its weaker subpower-log rate does not give constant-coefficient budget separation. No assertion that exponential SV hardness follows from P≠NP or PH noncollapse, no consensus claim. This establishes an interaction-architecture obstruction for conventional D, not independence or a new model of D. It may be combined with a future actual source normalization giving low first assignment width, but no such normalization proved. No separate witness retrieval assumption and no carrier.

Lean checks eligibility logic, local feasibility, correlation arithmetic, and rate-coefficient inequality (7 declarations). Python exact finite diagnostic covers 45 rate schedules, 1,820 correlation mask tables, and 600 actual historical marked first-query controls with 278 eligible, 321 correct-second cases, 1,112 final existential masks and 1,647 genuine marked-witness/local-passing toy dialogues. Record IDs/history contexts are synthetic; no full new physical native compiler or hardness proof in these controls. No push/commit.
