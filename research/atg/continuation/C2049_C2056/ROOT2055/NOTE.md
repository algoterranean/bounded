# ROOT2055 — Rate-sensitive hardness calibration for unrestricted two-round PV proof-source exclusion

## Result and scope

The exponential-in-length SAT-oracle circuit hardness premise in ROOT2047 is stronger than necessary. Fix any integer k≥2. Suppose that some ordinary deterministic f∈E has worst-case paid SAT-oracle circuit complexity at least

    2^{g(m)},   g(m)=2^{(log₂ m)^{1/k}},

at all sufficiently large input lengths m (rounding immaterial). Then ROOT2047's conclusion still holds: no unrestricted one- or two-round original native KPT refuter wins. Under standard P≠NP this excludes any ordinary PV₁ proof of the original negation D with at most two KPT rounds, but does NOT exclude proofs of arbitrary finite round count or establish full independence. In fact P≠NP itself is not needed for the KPT nonwinning conclusion. The extra conjecture is quantitatively much weaker than the earlier exponential SAT-gate hardness, since g(m)=o(m^ε) for every ε>0; it is still a strong unproved lower bound and is not claimed to be a community consensus or a consequence of P≠NP.

A general finite-stage schedule lemma also transfers this weaker hardness to the controlled early-witness-observation and public-phase theorems when their independent structural guards hold. The key is not to use polynomial base-length scales m_i=n^{α_i}. Instead there exist sufficiently separated subpolynomial-in-degree base lengths, but the first hard sign still defeats every fixed polynomial in the public code length.

## 1. Rate-sensitive coding and amplification

More generally write H(m)=2^{g(m)} with log m=o(g(m)) and g(m)≤m eventually. Assume f∈E needs paid SAT-oracle circuit size ≥H(m). Re-run ROOT2047 §8 with these rates rather than its original exponential threshold:

* Use the same GF(2^q), 4m≤2^q<8m, and polynomial-time arithmetic. The exact ordinary multilinear extension of f is still deterministically computed in 2^{O(m)} time. A field-valued circuit of constant average error <1/16 and size S gives worst-case f circuits of size poly(m)S by the same 3m+1-point unique Reed–Solomon reconstruction, O(m) independent directions and fixed nonuniform list (union bound over 2^m inputs). For S≤2^{g(m)/2}, the overhead is <H(m) eventually because log m=o(g(m)).
* The same index-to-bit encoding loses only the factor 2^ceil(log₂ q)=O(log m) in error and poly(m) circuit overhead. The bit predictor has error ≥δ_m=1/(32q) at size ≥2^{g(m)/3}, say. Constants chosen strictly inside the old size threshold.
* Apply the standard hard-core distribution lemma to this bit family, circuit class closed under majority, restriction and complement (paid SAT-oracle gateways remain the same). Choose target agreement advantage 2^{-c g(m)} with c>0 sufficiently small relative to the fixed polynomial loss in reciprocal advantage and δ_m. The residual size is ≥2^{c g(m)} eventually, because the entire polynomial factor in m or 1/δ_m contributes only O(log m) to log size. Core density Ω(1/log m).
* XOR O(m log m) independent blocks just as ROOT2047. The probability that all blocks miss their hard cores is exp(−Ω(m)), at most exp(−Ω(g(m))). Conditioning on the first core and restricting all others gives the same advantage bound plus this miss probability. No hard-core membership is computed by the ordinary evaluator; the uniform sign evaluates actual parity of all blocks. Its seed bitlength is poly(m), runtime 2^{O(m)} independent of k or the hardness rate. After shrinking constants one obtains a sign family h_m with advantage η(m)≤2^{-c' g(m)} against paid size 2^{c' g(m)} circuits. (All constants fixed.)

This uses the classical hard-core theorem exactly as ROOT2047; it does not assert that SAT-oracle hardness follows from a circuit lower bound *without* oracle gates. The previous explicit field reconstruction proof is retained; only its size slack changes.

## 2. General schedule criterion and unrestricted two-round transfer

Let a fixed finite number r of delays use base lengths m_0<...<m_{r−1}, with d the ordinary unary native degree. It suffices to have, along one sequence of d→∞,

    log d=o(g(m_0)),
    for 1≤i<r: m_{i−1}=o(g(m_i)),
    m_{r−1}=o(d).

All m_i→∞, polynomial-length actual seeds fit ordinary polynomial-in-d code. Since g(m)≤m, m_0 dominates log d. Thus actual replay of any fixed finite number of earlier stages, with fixed FP overhead in the complete packed records and genuine externally generated SAT witnesses, costs 2^{O(m_{i−1})}+poly(d)=2^{o(g(m_i))}. At the first challenge the polynomial d cost is 2^{o(g(m_0))}. Every native h evaluation with ordinary poly(input length,d,2^{O(m_i)}) overhead fits the genuine (|F|+2)^d clock eventually. No h at later scales is computed in earlier records.

In particular, r=2 reproduces literally the original ROOT2047 construction. Choose actual public seeds at both rates, solver computes its self-specialized first key F₁(e,u); legal matching raw gets h_{m_0}, all other legal raws get h_{m_1}. Its physical first history includes the first h only. The external first predictor computes actual SAT truth with paid oracle query, costs poly(d). The external second predictor fixes first seed and computes full genuine first history and complete canonical YES witness by paid SAT queries, computes actual arbitrary W₂, and predicts ambient truth on good-prefix fresh-legal mask, a random fallback constant elsewhere. Its total cost 2^{O(m_0)}+poly(d) is o-exponential in g(m_1), so complement hardness supplies the same survival

    p₂≥1/4−η(m_0)/2−η(m_1)>0.

Both responses use real native Q with chosen actual truthful signs and exact full fields. This is unrestricted ordinary two-round nonwinning, not a reduct theorem. No new object compiler or KPT extraction is claimed.

For general r, this schedule applies wherever previous source-specific replay is actually established: public key colors in R2049/L2054, or a fixed number of hypothetically branched nodes per early round and bounded observations as ROOT2047 §§3–4. It cannot by itself manufacture source ranking, earlier witness retrieval, or stale-branch correctness. For exponentially many finite Boolean transcripts, the survival proof requires the total number J of independently enforced signs satisfy J=o(g(m_0)); the earlier polynomial d^β budget no longer follows from this smaller rate. This precise limitation prevents silently extending all quantitative versions of ROOT2047.

## 3. Explicit subpower hardness-rate schedule

Fix k≥2, and let integer b→∞. For a fixed r≥1, set

    L_i = b^{k(2k)^i},  m_i = 2^{L_i}  (0≤i≤r),
    d = m_r,
    g(m) = 2^{(log₂ m)^{1/k}}.

These integers are exact at the indicated m_i, since L_i is a perfect k-th power.

First g(m_0)=2^b and log₂ d = b^{k(2k)^r}. The latter is a fixed polynomial in b, so log d/g(m_0)→0. For 1≤i<r,

    log₂ g(m_i) = b^{(2k)^i},
    log₂ m_{i−1} = b^{k(2k)^{i−1}}.

The former exponent of b equals twice the latter. Hence log₂ g(m_i)=(log₂ m_{i−1})²; equivalently g(m_i)/m_{i−1}=2^{L_{i−1}²−L_{i−1}}→∞. Finally L_r = L_{r−1}^{2k}, so d/m_{r−1}=2^{L_r−L_{r−1}}→∞. This verifies each exact delayed-scale criterion, with enormous but genuine rate separation and public payload polynomial in d. For each fixed source r and b the degree and seeds are standard finite actual values; no need for feasible simulation of an arbitrary internal exponent.

Any fixed real θ>0 in the weaker hardness-rate premise g(m)=2^{(log₂ m)^θ} suffices by choosing integer k≥2 with 1/k≤θ. This exponent falls below every fixed positive power of m. For comparison, g(m)=(log m)^C with fixed C does not meet this two-stage rate criterion: m_1<d and g(m_1)≤(log d)^C, forcing m_0=o((log d)^C), hence g(m_0)=O((log log d)^C), contradicting log d=o(g(m_0)). This is only a barrier to the particular staged construction, not a general lower bound on independence results.

## 4. Sparse hard lengths and explicit limitations

The proof works on any unbounded sequence of d and corresponding m_i for which the required f-hardness bounds hold at ALL selected lengths and the schedule inequalities hold. It does not require an eventual worst-case lower bound if such compatible tuples exist. Mere infinitely-often hardness with arbitrarily large gaps does not guarantee a compatible tuple. The same h family and original code can be used; only existence of one actual choice is needed to defeat any fixed W. No claim that ordinary P≠NP guarantees compatible hard lengths.

This is a refinement of a conditional ordinary proof-source lower bound, not full PV₁ independence. The main remaining obstacle continues to be eliminating arbitrary intermediate full-witness dependence or finding a genuinely different model. Prioritize that obstacle over further tuning the rate alone.

## 5. Verification boundary

Lean checks the exact discrete exponent identities and monotonicity used in the schedule, plus the finite survival inequality. Python checks the same exponent hierarchy without materializing astronomical d, confirms the pairwise scale identities over finite k,r,b, and tests recurrence budgets. Classical asymptotic exponential dominance, circuit coding/hard-core theory, literal native self-compiler and full KPT transfer remain paper-level (as in ROOT2047). No push.
