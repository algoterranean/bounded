# L2629: exact proof-theoretic majorant barrier for PA + true Π1

Target: a separately motivated plausible hypothesis implying a positive PA model for the exact historical conventional stored-clock sentence D (= P=NP in the standard model). Previous L2621 showed that PaidEscape is equivalent to PA + true Π1 + D model existence. This cycle broadens the quantifier class to all genuine pure-arithmetic Σ1 graph certificates and identifies the exact growth behavior that would be needed. This is a characterization/barrier, **not** a new independence claim.

## Exact formulation

Write C(K,B) for the actual L2589 Covers predicate: every code e<K and degree 1≤d<K has a genuine historical marked-input Bad instance z<B, as checked by L2581's total literal arithmetic native machine graph. Standard bound variables here are numerical code/input bounds (not bit-lengths, not probability).

A majorant is a literal arithmetic formula f(B,K) with:
1. an actual Σ1 certificate (one existential arithmetic witness followed by a bounded matrix) in every PA model;
2. totality and uniqueness in every genuine PA model (ModelTotal f, the semantic form of PA-provable totality);
3. correctness only in ordinary standard arithmetic, ∀K,B [f(B,K)→C(K,B)].

The claimed exact equivalence in SigmaMajorant2629:
    Exists M ⊨ PA + Th_Π1(N) + D    iff    no SigmaMajorant exists.
The direction from majorant to obstruction transfers the true pure Π1 sentence that there is no combined Σ1 certificate witnessing f(B,K) and ¬C(K,B). This is possible because the actual C is Δ1 by L2621. Then arbitrary-model totality of f gives C for every K, refuting D by L2589. Conversely, failure of positive-model existence gives ¬PaidEscape by L2621, which supplies a paid total graph with no standard escape, and every paid graph has a Σ1 certificate.

TailMajorant2629 strengthens this to unbounded escapes:
    for every genuine PA-total Σ1 graph f, every numerical N has K≥N and B
    with standard f(B,K) and ¬C(K,B).
Reason: if f covers eventually from N, use the literal arithmetic shifted graph f(B,K+N). This preserves Σ1 certificate, arbitrary-model totality and standard covering correctness thanks to monotonicity in the finite roster bound K. This is stronger than finding an isolated bounded counterexample to a chosen majorant. It does not require exterior P≠NP; in case P≠NP it says actual least finite-window function outruns every PA-provably total Σ1 function infinitely often.

## Interpretation and novelty limitation

This is the proof-theoretic obstruction, not a new ordinary-machine SAT lower bound, and it applies to PA + *all* true Π1, not bare PA. Bare PA may fail to prove the standard covering correctness of a provably total candidate majorant. Under P≠NP an unrestricted uniformly recursive total bound exists by searching for each actual finite-window least witness. The problem is PA-provable totality/standard correctness, not computability in isolation. No new credible independent assumption that guarantees this growth was found; assuming the exact no-majorant condition is equivalent to desired positive model, not an independent route. Any external PA-provably total majorant with correct standard coverage would instead close the strong-theory route negatively.

Historical relation: S. Ben-David and S. Halevi, *On the Independence of P versus NP* (1991 preprint; https://paperzz.com/doc/8704044/on-the-independence-of-p-versus-np), discusses the independence from PA + true universal facts and implications to near-polynomial upper bounds. S. Aaronson, *Is P Versus NP Formally Independent?*, https://scottaaronson.com/papers/indep.pdf, surveys the classical barrier. W. Buchholz and S. Wainer style ordinal recursion classification is surveyed in A. Weiermann et al., *Classifying the provably total functions of PA*, https://cage.ugent.be/~weierman/bsl.pdf. The conceptual no-provably-total-bound criterion is classical; the contribution here is exact native graph/PA model transport, not novelty of the general criterion. This cycle does not import/claim the ordinal characterization or quantify over undeclared recursively presented functions.

## Replay
Replay exact prior chain with replay-prior.sh, then run.sh SigmaMajorant2629 and run.sh TailMajorant2629.

The final theorem `purePi1_positive_iff_least_outruns` specializes this unbounded escape to the actual least-window graph under P≠NP: for each PA-total Σ1 f and for every N there exist K≥N and values B,L with f(B,K), leastWindowD(L,K), and B<L. This uses finite coverage monotonicity in both coordinates and the prior actual least-window totality theorem. It is a precise independence barrier tied to the audited public statement's historical numeric encoding, and no ordinal hierarchy equality is needed for that particular statement.

## Verification status
Prior replay and new kernel checks are underway; only final passing logs establish the new claims.

## External dense circuit-hardness implication (not a Lean circuit compiler)
For the actual raw marked-word SAT language, assume fan-in-two Boolean circuit size at every sufficiently large raw length n is greater than n^(log_2 n). On standard words mark(w) is in [2^n,2^(n+1)), with n=length(w), including malformed encodings. Under standard absence of Bad for e,d<K below B=2^(n+1), the actual deterministic decision machine accepts exactly SAT at every raw n-bit input within (n+2)^d steps and rejects malformed/non-SAT; ActualBad2605.bad_bool_exact and the deterministic terminal-record semantics identify the historical check. A standard tableau-to-circuit simulation for the raw grammar with fixed native table hardwired uses O((n+T)^2 poly(K)) gates for T=(n+2)^d; the state/symbol counts are bounded by the code bit length ≤K. One absolute exponent C absorbs fixed details for n≥max(2,K), giving ≤n^(CK) for K≥2. For K≤1 the roster is vacuous. Choose n=2^(CK+b) where b absorbs fixed onset and small constants. Then n≥max(N,2,K), n^(log n)>n^(CK), so each e,d<K fails on some marked word z<B. This is actual standard C(K,B), not an internal lower-bound proof. The graph B=2^(2^(CK+b)+1) is elementary/PA-provably total by the two actual L2549 power graphs; L2621 provides their Σ1 certificates and closure under composition. Thus dense quasipolynomial raw SAT circuit lower bounds rule out PA+true Π1 positive models, not bare PA positive models. A statement about ordinary standard CNF encoding needs a corresponding dense raw-language lower bound or explicit length-controlled encoding transfer; merely NP⊄P/poly or ETH does not ensure every length is hard. The external tableau-to-circuit size estimate is mathematical, not a verified circuit compiler in this cycle. It is a familiar Ben-David–Halevi-type barrier, not claimed new.

At the 06:53 UTC checkpoint, all historical dependencies through BadGraph2581 and the independent early Σ1 arithmetic checker chain through DeltaClosure2621 were freshly rebuilt, but the remaining dependency replay (first failure and ultraproduct closure) had not completed. The two new declarations files remain prospective unless final passing logs are present. Do not count them as verified or use their prospective source as a completed theorem.
