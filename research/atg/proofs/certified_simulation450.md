# PI-199 · A proof-system simulation characterization of the original endpoint

Cycle 450. Dependencies [L72](../results/L/cycle72.md), [L92](../results/L/cycle92.md), [PI-32](transfer.md), [L436](../results/L/cycle436.md), [E437](../results/E/cycle437.md), [PI-195](hardness_randomness418.md), [L428](../results/L/cycle428.md). No altered verifier, input syntax, seed menu or consistency trap. This is a proof-specific exact characterization and a conditional limitation of the previous **external** uniform-printer strategy. It does not establish original PV₁ nonproof or an EF lower bound.

## 1. Explicit proof obligations for an arbitrary candidate

Fix any unary PV witness function r in the existing exact marked native language. It returns a candidate W_run witness, including actual native Q-clock verification data as required in the selected Z32 proof convention. Use the same invalid-table default. For an input budget m, construct a polynomial-size circuit with a free padded m-bit marked-code field e representing every code of length ≤m, evaluate the actual fixed function r on its decoded e, and compute the unchanged genuine native failure check W_run(e,r(e)). This uses the particular PV definitions of r, with fixed polynomial clock and actual computation relation as in L72/L92, not an arbitrary circuit that happens to agree on standard inputs. All field and gate positions have fixed polynomial bounds for this r, including malformed/default cases, no unbounded execution.

Let F_(r,m) be the explicit ordinary Tseitin CNF asserting that this correctly evaluated test fails, and C_(r,m)=¬F_(r,m), with a fixed propositional negation convention. Uniform generation of these formulas on unary m is an FP operation for each fixed r. Every supplied e whose actual r output fails yields an explicit satisfying assignment to F_(r,m) by charging the actual evaluation gate values, and every satisfying assignment projects to such a failure. These are the usual functional circuit/value-row projection identities; they are verified in the stated PV framework by the fixed PV term and native W compiler. Thus

    ∀e W_run(e,r(e)) in the standard model   iff   every C_(r,m) is a tautology.

Unlike the two growing universal families, m is an ordinary direct evaluation budget. This is an arbitrary candidate, not necessarily already correct, and no restriction on the output's challenge language.

For a fixed conventional EF proof checker let

    Printer(r) : there exists fixed PV term p(1^m) with
              PV₁ ⊢ ∀ unary m  Prf_EF(p(1^m), C_(r,m)).

The existing verified bounded-valuation proof-soundness principle is all that is needed: on a supplied EF proof of ¬F and a supplied satisfying valuation of F, evaluate all extension definitions and proof lines in their checked order to derive contradiction. This is not unbounded internal reflection for PA or PV₁.

Then the exact proof-specific equivalence is

    PV₁ ⊢ ∀e W_run(e,r(e))     iff     Printer(r).                (1)

Forward: a proof of the particular open correctness assertion yields the uniform polynomial-size propositional translation for every m, with the fixed proof-dependent EF proof printer and the literal Tseitin projections, as in L72/L89/L92. With the verified writer version, PV₁ proves that its output has the correct checked EF proof syntax; equivalently compose a fixed guarded derivation writer under the always-established correctness condition. This is not a claim that an arbitrary true open theorem has a feasible EF proof.

Reverse: assume the certified printer. Given arbitrary e, choose actual m≥|e| (for instance m=|e|+2); all needed data are polynomial in |e|. If r(e) failed, construct the actual checked gate valuation of F_(r,m) witnessing that failure. Apply the printer's verified EF proof and the bounded proof-check soundness on that *supplied* valuation. Contradiction. Thus PV₁ proves r correct. No selection of an enormous quasi-polynomial parameter is needed in this fixed-r argument.

## 2. A genuine Cook–Reckhow system associated to a candidate

Define a fixed polynomial-time propositional proof function S_r. Its proof strings are tagged in one of two ways:

* tag 0: an ordinary syntactically checked EF proof; return its final formula (or a fixed tautology on malformed data);
* tag 1: a canonical unary m; return the actual formula C_(r,m) generated above.

Use a fixed tautology and its fixed EF proof on all malformed cases. The unary tag charges the generation of the polynomially sized C_(r,m); no exponentially large formula is encoded by a short numerical width. If r is a true universal selector, S_r is sound and complete for propositional tautologies: tag 0 contains EF and every tag 1 formula is standardly a tautology. If r is not true, it need not be sound. We do not assume PV₁ knows that S_r is a sound system.

Define precisely a **PV₁-certified p-simulation by EF** to be a fixed PV computation s on S_r proof records with a bare-PV₁ proof of the syntactic open assertion

    ∀u  Prf_EF(s(u), S_r(u)).

This is stronger than an externally true polynomial-time proof transformer. It is a verification of output proof syntax on every supplied record, not a global truth/reflection predicate for the base theory. Both proof-output functions and the tag parsers are the actual specified deterministic functions. The relation also makes sense when no proof of r correctness is available.

For every fixed r we have the exact equivalence

    PV₁ ⊢ Correct(r)
      iff there is a PV₁-certified p-simulation of S_r by EF.     (2)

If such a simulation exists, use it on tag 1 with unary m to obtain Printer(r), hence (1). Conversely from bare correctness proof get Printer(r) by (1); construct the translator by returning the already checked EF proof on tag 0, invoking p(1^m) on tag 1, otherwise using fixed tautology proof. All proof-check/case equations hold by the stated syntactic guards in PV₁. The translator is one fixed FP function; no arbitrary proof search, substitution principle or global EF reflection.

If one prefers EF augmented by C_(r,m) as allowed proof axioms, compose the same printer at each such actual axiom occurrence, renaming extension variables fresh and relinking line indices. Polynomial total proof length follows from the sent unary m and sum of occurrence lengths, not proof-size reflection. The two-tag system already proves the exact equivalence and avoids that optional compilation.

By fixed witnessing L72, this yields a proof-specific characterization of the original unrestricted endpoint:

    PV₁ ⊢ L₂
      iff some PV candidate r has a PV₁-certified p-simulation S_r → EF.    (3)

The quantifier is over actual algorithm definitions, not arbitrary semantic circuit families; every arbitrary prospective original selector is allowed. Hence a proof-specific obstruction to all such certified simulations would suffice for the original nonproof, even if one or many standard true r exist. This does not claim a syntactic complexity restriction on every simulating function or a new impossibility theorem for them.

## 3. Standard p-optimality barrier to an external EF-printer nonexistence strategy

Separate (3) from ordinary semantic proof-system simulation. Define the external p-optimality hypothesis for EF to mean: every Cook–Reckhow sound complete propositional proof system P has some deterministic polynomial-time translator sending a P proof to an actual EF proof of the same formula. Ordinary optimality, which asks only for polynomial bounds on proof lengths without efficient translation, is a weaker distinct premise. No such optimality is asserted as established.

Suppose an ordinary true FP native selector exists, as conditionally in PI-195 under explicit cryptographic assumptions, and choose its fixed PV implementation r. S_r is then an ordinary sound complete system. If EF is externally p-optimal, S_r has an external FP translator. On the proofs consisting just of tag 1 with m unary, this gives an external uniform polynomial-time EF printer for every C_(r,m). It need not be a PV₁-certified printer. In the weaker external-optimality case the C_(r,m) have polynomial-size EF proofs without a promised efficient printer. Therefore one cannot in general exclude true native refuters merely by asserting that every true candidate's correctness family lacks short EF proofs or an external printer while also maintaining these respective external optimality hypotheses.

The same argument applies directly to L436/E437's proof-independent growing families. Suppose the true ordinary selector exists, so ¬T_N and D_N are standard tautologies for all N≥some fixed N₀. Define a sound complete propositional proof system S_T (or S_D) with tag 0 ordinary EF and tag 1 the actual fixed family literal at a supplied unary N≥N₀, otherwise the fixed tautology. Uniform family generation is polynomial in N, exactly as L436/E437. Thus external EF p-optimality yields an eventual uniform polynomial-time EF proof printer for these explicit families, and external optimality gives an eventual polynomial-size EF bound. Consequently:

* Under the actual FP-refuter existence premise (for example PI-195) and external EF p-optimality, the **external no-uniform-printer sufficient condition** of L436/E437 does not hold.
* Under the actual FP-refuter existence premise (and merely external EF optimality), the **superpolynomial EF proof-length sufficient condition** on those families does not hold.
* Neither implication establishes bare PV₁ provability. In particular the printer/simulation supplied by the external proof-system property may not be provable correct in PV₁. L428 provides concrete candidate-level reasons not to identify standard behavior with provability.

This is an exact conditional scope barrier, not an actual proof that EF is p-optimal or that its proof-length lower bounds fail. It explains why the logically weaker goal of bare-PV₁ unprovability might persist in standard worlds where the convenient external proof-family lower-bound route is unavailable. It motivates studying **certified** simulation failure as in (3), rather than extrapolating external EF length bounds. The definition and deduction here are self-contained Cook–Reckhow proof functions; no unverified published proof-complexity hypothesis is invoked.

## 4. The growth guard in the two universal families

For comparison even a PV₁-certified printer for L436's single growing family T_N only yields the following precise direct converse under an explicit input-growth existence guard. Use its d(N), m(N) and B(N), all computed from the unary length N. Suppose a stronger arithmetic containing the stated PV₁ compiler verifies that printer and moreover proves

    ∀e ∃ unary N≥N₀  [m(N)≥|e|].

Given the actual N, evaluate every enumerated candidate's bounded computation and W_run check on e (all data polynomial in N). If all fail and e is valid, construct a complete satisfying valuation of T_N, contradict the certified EF proof of ¬T_N using that actual valuation. If e invalid use the fixed genuine default. Thus the stronger arithmetic proves original L₂ by selecting a genuine passing actual candidate; no restriction on its witness contents arises. The D_N analogue uses all supplied tape evaluations at the selected actual length. The guard is available in ordinary arithmetic with sufficient length/exponentiation growth, but for L436's m≈2^(sqrt(log N)), the necessary unary N is quasi-polynomial in |e|, not a fixed polynomial. The usual polynomial-cut/Parikh reasoning explains why bare PV₁ cannot simply assume existence of that unary budget. We do NOT use this growth as an engineered nonproof: it is the exact reason the growing-family external or certified-printer route was stated only as a sufficient direction. Fixed candidate S_r uses ordinary m and has no such growth gap. No general conservation theorem eliminating the guard is asserted.

The central unresolved question remains: is the original unmodified L₂ provable in PV₁ under the actual standard truth premise P≠NP? The characterization (3) and conditional optimality barrier sharpen proof-specific targets; they do not produce a model of its negation or forbid a genuine provably correct r. No equality of true universal FP and bare PV₁, and no unconditional NoRef₂.

Finite control [simulation450.py](../experiments/simulation450.py) checks finite representative Boolean failure-table syntax, the exact standard tautology/correctness equivalence, the tagged proof-output schedule and a simulated proof-validator/witness contradiction on actual small tables. It does not establish any EF proof-size or optimality conjecture, or replace the arithmetic proof.


## Cycle 458 erratum / refinement (E453, L452)

External EF optimality under a true FP selector blocks not only unrestricted external proof-size/printer obstruction on the big universal family, but also the *L444 polylog step/extension* route for that balanced family. Apply ordinary **optimality to the SMALL literal fixed-prefix correctness family** at each width m, not the already huge balanced S_N. The fixed true selector makes each fixed-prefix block tautological, so a tagged Cook–Reckhow system generating them is sound. External optimality gives poly(m)-symbol EF core proofs, hence poly(m) lines and extension definitions. At m≤ell=(log N)² the L444 balanced weakening/conjunction lifts these to polylog(N) steps/extensions, poly(N)-size EF, and core-only extension elimination gives ordinary Frege polylog steps and quasipoly symbols. External p-optimality supplies the uniform core printer, and the fixed slow scale also makes any fixed core polynomial exponent negligible for L452's universal printer-time exponent/direct near-linear symbol accounting. Therefore the statement in X451 that external p-optimality did not by itself block L444 was too weak and misleading: applied at the fixed core prior to lifting, it does block those sufficient external bounds in the true-selector world. This does not imply a PV₁-certified printer/simulation or original bare proof. Equation (3), the exact certified-simulation characterization, remains unchanged.
