# E461 — Exact certified universal-clock family, with no selector-specific core or inverse-padding gap

Loop28. Dependencies L436/E437 universal proof targets, L444 restricted proof lift, PI199 certified simulation, E453/PI200 external-optimality correction, L72/Z32/PI89 original PV witnessing. The point is an exact **proof-specific** criterion for arbitrary original selectors, using one prescribed family per fixed ordinary exponent, not one family per guessed algorithm or prescribed challenge language. In contrast to the growing-budget T_N/S_N targets, the converse uses only genuinely polynomial-size represented data in both directions. No bare endpoint nonproof is established.

## 1. Fixed-exponent universal candidate cutoff

Fix the same actual bounded binary meta-interpreter U as L436, with explicit output frame for the original W_run witnessed failure (or its full pair-and-trace version, equivalent in PV1 by Z32). Ordinary marked native tables, all 36 rows, genuine work origins, exact Q=(n+2)^2 inclusive, any verifying assignment remain unchanged. The interpreter's meta time is independent of the native evaluator's own clock.

For each **fixed ordinary integer a≥1** and unary input budget m, put

    d(m)= floor(log₂(m+2)),
    B_a(m)=(m+2)^a.

Enumerate all binary meta-code words of length ≤d(m), fewer than 2(m+2) candidates (invalid words default failure). For a shared padded m-bit marked-code field e representing any valid native input of length≤m, run every code c on e for the supplied meta clock B_a(m), checking its actual finished output by W_run. A nonhalting, malformed or incorrect candidate is a failed trial. Actual output lengths≤poly(B_a+m), and verification uses the original fixed quadratic clock on the candidate formula. Building all these bounded deterministic simulations and checks is PV for fixed a. No variable exponent arithmetic or exponential code enumeration is involved. The universal simulator's correctness for any one fixed compiled PV term uses only its usual fixed-code computation proof (L436), not reflection for arbitrary algorithms.

Let Bad_(a,m) be the **literal explicit ordered Boolean gate circuit/Tseitin CNF** asserting that the shared e is legal and *all* these actual trials fail. As in L436, high-zero padding handles |e|≤m, not a possibly nonexistent exact valid table length m. Every gate has its actual bounded deterministic check, with shared input e. All fields, formulas and generation times are polynomial in m+2 with a fixed exponent depending on a. Given e that passes all-failure, deterministic evaluation of these very gates produces a satisfying assignment of Bad. Conversely a satisfying assignment forces the same actual trials by topological gate uniqueness. Both open implications are standard verified bounded computations in PV1 (PI89/L436).

Define the following old proof-verification theorem family, with unary m and supplied EF proof strings:

    Cert_a : forall m≥m0 exists pi EFref(Bad_(a,m),pi).

The existential proof length is **not** bounded in the displayed theorem. Threshold m0 is some fixed standard numeral; allowing a fixed polynomial bound or a certified printer is equivalent for the purposes below. Here and below finite parameters a,m0 are chosen externally once; there is no sentence demanding production of arbitrary binary exponent powers.

## 2. Exact bare-PV₁ equivalence, including unbounded proof-existence converse

**Theorem.** The following are equivalent:

1. Bare PV1 proves original unrestricted L₂.
2. For some fixed a,m0 it proves Cert_a (unbounded supplied EF proof existence).
3. For some fixed a,m0 there is a fixed PV term p_a such that bare PV1 proves, for every unary m≥m0, EFref(Bad_(a,m),p_a(1^m)).
4. For some fixed a,m0, bare PV1 proves universal correctness on valid e of the canonical **first-successful meta-program** selector R_a: use m=max(|e|,m0), evaluate all the above code trials, pick first valid W_run; if none, fixed invalid default. Invalid e uses the usual genuine default.

This is a proof-specific normalization to a menu of bounded **algorithms**, not a fixed menu of challenge inputs. Each selected algorithm may output any actual satisfiable raw formula and verifying assignment. It is compatible with L428/E429 barriers against proof preservation under arbitrary semantically equal algorithms or fixed formula-menu restriction.

**1⇒3.** By L72/Z32 take a fixed actual PV term r with a bare universal proof of W_run(e,r(e)). Compile it into one fixed legal U-code c_r with the ordinary fixed polynomial computation verification. On inputs |e|≤m, its runtime≤(m+2)^b for some fixed b and tail threshold, and its fixed binary description length eventually ≤d(m). Choose a≥b with slack and m0 covering both. PV1 verifies those polynomial arithmetic bounds and the fixed-code interpreter agreement, so under valid(e) this particular trial cannot fail. The actual circuit Bad_(a,m) includes this trial at its prescribed index. The universal open proof of r correctness and actual bounded evaluation agreement therefore give a bare verified impossibility of a satisfying valuation of Bad_(a,m).

By the fixed propositional proof writer/translation of L89/L92/L436 (same finite PV proof and charged gate arrays), there is a PV term emitting its literal EF refutation on unary m and a bare PV proof of the corresponding syntactic proof-check postcondition. Use exactly Bad's actual gate definitions and extension variable freshness, not arbitrary substitution of semantically equivalent formulas. This is polynomial in m because a and the underlying proof are fixed. It is the same certified writer used by PI199, now for a universal family independent of the chosen r except its scalar exponent/threshold. Alternatively 1⇒4 follows directly without propositional translation: the actual code c_r always passes within the selected cutoff and first passing selection is verified.

**3⇒2** immediate.

**2⇒4.** Given arbitrary valid e, build unary m≥max(|e|,m0), polynomial in its represented length. Run the actual bounded universal list and check each returned candidate. This complete evaluator is FP because a fixed exponent and O(m) code count, with actual finite simulation arrays locally verified. If no trial passes, evaluate the very gate circuit Bad_(a,m) on e padded to m bits; the verified open evaluation implication yields a literal satisfying Boolean assignment to all its Tseitin clauses. Cert_a supplies an actual EF refutation π, possibly of arbitrary represented length. Ordinary verified EF soundness for a supplied proof and valuation (compute extension values in proof order, check local inferences, final contradiction, PI99/PI199) forbids that pair. No bounded measurement of π by m is needed: its evaluation is polynomial in its **own supplied length** plus the formula/assignment, and the proof is an existential premise used only for contradiction. Thus some trial passes. The first-passing bounded selection is a PV function with checked W_run. This argument does not run the proof generator as part of the selector, search for π, assume a polynomial proof-length bound, or perform a superpolynomial computation in |e|. In particular unbounded proof-existence Cert_a is sufficient even if its statement looks weaker than a certified polynomial printer.

There is no small-length exception: by using m=max(|e|,m0), every shorter marked e is among the padded field inputs at the first eligible budget. This is why valid length ≤m rather than precisely m matters. Invalid e handled by the usual fixed genuine witness. For 4⇒1 instantiate the universally verified output term. Done.

An alternate reason 2⇒3 is ordinary PV witnessing for a pure syntactic EF-refutation predicate with free unary m and existential proof string, followed by checked first selection, but that would not explain the native consequence; the actual bounded list evaluator above does.

## 3. A proof-specific criterion on these universal clock families

Consequently original bare nonproof is **equivalent** to

    for every fixed ordinary a,m0, PV1 does not prove Cert_a.

One may replace Cert_a by “there exists a PV1-certified polynomial printer of these refutations” in that metalevel condition. Unlike L444's large balanced family, here the sufficiency is not missing in the inverse direction: m is the original program budget and all trials are actually polynomial in m for the chosen a. The price is a countable collection of families indexed by a, not one universal growing-budget target; fixing any single a beforehand could miss a prospective proof's actual constant runtime exponent. We do not assert a general way to bound that exponent from proof-independent constants, and do not quantify variable a inside an unchecked power expression.

This is also a proof-system formulation independent of a guessed selector r. For each fixed (a,m0) define a tagged Cook–Reckhow-style proof function P_a with one branch ordinary EF and another unary m≥m0 printing the tautology candidate ¬Bad_(a,m) (smaller m fixed tautology). When these are standardly tautological, P_a is a genuine sound standard proof system. The equivalence above implies:

    PV1 proves original L₂ iff for some fixed a,m0
    P_a has a PV1-certified polynomial-time simulation into EF
    (on the literal unary-tagged branch and ordinary EF branch).

For the forward direction use the certified printer of §2 and identity on EF proofs; the exact proof checker is locally verified. For the reverse direction specialize the certified simulation to the unary tag to get Cert_a/3. Thus no external proof-system optimality or arbitrary tagged r-family normal form is needed for this **internal equivalence**. It refines PI199's selector-specific tagged proof functions to a prescribed one-scalar universal clock list, at the expense of a separate known fixed exponent for each possible proof.

A true ordinary FP r, even if unprovable, makes ¬Bad_(a,m) tautological for some a and all sufficiently large m by the same code-length/time inclusion in the standard world. Under PI195's explicit strong crypto premise that is possible for the original unrestricted task. External EF optimality gives polynomial proof lengths for those families; p-optimality gives a standard uniform printer. Neither gives the bare certified printer or bare proof of unbounded Cert_a, so neither blocks the exact internal nonproof criterion. Conversely if some external EF printer is known standard correct and added as a true universal correctness axiom, the preceding verified EF soundness proves Cert_a and hence L₂ in that enlarged theory, not automatically in bare PV1. This separates the standard semantic, external proof-complexity, and certified proof obligations precisely.

There is a simple finitary calibration: for each pair of fixed exponents a≤a' and fixed m, actual candidate success within B_a remains success within B_a' if the interpreter is frozen after completion, the returned witness unchanged and verification exactly the same. The larger exponent can thus only remove all-failure inputs. PV verifies the guarded continuation/freeze simulation by fixed local trace preservation. Accordingly a provably covered list at exponent a implies verified coverage at every fixed larger exponent (and corresponding certified printer by 4⇒1⇒3 or direct gate proof). The universal candidate code count remains the same. This is not an assertion that arbitrary proofs at exponent a' can be compressed to a single smaller time bound independent of the proof.

## 4. Exact limits relative to the small-core program

This leaves a more concrete possible target: show **none of the explicit fixed-polynomial universal clock families admits bare proof of EF refutation existence**, even allowing arbitrarily long supplied proofs. It is genuinely equivalent to original nonproof, stronger as a criterion than merely excluding certified polynomial printers for a prechosen seed menu, and uses no engineered SAT syntax. Unlike a lower bound on a huge family whose inverse padding is superpolynomial, proof of this family's certified correctness is already sufficient for original L₂. But we have not established the necessary nonproof for these families, and merely changing from EF proof sizes to proof-existence assertions does not prove it. Existing E453 external optimality/semantic skeleton upper barriers remain relevant to external criteria, not to this internal equivalence. Any future obstruction must actually handle every fixed ordinary exponent a, or justify a new reduction bounding them all; a fixed-time simulation or a single true-refuter-induced menu is not enough. No original endpoint nonproof, negative-only breakthrough, or claim of publication priority.
