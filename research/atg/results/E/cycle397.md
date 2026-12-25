# E397 — Conditional separation of negative and supplied-positive failures, without a clock-growth artifact

Loop20. Responds to robustness request. Dependencies E389 cryptographic verified-refuter construction, L22 named ordinary weak theory and unconditional L⁺ nonproof, PI30/PI32 trace-totality, PI191 full-exponent formulation, and CYCLE_396 guarded/capped alternatives. The result is a genuine *conditional counterexample to transfer from positive to negative formulations in weak theories*. No claim of bare PV₁ nonproof or actual existence of exponentially hard one-way functions.

## 1. Assumptions and common hard positive words for all tables

Use E389's exact uniform circuit-CNF encoding F_(n,y) of a polynomial-time function f_n on n bits. Variable indices are unary strokes in actual v1 triple-token grammar; one variable for every input/gate, fixed clauses for gate constraints and output unit clauses depending on y, fixed polynomial raw length L(n) independent of y. Given x and y=f_n(x), the actual input and all gate values give a verifying assignment. Every verifying assignment, not just this known one, projects to an x' with f_n(x')=y. Marker/pair conventions and inclusive clock checks are exactly L22. Optional fixed polynomial padding by repeating a tautology is permitted, but not needed here.

For ordinary fixed-exponent schemes use the following **exponentially small nonuniform inversion-success** assumption: there exists fixed beta>0 so that for every fixed A, sufficiently large n, every inversion circuit of size≤n^A has success probability at most 2^(−n^beta) on uniform x. (One can equally use an eventual bound exp(−c n^beta) for c>0, adjusting constants.) This is stronger than ordinary negligible one-wayness. We do not assert it from P≠NP or from the latter. Section 3 uses a stronger, explicit subexponential-circuit variant to handle varying d.

Fix d≥1 standard. At marked table length m, choose n=(m+C₀)^C for fixed integer C with C beta>1. For each valid e of length m, the circuit I_(n,e,d) on y builds F_(n,y), simulates the actual e to inclusive deadline (L(n)+2)^d and verifies output; if successful it returns the first n output assignment bits, otherwise a default string. This has polynomial size in n for fixed d, with one exponent A_d independent of e, by the same unrolled finite-table simulation as E389. Every actual success implies inversion, regardless of which assignment e chooses. Thus each table succeeds on random F_(n,f_n(x)) with probability at most 2^(−n^beta). There are at most 2^m marked words/programs of length m. Choose C₀ to meet all small security/size thresholds and ensure n^beta>m+1 at every m. Union bound gives a positive probability that *none* of those valid programs succeeds on the **same** F. Pick one such x_m, and its canonical Good pair Y_m from actual wire assignment. It follows that

    Good(Y_m), and for every valid e of marked length m:
    e does not succeed on F(Y_m) through (n(Y_m)+2)^d.       (1)

Here n(Y_m) is raw formula length, not security parameter n. Invalid e have the standard rejecting default. The choice Y_m is nonuniform, but its length is bounded by a fixed polynomial in m+2. This is a stronger conclusion than E389's O(m)-sample cover: one common positive formula per marked size. We need the stronger small-success assumption because ordinary negligible probability does not imply a single-sample union bound over 2^m codes. More generally, a constant-size common cover would suffice for a negative theorem by a finite first-order success-trace case split; a merely polynomial-size cover does not automatically supply that argument in V⁰ (it would need collection of polynomially many string witnesses). We do not assume such collection.

## 2. Exact consequence in L22's weak named theory

Let T₀ be L22's standard nonuniform AC⁰ named universal theory, with V⁰ and bounded-number truth/least-witness closure in that expanded language, or any of the established larger named hull theories in which the ordinary polynomial-output AC⁰ names remain available. Section 1's selected function E↦Y_|E| is a named function: at padded budget u hardwire one polynomial-length string for every m≤u and choose by the encoded input length, using polynomially many parallel cases and constant depth. No ability to find x_m algorithmically or to perform the native run is implicit in this name.

For d=2, consider the standard true assertion

    ∀E,Z [ Good(Y_|E|) ∧ ¬Succ(E,Y_|E|,Z) ].                 (2)

Succ is L22's exact bounded-number check with full Q trace and verifying accepting output (false on invalid or incorrect Z). It is false for all standard Z by (1), including any valid but unsuccessful trace. Statement (2) is a universal closure of a bounded-number matrix in the named language, so T₀ proves it. To be explicit about L22's universal **open** axioms: for any fixed bounded-number formula, name its standard AC⁰ truth function by parallel polynomial-size enumeration of bounded number choices and name least passing number witnesses. True universal open implications between truth functions, child truth functions and the named least-witness checks prove their equivalence to the corresponding formula recursively: for ∃i≤b, a true output gives a named bounded witnessing index whose child truth is true, and conversely each passing bounded index implies true output. Complements handle ∀; connectives and atoms are direct. This turns the true universal matrix (2) into a theorem from the named true universal open closures, not an appeal to string comprehension with a quantified-string formula.

Therefore T₀ proves bare L⁻ by choosing Y_|E|, whereas L22 unconditionally gives T₀ ⊬ L⁺. Consequently under the external assumption of §1 these two natural formulations differ in provability in an actual established weak theory. In particular V⁰ cannot prove L⁻→L⁺ under that assumption, by monotonicity of provability. There are models of T₀ satisfying L⁻ and ¬L⁺ simultaneously (completeness), even though in the standard model deterministic execution totality makes both agree. This is not an upper-growth artifact: d is the fixed numeral two in this argument and Y has polynomial bounded length. Positive L⁺ is not provable despite a common explicitly named negative witness for every E.

An old-language strengthening witnessing the same issue is

    U⁻_2 := ∀m ∃Y [Good(Y) ∧ ∀E,Z (|E|=m → ¬Succ(E,Y,Z))].

It is standard true under §1 and is a theorem of T₀ by the same constant-by-length names (use Y_m directly). Hence the old-language theory V⁰+U⁻_2 proves L⁻ and still does not prove L⁺. For each previously established old-language intermediate theory T whose L⁺ nonproof was obtained in a named hull containing ordinary AC⁰ names, the same argument shows T+U⁻_2 ⊬ L⁺, while T+U⁻_2 ⊢ L⁻. Indeed U⁻_2 is realized in, and proved by, that same enlarged named universal theory; no change of resource class is made. This is a conditional genuine formulation separation across the existing lower hull constructions, not an assertion that the unextended old-language T already proves L⁻. No statement here proves either nonproof in full TV⁰/PV₁.

The fixed-d argument similarly yields a separate theorem in T₀ for each standard d≥1, using a possibly different constant-by-length Y_m. It does not combine an infinite schema into one varying-d sentence without further security.

## 3. Varying all-exponent negative forms with bounded-output names

Assume the following stronger explicit cryptographic condition: there exist constants alpha,beta>0 such that for all sufficiently large n, every inversion circuit of size at most 2^(n^alpha) has success probability ≤2^(−n^beta) on f_n(uniform x). This is a subexponential-size/small-inversion-success hypothesis, not ordinary polynomial-size security. Choose a fixed integer C with C alpha>1 and C beta>1, and for each marked length m and **unary number** d≥1 put n=(m+d+C₀)^C. For each e of length m a nonuniform circuit builds F_(n,y) and simulates the native e through (L(n)+2)^d. Although this clock may be enormous in d, its standard circuit size is bounded by a fixed polynomial in m+L(n)+(L(n)+2)^d, so

    log₂(size) = O((d+1) log(n+2)) < n^alpha

uniformly as m+d→∞. The simulation overhead exponent is fixed independently of d; d only specifies the number of unrolled ticks. C₀ covers all small thresholds. Also n^beta>m+1 uniformly. The same union bound therefore gives one standard marked Good pair Y_(m,d) of length poly(m+d) missed by every actual m-bit native program by (L(n)+2)^d. We explicitly do not require building its gigantic full computation as a named output.

Y_(m,d) is again a padded polynomial-output nonuniform AC⁰ name: for each u hardwire all constant values with 0≤m≤u,1≤d≤u, a polynomial number of cases and polynomial output lengths; select by m and unary numerical d. This is why the quantified exponent was specified in unary number sort, not bitstring magnitude. No exponentiation totality is assumed by the weak theory.

Let Succ_t denote the actual L22 check on accepting/verifying trace through supplied time t, with frozen halt and inclusive last update. Let PowCert and CapPow have PI191/Loop20's exact standard bounded-number checkers for full and saturated clock chains. Then both negative assertions below are theorems of T₀ under the §3 assumption:

    Λ⁻ = ∀E ∀d≥1 ∃Y [
             Good(Y) ∧ ∀t,W,Z (PowCert(rawlen(Y)+2,d,t,W) → ¬Succ_t(E,Y,Z)) ].

    Ψ⁻ = ∀E ∀d≥1 ∃Y [
             Good(Y) ∧ ∀M≥1 ∀t,W,Z (CapPow(rawlen(Y)+2,d,M,t,W) → ¬Succ_t(E,Y,Z)) ].

Proof: choose Y_(|E|,d). Every standard valid PowCert has t=(rawlen(Y)+2)^d; every valid CapPow has t≤that time. If there were verifying acceptance by some such smaller t, it would still be success at the full time via absorbing acceptance/frozen output, contradiction to the selected common miss. Thus the displayed matrices with the chosen name and **all** t,M,W,Z as parameters are true universal bounded-number assertions in the standard named language; derive them by the bounded-truth arguments of §2. No existence of full power certificate, saturated chain or trace is used inside T₀, and all d are covered as standard quantified parameters in the single true universal axiom, not by an infinite sequence of numeral instantiations. The proof uses no promise of good behavior on an unchecked alternative clock graph; the actual PowCert/CapPow verification is essential to the standard truth of those universal matrices.

For Ψ⁻ one can instead include an extra ∀M≥1 ∃t≤M,W[CapPow∧∀Z ¬Succ_t] if the base has totality of saturated power chains; here we have proved only the purely guarded negative version, not that additional totality axiom in V⁰. This avoids confusing a negative failure statement with positive clock-arithmetic totality. In particular there is no unary 2^d witness demand in Λ⁻ or Ψ⁻. The corresponding old-language stronger uniform-negative axiom, replacing ∀E by ∀m and universally quantifying over codes of that length after Y, is a theorem of the same T₀ and can be added to any previously realized intermediate old-language hull without destroying L⁺ nonproof.

The guarded/saturated **positive supplied-trace** versions imply L⁺ by the d=2 canonical bounded clock construction (PI191, Loop20 clock results). Since T₀ omits L⁺ independently of §3, they remain unprovable in T₀ under the same assumption, while these negative versions are provable. This shows conditional failure of weak-base equivalence even for natural varying-exponent guards free of a direct unary-power existence obstacle. It is not based on the easier Parikh obstruction to the older unguarded power-witness sentence.

## 4. Exact general model-theoretic trace-totality barrier

A related unconditional propositional observation clarifies what would be needed to transfer negative failure on an *arbitrary* chosen Good pair:

    Tr_good = ∀E,Y (Good(Y) → ∃Z Trace(E,Y,Z,Q))
    Rec_good = ∀E,Y (Good(Y) ∧ ∀Z ¬Succ(E,Y,Z) → ∃Z Trace(E,Y,Z,Q)).

In ordinary first-order classical logic, using the bounded fact Succ⇒Trace, Tr_good↔Rec_good: given a Good pair either some Z succeeds and that very Z supplies Trace, or no Z succeeds and the repair axiom supplies it. Conversely immediate. Thus a generic negative-witness repair rule is exactly positive trace totality on every Good input. Restricting this to the PI30 fixed interpreter U* on tautological block inputs already supplies Tr*, which yields TV⁰ over the true universal bounded base A_u via PI30/Z28d. In the named T₀, all true pure universal bounded arithmetic consequences are available by the truth functions above. Hence adding the generic repair rule there gives the entire standard polynomial-time trace strength; it cannot be assumed while retaining the known ordinary weak-hull nonproof of L⁺ by exclusion of native traces. This does not assert that adding trace totality proves L⁺; PI30's criterion over A_u remains the ordinary refuter existence problem.

The conditional model separation of §§1–3 is stronger than this purely logical barrier: it explicitly makes the negative assertion a theorem in a theory already known to omit the positive assertion. Its negative witnesses actually are failed standard instances for every code of the indicated length by the relevant clock; the issue is not falsifying standard semantics or exploiting missing clock certificates to get an artificial witness.

## 5. Limits and machine variants

The simulation used for (1) and §3 extends to any fixed ordinary deterministic machine coding whose size-m code and time-t computation have circuit simulation size polynomial in m+t+input length, plus polynomial-time (or uniform fixed-exponent) SAT witness verification. Thus the same conditional **negative search** theorem can be realized for these usual alternative encodings using their bounded trace checkers, even if internal provable equivalence of encodings has not been established. This is not a transfer proof for arbitrary machines in bare V⁰; it uses true named universal correctness.

For decision versions, a common *positive* formula cannot make every decision machine fail: the always-yes machine correctly decides every satisfiable input. One-wayness only forces hardness of extracting a satisfying assignment; the conditional argument above does not yield a single common decision error on every machine. Such a result needs positive/negative challenge pairs and a search-to-decision transfer, treated separately by this loop's native/logic roles. This report does not assert decision L⁺ equivalence, unconditional negative independence in weak theories, or any separation in full PV₁.

The conditional separation is an explicit obstruction to claiming robustness of the independence result across **all** standard-equivalent natural negative and positive presentations. P≠NP may still suffice for all the desired endpoint independence statements, but that is not proved; the cryptographic hypotheses here are stronger than P≠NP and used to show how weak-theory provabilities can differ. No external submission or priority claim.
