# L1330 — The hard branch gives a stronger hard-anchor hull and positive-only actual SAT acceptance, but not two-sided totality

**Status.** Negation of HALF-GAP-US yields a genuine model of the full fixed-T_iter universal expanded vocabulary with an ambient satisfiable raw key having no represented witness. In that same model one nonstandard legal native code and literal degree satisfy exact **positive-only** SAT acceptance using genuine clocked histories; nevertheless that very code has no represented first-terminal record at the hard key. This constructs a concrete hard-branch model and explains precisely why universal search on represented witnesses does not yet establish conventional D. Also an exact same-key conjunction-padding and conditional record-totality obstruction. No derivation of full PV1 independence from P≠NP alone.

## L1330.1 — Hard-branch anchor in the full T_iter term hull

Use the exact prior L1265 HALF-GAP-US: for every ordinary FP unary generator g(1^m) of legal marked raw CNFs which has a fixed half-logstar-depth slow deterministic finder H genuinely succeeding infinitely often, some fixed T_iter finder succeeds infinitely often. Assume its negation. Fix the resulting g,H; let I be the infinite set of standard m at which that slow H returns a genuine marked witness of g(1^m). In particular no fixed T_iter program can return a verifying witness on infinitely many of these m. A program returning a candidate can be soundified by actual raw verification with fixed T_iter overhead.

Let L_iter be the expanded word language naming all fixed T_iter functions, including the ordinary FP functions, marker-preserving constructors and actual old characteristic checker. Fixed T_iter computations are closed under finite composition and polynomial explicit overhead, as in ROOT1256/L1257; every such bound on unary input m has log running time o(m). Let N_iter be the standard structure with these intended interpretations. Form ambient ultrapower M over a nonprincipal ultrafilter U on I. Let a=[1^m] be the distinguished nonstandard unary word, and let H_iter be its term-generated L_iter substructure. Thus each element of H_iter is represented by q(1^m) for a single fixed T_iter function q: every finite term in a collapses by composition, including constants and all fixed FP functions. Conversely each such q(a) is represented. There is no unbounded notation of term length depending on m, no additional arbitrary advice.

Because H_iter is a substructure, it satisfies every true universal L_iter sentence. In the original word language it also models the extensions with all fixed T_iter-witnessed true open totality axioms studied in L1257: a witness function can be evaluated inside the expanded hull. In particular it models ordinary PV1 in its standard universal presentation. It is not claimed elementary in M or a model of arbitrary true bounded arithmetic.

Set F*=g(a). It is a genuine internal marked legal raw key. In M there is a verifying assignment w*=[H(1^m)] by the definition of I; this ambient element need not be named by a function in the expanded language. But there is **no** w∈H_iter with actual V(F*,w). Indeed any candidate w=q(a) gives a fixed T_iter q on unary m. By negation of HALF-GAP it has only finitely many verified successes, hence its verification is false U-almost everywhere. Since the verifier is a characteristic FP symbol, its truth on a tuple in H_iter agrees with M (quantifier-free atomic evaluation is preserved by substructure). Thus M models SAT(F*) while H_iter models ∀w ¬V(F*,w). This is a stronger hard anchor than the earlier FP-only hull construction: it is concealed even from every fixed T_iter term. The slow finder H is used to supply the ambient witness on I, not assumed as a symbol of H_iter.

## L1330.2 — One actual nonstandard native code for every represented positive SAT instance

We next construct an actual native e_m and literal degree u_m uniformly in explicit unary m, both ordinary FP in m. The code includes m as fixed loader data (binary m is enough to reconstruct unary), uses ordinary fixed deterministic finite program compilation and original marked witness check. The full source emitter is an external ROOT1264 interface, not newly Lean verified. Use degree d(m)=m²+C for a sufficiently large fixed C and u_m=1^{d(m)}.

On a marked legal raw input F:
1. Enumerate all ordinary deterministic program descriptions of length ≤floor(log₂(m+2)), at most O(m). Each receives unary 1^m. Dovetail their computations fairly with a fixed universal interpreter, retaining actual finite state/tapes. At each completed candidate output, apply the original raw marked verifier V(F,candidate).
2. If any actual candidate verifies, halt immediately in genuine YES with that marked witness (actual independent YES verification field).
3. If no verifying candidate has appeared by B(m)=2^{floor(epsilon m)} simulated steps per program, for fixed epsilon>0, halt in genuine NO. Run the full indicated number of rounds even if all programs have already halted; in that case continue dummy ticks. This ensures a true NO timeout is not a short terminal path.
4. Unmarked or malformed formulas take original guarded/safe paths.

The scheduler is essential: sequentially exhausting a nonhalting program at full B would make even the positive record too large for H_iter. Fair dovetail means that a program which would output after t simulated steps is considered by at most O(t) global rounds; the native computation through those rounds takes a fixed polynomial in m+t+|F|+2 (universal simulation, explicit candidate verification and record handling charged). Ordinary compiler overhead adds a fixed polynomial exponent. Whole timeout cost ≤2^{O(m)}poly(m+|F|+2), which fits (|F|+2)^{m²+C} for every raw input length and sufficiently large m. Native code construction itself is fixed-loader FP in unary m. It is one actual deterministic code for each m and its first records and original W are not fabricated. The timeout lower bound is ≥B(m) actual ticks (or a fixed constant factor), by the non-skipping implementation. Degree u_m itself is a polynomial-length explicit word in m.

Write e*=[e_m],u*=[u_m], both in H_iter.

**Theorem (actual positive-only acceptance in the hard hull).** H_iter satisfies the exact first-terminal positive sentence

    ∃e,u ∀F,w [ V(F,w) -> ∃z (R(e,u,F,z) ∧ genuineMarkedYES(e,u,F,z)) ].

Here R and YES are the exact old physical checker components, including the literal degree clock and separate genuine YES assignment. This implies the usual Val→∃z Q positive-only consequence without requiring any record on internally UNSAT inputs.

Proof. Let F,w be arbitrary elements of H_iter with V(F,w) true. Thus F=q_F(a), w=q_w(a) for fixed T_iter functions q_F,q_w. On a U-large subset of I, q_w(1^m) is a genuine verifying witness of q_F(1^m), by atomic preservation. Choose a fixed program computing q_w on unary input, with its one fixed T_iter time bound t(m) (up to constant-factor overhead). Its fixed description is among the dovetailed programs for all sufficiently large m. Its t(m) is eventually much smaller than B(m) because every fixed T_iter has log t=o(m). Hence on that U-large set the actual e_m on raw F=q_F(1^m) returns YES before this program's output is passed, or immediately when it verifies. Actual physical elapsed is bounded by a fixed polynomial in m+t(m)+|q_F(1^m)|+2, hence by a fixed T_iter bound. The returned witness need not equal q_w, but it is genuinely valid. The actual packed trace, independent YES witness field and literal old clock W of length (d(m)+1)(τ+1)+1 are generated from the genuine run with fixed polynomial overhead in code, input, d and elapsed (ROOT1264). This overhead is still fixed T_iter.

More explicitly, a fixed deterministic program r on unary m computes q_F, reconstructs e_m,u_m, simulates that same native run up to a chosen fixed T_iter upper bound from the proof for q_F,q_w, and emits exact packed record if it first terminates with valid YES; otherwise returns a fixed dummy. The chosen bound is a fixed function of m, not an extra nonstandard oracle or input. This r is total fixed T_iter, and produces the actual YES record on a U-large subset. Consequently z=r(a)∈H_iter is a genuine original R/YES record there; the characteristic predicates are atomic and preserved. This proves the positive-only sentence for the same e*,u* for all represented F,w. Unmarked/malformed cases have no verifying V and are vacuous. ∎

The argument deliberately needs no uniform exponent over all terms q_F,q_w. Each internal witness gives a fixed program, whose fixed T_iter runtime fits the common much larger native timeout. The **early positive** actual record has a separate fixed T_iter bound for that tuple; no claim the full timeout record has one.

This theorem in fact works for any infinite unary-generated T_iter hull in the same manner; negation of HALF-GAP supplies the specific missing ambient SAT witness needed for the next sharper obstruction. The hull can therefore satisfy a substantial positive acceptance property even though its represented witness universe omits real satisfiable instances. This is directly the positive-only/two-sided distinction discussed in Paper II.

## L1330.3 — Exact failure of two-sided record totality for that very code

For the hard internal key F*=g(a) from §1, there is **no** z∈H_iter satisfying R(e*,u*,F*,z), even with the universally invalid empty supplied candidate. Proof by the actual terminal status:

- If a valid R record for this marked legal key has genuine YES, the original independent YES witness extracted by a fixed FP projection verifies F*. Such projection of z belongs to H_iter by closure, contradicting absence of represented witness.
- If the genuine code returns NO, it has completed its entire B(m)-round timeout. Its actual first-terminal record contains the literal original W of length (d(m)+1)(τ+1)+1, in particular ≥2^{floor(epsilon m)} up to fixed constant. Every valid R record for that actual code and input has exact elapsed τ. But every z∈H_iter is q(a) for a fixed T_iter function q, whose output length is at most its fixed T_iter runtime, 2^{o(m)}. This is eventually strictly below the required record length, so no such R can be in H_iter.
- The real machine always terminates under its physical declared clock in the ambient model. The two cases exhaust genuine marked legal records; malformed encodings cannot pass R.

The supplied challenge ε is invalid for every marked formula, so ROOT1319 gives Q(e*,u*,F*,ε,z)=R(e*,u*,F*,z). Hence

    H_iter |= ∀z ¬Q(e*,u*,F*,ε,z).

This is stronger than merely saying the code's actual NO is incorrect in the ambient model: even if it actually found the hidden witness during its large search and returned YES, its physically certified record would expose a witness absent from the hull. The model lacks the honest terminal record in either case.

Thus one concrete code witnesses the exact positive-only SAT acceptance sentence in H_iter but does **not** witness conventional D. There is no claim H_iter models ¬D, since a different internal e,u might witness two-sided totality. Nor does this by itself prove nonimplication of the two existential sentences in H_iter. It identifies failure of the natural uniform positive-search construction, rather than licensing inference from that failure to a general nonproof. To finish the intended hard branch one would need a different actual two-sided solver in an appropriate model or a proof-sensitive contradiction to a hypothetical winning learner.

Why not merely adjoin the timeout records? Doing so changes the generated language hull beyond fixed T_iter outputs; their contents could reveal missing g witness (if actual YES) or other information from such long simulation. Negation of HALF-GAP rules out only fixed T_iter recovery, not recovery using arbitrary super-T_iter long records. Shortening genuine NO by suppressing the timeout changes the actual code and may lose positivity for terms needing longer fixed T_iter computations. Replacing the long record by a compressed semantic NO response changes Q. None of those is justified by the present model.

## L1330.4 — Exact transport barrier in the hard branch: conjunction with g

A tempting way to exploit the hard family in an arbitrary proof's queried raw keys is to conjoin g(1^m) to each original F using disjoint renamed variable sets, making every valid candidate reveal a hard witness. There is a feasible raw marked conjunction compiler J_m(F) with the usual explicit projection from genuine J witness to both original F and g; its size is polynomial in |F|+m, using unary-index names and original marker. On positive g lengths I it preserves ordinary existential satisfiability, but it does **not** provide the witness transport needed for the actual old-Q NO clause.

Indeed any fixed T_iter transformation uniformly in m,F,v mapping valid original v for F and legal positive g parameter to a verifying J_m(F) assignment, on infinitely many of the hard lengths, would recover g witness by using fixed tautological F0 and its trivially known valid marked witness, then projecting. Verification and projection are fixed FP overhead. This contradicts ¬HALF-GAP on I. Even an ordinary PV1 proof of

    ∀m [ B(1^m) ∧ V(F0,v0) -> ∃w V(J_m(F0),w) ]

with B open true on infinitely many of I yields a fixed FP witness finder by Herbrand, and is impossible. More generally the same applies to any earlier-feasible positive source family with verified witness on infinitely many of those guarded parameters. A source proof assuming a supplied genuine g witness as an extra parameter does not violate this barrier but no longer extracts an earlier witness without that parameter.

In the actual original checker, a failure on F means native NO against a verifying candidate of F, not merely that F is abstractly satisfiable. Even if a native wrapper could map actual e-on-J traces to original F traces with charged clock, a witnessed NO on original F cannot be converted to a witnessed NO on J without producing a valid augmented assignment. Its existence under the external promise g is satisfiable is insufficient. Thus forcing the hard family by raw-query conjunction is not a general proof-normalization technique; it assumes precisely the missing hard-witness transport. Disjunctive padding instead loses the requirement that every witness reveal g. This is a concrete same-key proof interface obstruction, not a generic arbitrary source-equivalence barrier.

Likewise L1322's negative-assumption conditional record-totality proof cannot simply be assumed for the above hard F* and e*. If a fixed PV proof of

    ∀s [B(s) ∧ ∀w ¬V(g(a_s),w) -> ∃z R(e_s,u_s,g(a_s),z)]

has B true for infinitely many actual m∈I with s FP or fixed T_iter-computable there, Herbrand alternatives would either supply a verified g witness in fixed T_iter, prohibited, or an honest record in that resource bound. The actual code's NO timeout length, or valid YES witness projection, excludes the latter too. Equivalently in the standard universal expanded hull, at any guard B true and the exact parameters e*,u*,F*, the antecedent holds but consequent fails. This sharpens the source-proof target in the hard branch: a proposed negative-assumption proof for this designated all-program search code cannot establish the absent record. It does not say such proofs are impossible for all other native codes or for a particular hypothetical ordinary proof's actual failures.

## What is and is not accomplished

The hard branch gives an actual T_iter-power hard anchor, and an internally universal positive acceptance code with genuine original terminal traces at every represented positive key. Its two-sided totality failure is exact, tied to literal physical record length or hidden witness exposure. Recovering or adding all negative records while preserving a consistent model that witnesses D remains the missing step. No new computational conjecture added, no general claim that ¬HALF-GAP entails ordinary PV1 nonproof, no change to original Q or actual compiler interfaces. No remote changes.

## Verification

Fresh pinned Lean 4.26.0 replay of HardHull.lean: three axiom-free support declarations. They check the abstract positive record adapter, absence of represented R when YES projects a missing witness and NO has excluded length, and witness transport obstruction. No formalization of ultrapowers, fixed T_iter function closure, actual native dovetail code/record packing, or full bounded-arithmetic independence is claimed. See lean.log.
