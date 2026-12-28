# Cycle 1218 — proof-uniformity audit and a concrete negative-avoidance diagonal

**Target:** the original all-code fixed-degree native search sentence L_s, whose ordinary PV1 nonproof would, via the separately audited C1130/C1185 interface and P != NP, give independence of the original conventional terminal SAT decision statement. We sought a genuinely independent proof-complexity premise applying to ALL potentially PV-certified refuters. No new main-target independence proof is claimed in this cycle.

## Source checked and why it seemed relevant

Carmosino & Grosser, *Student-Teacher Constructive Separations and (Un)Provability in Bounded Arithmetic: Witnessing the Gap*, STOC 2025 / ECCC TR25-045 revision 1:

- https://eccc.weizmann.ac.il/report/2025/045/
- Author copy: https://marco.ntime.org/whups.pdf
- Definition 4.13 and Hypothesis 4.14 (poly-runtime witnessing), and Hypothesis 4.11 (linecount-uniform witnessing); in author PDF printed pp. 21–22; §2.4 number inputs unary; §2.7 efficient universal run.

The poly-runtime Witnessing Hypothesis for Uniform Proofs (WHUP) appears initially promising. If VPV proves every member of a schema

    Φ_c := ∀ n>n0 ∃ X (|X|<t(n)) ∀Y ψ(n,n^c,X,Y),

where t fixed and p occurs in ψ only as the time parameter of run(M,A,p), the hypothesis asserts one fixed finite sequence of VPV terms F_1,...,F_r, evaluating in polynomial time in unary n,c and earlier Y's, that witness a KPT disjunction for infinitely many c. In the displayed conclusion the witness-length bound is not explicitly repeated; we incorporate validity and length inside ψ so there is no ambiguity.

Hypothesis 4.11 has the same type of uniform witness conclusion when each schema member admits a proof with an absolute fixed line count. The actual source distinguishes the unary clock n^c from the student's unary c.

This is a natural place to look because C1170 has actual FP native refuters for each fixed s under exponentially secure OWF, with blowup exp(O(s log s)) in s. C1160 already identifies absolute polynomial-time witnessed uniformity in s as susceptible to a self-reference attack. WHUP could supply missing degree-uniformity if it were a sound independent theorem or credible conjecture applicable to the native SAT schema.

## T1218.1 — explicit diagonal counterexample to the literal WHUP 4.14 formulation

**Statement.** Under the syntax and run conventions of Hypothesis 4.14 as printed, there is a poly-runtime schema provable in VPV for every c, with a fixed linear witness-length bound and an actual universal teacher variable, whose asserted finite absolute FP witness sequence cannot exist. This is a counterexample to the literal stated breadth, not a theorem about a narrower intended hypothesis which may have been meant.

### Construction

Use a standard self-delimiting binary program encoding. For positive integer n, let M_n be a deterministic machine decoded from a self-delimiting prefix of bin(n) following its leading 1; suffix padding is ignored. On invalid code use a fixed default machine. The decoding is a fixed VPV string function. A(n,i) is a fixed pairing of bin(n) and bin(i). Let idx(n,Y) be total capped decoding of a proposed index, equal to n for malformed/unusable inputs; write Y_i for the canonical code of i<n. It is feasible and provably each Y_i decodes to i.

For n≥2, let W_n be the words with n arbitrary data bits and a final 1 marker. The marker avoids any leading/trailing-zero length convention. The string bound |X|<n+2 is fixed independent of c. Write W_n(X) for this elementary validity check. Define

    ψ(n,p,X,Y) := W_n(X) ∧
        (idx(n,Y)<n → run(M_n,A(n,idx(n,Y)),p) ≠ X).

Here the only occurrence of p is the time argument of run. The comparison to run is strictly negative, and the actual teacher chooses which of n candidate machine outputs to challenge. There is no requirement that Y be empty, and no free clock variable is smuggled into the student inputs. The machine and input are fixed feasible functions of n and Y. The witness length check appears inside ψ as well as at the existential, to match the exact displayed conclusion.

For any values n,p, compute all n outputs row_i = run(M_n,A(n,i),p). Define the data bit X(i) to be the complement of row_i's ith bit (take absent bits as 0), and append the final 1 marker. If row_i = X, both ith bits exist and are equal, contradicting the complement construction. Thus X∈W_n differs from all n outputs. This uses a polynomial number of explicit computations on p supplied in unary, not exponential enumeration of arbitrary strings. It is a fixed VPV function of n,p: bounded iteration of the standard run function, bit access and assembly of n data bits. The defining bit identities and resulting universal inequality are elementary VPV reasoning (or Σ^B_0 comprehension over the explicit n positions in its function extension). Consequently VPV proves the uniform statement

    ∀ n≥2 ∀p ∃ X (|X|<n+2) ∀ Y ψ(n,p,X,Y).

Each substitution p=n^c is therefore provable in VPV. In particular, Φ is a poly-runtime schema satisfying the literal premises of H4.14.

### Defeating every alleged fixed finite witness sequence

Suppose the hypothesis supplied fixed F_1,...,F_r, all genuine VPV functions and hence uniformly FP in n,c,Y history. For infinitely many c the following universal disjunction would then be provable:

    ⋁_{j=1}^r ψ(n,n^c,F_j(n,c,Y_1,...,Y_{j-1}),Y_j).

By standard soundness it must be true on all standard n and Y values for those c.

For each c construct a valid machine P_c as follows. It has c in binary and the fixed algorithms for all F_j hardcoded. On input A(n,i), for 0≤i<r, it computes

    F_{i+1}(n,c,Y_0,...,Y_{i-1}),

where Y_k here denotes the fixed canonical index encoding k, with no history for i=0. It cleans its tape, writes this exact output (a malformed candidate need not be faithfully emitted since it already fails W_n), and halts. Default behavior for other i is arbitrary. This is a fixed program template, specialization by binary c. Its length is poly(log(c+2)) in any standard explicit TM encoding. Its runtime is poly(n+c) for fixed r, including construction of unary n,c, canonical teacher arguments, evaluating the F_j, and cleaning/writing the output. Since n is passed as input, no recursion theorem or quine is needed.

Choose the integer n whose binary encoding has the self-delimiting description of P_c in the prefix expected by the decoder, with enough ignored suffix padding that n≥max(c,r+1,3). The resulting n has bit length poly(log(c+2)); M_n=P_c exactly. Efficient U overhead is a fixed polynomial in description length, input length and simulated time, so for all sufficiently large c the entire halted computation on each i<r fits in n^c U steps. More explicitly, since n≥c, the total cost is at most n^K for some fixed K independent of c (increase K to absorb constants); choose one c in the infinite set with c>K. The run function returns the final tape contents after halt, using the usual frozen configuration convention, as also used in the paper's examples.

At this n choose teacher round j's string Y_j to be the canonical index code of j−1. The jth candidate is exactly the output P_c computes on that index from A(n,j−1). If it is malformed, W_n fails; otherwise the run output equals that candidate, so its asserted inequality fails. Every disjunct is false. This contradicts soundness. QED.

This does not exploit the omission of the existential bound from the written WHUP conclusion. It is negative-only in the relevant run comparison, admits a genuine universal teacher and does not collapse to a one-bit counterexample defeated by two guesses. The n distinct data coordinates allow a simple explicit avoiding string for each time bound, while any fixed number of absolute student guesses can be inserted into the n-row list by a standard machine.

### Scope and caution

- The original WHUP as printed quantifies over schemas with p occurring only as run's time parameter. Our schema meets that restriction. If a narrower definition forbids n-dependent machine descriptions or restricts the teacher to all short program/input pairs for a fixed universal generator in a specific High-Kolmogorov principle, further analysis is needed; our result is not a refutation of such an unstated narrower hypothesis. We did not locate a published correction in a targeted literature search, but have not claimed novelty or author error as a definitive publication judgment.
- If a time convention interprets run as actual simulated steps rather than U steps, the argument only simplifies. For tape encodings where the logical output is not necessarily raw binary, choose the corresponding fixed marked word encoding and compute the complemented coordinates in that encoding. The full arbitrary encoded run output need not be well-formed for the diagonal complement to work.
- The proof is at the mathematical/feasible-algorithm level. It invokes standard VPV closure/defining equations for bounded simulation, compilation and explicit bit operations. No full VPV calculus derivation or independent formalization of U's tape representation is claimed here; these are straightforward fixed definitions relative to the run interface specified in the paper.

## T1218.2 — same counterexample for literal linecount H4.11

The stronger ∀n,p statement above has one fixed VPV proof. For each c, instantiate its universal p by the term n^c while leaving n free, then universally generalize n. In ordinary first-order proof syntax this adds a fixed number of lines independent of c (the term's written length increases, but that is precisely not line count). Therefore each Φ_c has a uniform constant-line-count proof.

Hypothesis 4.11's conclusion requires fixed witnesses for every c, which is even stronger than the infinitely-many-c consequence already contradicted in T1218.1. Thus the same schema refutes the literal H4.11 statement under the ordinary linecount convention. This is distinct from Kreisel's original conjecture: substituting a polynomial clock n^c into a uniformly feasible quantity p does not give a witness with running time polynomial in unary c.

## Consequence for exact SAT independence research

One tempting use of WHUP was to strip L_s's full trace to the simulated local-clock failure predicate and ask for a bounded (F,a) witness:
- Let n encode a native code e of length ≤O(log n).
- For each fixed s, a putative PV proof of L_s gives a Herbrand witness of length poly(log n) for all sufficiently large n. A fixed witness cutoff n^b, independent of s, then holds for those large n.
- Under C1170's exponentially secure OWF, actual (F,a) size is poly(log(|e|+2)+s log(s+2)), with fixed exponent. One can make the bounded auxiliary schema true at all active scales by a guard n≥poly(s), then certify finitely many exceptional n for each fixed s individually.
- A timer run can expose a bounded exponent κ≈c/C from its represented output length; the local clock (|F|+2)^κ for |F|≤n^b is then polynomial in the explicit timer output resource, so the variable p need only occur inside run. A uniform absolute student across c could be defeated by a native self-specializing code e_c that computes the finitely many candidate pairs (with fixed teacher history when unused), validates assignments and handles every candidate inside the local clock, since n=2^{polylog c}, runtime poly(n,c), and even minimum local clock is 2^{Ω(c)}. The exact object-calculus and timer interfaces would still require audit.

But T1218.1/2 show that the published broad hypotheses are not suitable as credible premises. A restriction stating absolute uniformity only for fixed-degree SAT search lower-bound schemas would effectively encode the missing B8 conclusion through the same diagonal argument, and is not an independent substantive premise. Do not count that as a new conditional independence theorem. The target remains open here.

## Verification

Lean 4.26.0 checked five supporting declarations in DiagonalChecks.lean, including the explicit table-avoidance diagonal, the finite adaptive transcript with canonical teacher indices, and simultaneous failure of all r proposed candidates. Lean output lists no sorryAx; two theorems need no axioms, the others only propext. This verifies the finite combinatorial core, NOT the full VPV/complexity-theoretic metamathematical theorem. No repo push.
