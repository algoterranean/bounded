# ATG Cycle 1128 — internal trace construction in textbook PV₁

## Result and scope

Cycle 1123 isolated three finite-degree interfaces for transferring the fixed-clock SAT lower bound to ordinary bounded arithmetic: F_s (literal failure record), N (native CNF adapter), and W_s (compiled decision wrapper). Cycle 1124 verified standard-model trace construction; that alone does not imply its object-theoretic totality. This cycle gives an internal mathematical construction of F_s for every **fixed standard** search exponent s, by sharply bounded safe bit recursion. It also starts direct state-table embedding toward W_s.

This does not establish the nonprovability of L_s in textbook PV₁, and does not establish independence of conventional P=NP under P≠NP alone. The mathematical argument invokes a published bounded-arithmetic lemma; Lean checks below are supporting standard-model arithmetic and literal machine calculations, not a syntactic PV₁ derivation of the new theorem. Neither object-calculus completeness nor native CNF adapter/wrapper correctness is asserted.

## 1. The actual recursion principle

E. Jeřábek, *The strength of sharply bounded induction*, [author manuscript](https://users.math.cas.cz/~jerabek/papers/t02.pdf), Definitions 2.1, 2.2, 4.1; Lemmas 3.2–3.3, 4.2; Theorem 4.8. Lemma 4.2 permits the recursive construction of a bounded-length word w with bit(i,w) iff φ(i,w,parameters), where φ is sharply bounded and all references to w occur in guards t>i ∧ bit(t,w), t independent of w. It gives a unique word of length at most the length of the bounding term. Its proof is in T₂⁰(MSP); the PV₁ presentation is the appropriate definitional extension. For nonrecursive bit comprehension, φ need not mention w at all.

This permits generating an entire time-space diagram, not merely an individual local transition, provided the bit order is arranged to conform to the guard. All polynomial exponents below are fixed external integers. No exponentiation with a nonstandard exponent is invoked.

## 2. Native search rectangle

Use the exact two-work-tape search representation in the pinned Paper I source and its literal dynamic/rank formulas, not an arbitrary replacement machine. E is the marked machine body, F a canonical marked raw CNF input, n=|F|-1. T=(n+2)^s. Choose the first usable positive unary header q below the marker, or q=1 when no such header exists. This is a sharply bounded first-position selection; q≤|E|+1. Put b=|q+1|. The rank area consists of q+2 rows of b bits representing 0 through q+1 in MSB-first order.

The literal valid-code test requires the usable header, length q+1+36q(b+12)+1, matching destination rank for each row, and all six two-bit actions legal (not 11). Choose the legal branch by this test itself. This avoids relying on an unproved arbitrary-model equivalence with the standard Lean parser. Rank rows can be made by independent bit comprehension; their literal increment formula is verified by the binary carry rule, with final leading bit as required.

Define R=(q+2)b and w=q+2+n+2+8(T+1). A dynamic row i begins at R+iw. It contains one-hot state q+2, input head n+2, two work heads T+1 each, two tapes of T+1 two-bit trits, a one-hot output length T+1, and T+1 output bits with zeros past the output length. Packed length is ℓ=R+(T+1)w+1; the last bit is a marker. Each initial row has state, input head, tape heads and output length 0, blank cells and zero output.

The next-row bit predicate can be written as a sharply bounded formula using the previous row and rank prefix only:

* If the previous state is q or q+1, copy all its fields.
* Otherwise select the unique one-hot live state, input head and tape heads, and two legal scanned work trits. The scanned row is 36·state+9·input+3·work₀+work₁.
* Read the six fields in the selected code row at q+1+scan·(b+12), choose the unique destination by its rank bits, write exactly the scanned cells, update each head using the three move actions, and append zero or one output bit or none as specified by the output action.
* Clamp left moves at 0 and input right moves at n+1. The work heads and output length are at most i after i steps. Consequently a move or append at time i<T fits the next row. Output beyond its length remains zero.

For each bit of the next row, the predicate is a disjunction of the relevant field cases with bounded quantifiers over indices and the old unique selectors. It reads neither the current row nor a later row. For malformed rows this predicate remains a well-defined Boolean formula; induction establishes that such rows are never reached from the canonical initial row in the legal branch.

## 3. Reversal makes the published safe-recursion lemma applicable

Let A=ℓ-1 and rev(a)=A-a. If k<w, then R+iw+k < R+(i+1)w+j for every j<w. Thus rev(R+iw+k)>rev(R+(i+1)w+j). Every rank read likewise has strictly higher reverse address than every dynamic bit. Replace every bit(t,U) of the recursively generated U by t>i ∧ bit(t,U), using the current reversed index i. No other occurrence of U is needed. A marker bit is fixed directly and rank bits are independent of U. All quantifiers are sharply bounded: their indices are at most a fixed polynomial in |E|+|F|+2, including the rectangle size. Use a fixed smash/length term with sufficient length to dominate this polynomial; positions beyond ℓ are false. Row and field coordinates are recoverable using sharply bounded quotient/remainder searches with positive divisors.

By Lemma 4.2, the reversed word exists in the theory. Use independent bit comprehension to reverse its ℓ positions into the literal physical word Z, and set the final marker. In particular no reliance is placed on the length of U being exactly ℓ; leading zero bits do not change the fixed range of the reverse map.

Now ordinary sharply bounded induction on row number, with Z already present as a parameter, proves the row shape and the literal transition checks. The initial row and rank properties come from the independent comprehension; the induction step uses uniqueness of the old selectors, the arithmetic inequalities above, and the explicit field equations. This is not induction over an existential trace assertion. In the invalid-code branch build the literal repeated rejection state q+1 with initial heads, blank tape and no output, using nonrecursive bit comprehension; the invalid code formula and default-header choice are exactly the literal ones.

## 4. Extracting the failure record

Read the unique final output-length selector l and produce a marked output O by independent comprehension of its first l bits. The success flag is the final state q together with the *literal* ordinaryRawVerifierFormula(F,O). That formula is sharply bounded in the physical input/output lengths; it is applied directly rather than via the standard parser equivalence. Construct marked pair Y from a unary header of raw formula length n, separator, raw formula, candidate satisfying assignment, and marker. The projected formula is checked through the pair's bit equations. Metadata q,b,n,T,l,m lies below the actual lowerMetadataBound (|E|+|Y|+|Z|+2)^(s+2). If F has a supplied verified assignment but outputSuccessful is false, this data instantiates the literal OriginalLower(s) failure record. This includes accepting computations with bad assignments, not only machine rejection. An invalid code rejects automatically; empty CNF with empty satisfying assignment gives a counterexample.

Hence the F_s record-totality argument is available mathematically in textbook PV₁ for each fixed s. The proof is a bounded-existence statement; it does not need to identify a particular pre-existing PV function symbol with a standard-model trace routine. A witness-generating PV term could alternatively be obtained via the usual bounded witnessing/conservation results after an appropriate S₂¹ proof. A fully checked object-syntax implementation of the guarded formula remains future Lean work.

## 5. Remaining interfaces, and a concrete W_s path

N: Jan Pich, *Complexity theory in feasible mathematics*, [author paper](https://www.karlin.mff.cuni.cz/~pich/pcpba.pdf), Theorems 3.1 and 4.1, gives feasible Cook–Levin inside PV₁. Match its encoding to the literal raw CNF verifier by dense unary variable naming and Tseitin clauses for AND, OR, NOT, constants, and a unit output clause, together with the internally evaluated topological circuit assignment and projection. The existence of a standard Cook–Levin reduction alone does not prove this exact native grammar interface. This is a separate obligation.

W_s: rather than interpret variable code E at each simulation step, embed its native 36-row search table into the physical 972-row decision table. The first two tapes carry the original data; a third tape appends output; a fourth carries a unary time counter; the fifth is scratch. For each source row there are 27 extensions of the scanned trits. With clock symbol 1, copy the source actions on the first two tapes and input, copy the output action into a third-tape write/move, advance the clock, and preserve scratch. Otherwise reject. In a complete wrapper, terminal targets are relocated to verification/rejection phases. The fixed exponent s permits an explicit unary clock macro producing T=(n+2)^s marks, independent of q. The verified standard clock bound in the earlier project is (n+2)^(2s+4). The verifier macro must delimit and rewind output, reset/clear clock and scratch, and scan raw unary names and signed clauses, compare the output assignment width exactly, and check clauses including the empty cases. The physical time bound should be polynomial in n with exponent depending only on s, not E. This is a plausible direct compilation, not an assertion of an already proven W_s object theorem. In addition to physical code serialization and relocation, macro correctness and clock/space bounds must be proved internally. The attached phase fragment intentionally excludes the macros.

The completed F_s interface removes one concrete obligation from the textbook-PV₁ transfer argument of Cycle 1123. N and W_s still stand between that argument and its full application to the natural conventional SAT sentence. Even completing all three would not by itself show the needed lower-bound nonproof from the sole assumption P≠NP.

## 6. Reproducibility

The pinned upstream PaperI.lean is provided for exact reference to the Native semantics. The additional Lean file SafeNativeLayout1128.lean verifies the actual numerical layout, guarded read addresses, metadata bound and unit head/output moves over standard naturals. Build with Lean 4.26.0, e.g.

    lean -o PaperI.olean PaperI.lean
    lean -o SafeNativeLayout1128.olean SafeNativeLayout1128.lean
    LEAN_PATH=. lean -o DirectPhase1128.olean DirectPhase1128.lean

See the accompanying logs and checksums for the completed declarations. These checks supplement, rather than substitute for, the mathematical proof in sections 1–4.
