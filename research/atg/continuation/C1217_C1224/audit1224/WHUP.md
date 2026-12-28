# A1224.1 — independent cross-audit of Cycle 1218's WHUP counterexample

**Result.** The literal Hypotheses 4.11 and 4.14 in Carmosino–Grosser's *Student-Teacher Constructive Separations and (Un)Provability in Bounded Arithmetic: Witnessing the Gap* have a counterexample by a uniform diagonal schema. This audit covers the printed general hypotheses, not a narrower conjecture restricted to their high-K schema, nor their unconditional theorem statements.

## Exact sources checked

- Revised ECCC TR25-045, Revision 1, 12 April 2025, printed page 22 (PDF page 23): https://eccc.weizmann.ac.il/report/2025/045/revision/1/download/#page=23 . Direct PDF retrieval returned HTTP 503, but a targeted search indexed the full text of Definition 4.13 and Hypotheses 4.11 and 4.14 from that revision. The full mathematical quantifier and syntax conditions match the author PDF.
- Author PDF dated 16 November 2024, https://marco.ntime.org/whups.pdf , Section 4.4, lines 1438–1492; §2.4–2.5, Lemma 2.12 explicitly introduces universal Run with paddable one-tape TM encodings. The paper explicitly says numeric arguments are passed in unary in two-sorted FP, and absolute witnesses receive c not n^c.
- Revised PDF page24 confirms Hypothesis 4.16 (different oracle conclusion). This audit does NOT refute it merely by refuting finite-candidate VPV hypotheses.

## General-index negative-only variant (strongest cross-reviewed)

Fix canonical marked binary string encodings B(n), B(i) of natural numbers. Fix an FP decomposer D(B(n)) that recognizes an arbitrary self-delimited finite one-tape program P after a leading one in the binary representation, ignoring a padding suffix; invalid strings decode to a fixed default program. Thus for every P and minimum N, there are arbitrarily large n>=N with D(B(n))=P. It is a string-valued PV function; input n numerical unary is not a restriction on forming its binary string, which takes polynomial time. Fix canonical pairing of strings. Let norm(n,W) return the first n binary tape bits of W (zero-extend if absent), followed by marker one at index n. This always has length n+1 in the two-sorted language, regardless of leading/trailing zero conventions. Define

  R(n,i,p) := norm(n,Run(D(B(n)), Pair(B(n), B(i)), p)).

Use the following matrix:
  ψ(n,p,X,Y) := (|X|=n+1) ∧ ∀i<n [(Y=B(i)) → X≠R(n,i,p)].

This uses only bounded number quantifiers with open VPV equality; it is Σ^B_0(VPV), and each appearance of p is the time bound argument of the single allowed Run term shape, where R is merely an abbreviation expanded in the formula. In particular all run-output tests are **negative equalities**. No free numeric-to-unbounded-index conversion from arbitrary Y is needed: instead quantify over i<n and compare Y with canonical B(i).

Let t(n)=n+2, fix n0=1. For arbitrary n,p, use the VPV function W(n,p) whose length is n+1, marker at n, bit j<n equal to the opposite of bit j of R(n,j,p). This function is FP in unary n,p because n bounded row computations are executed on clock p, with overall polynomial time in n+p. Its PV bit-definition gives X≠R(n,i,p) for every i<n at bit i. (Equivalently use basic bounded bit comprehension with the fixed Run and normalizer symbols.) Thus a fixed VPV proof proves
  ∀n∀p [n>1 -> ∃X (|X|<t(n) ∧ ∀Y ψ(n,p,X,Y))].
Substitution p:=n^c yields every schema instance, and the number of inference lines is independent of c; the term n^c can grow syntactically without adding inference steps. This meets BOTH the printed H4.14 schema constraint and H4.11 uniform-linecount premise.

Suppose there are r fixed absolute VPV candidate functions F_i as in H4.14. For every n>=r, assign Y_j=B(j−1), for j=1..r. For a fixed chosen c, program P_c, on own encoded n and designated index i<r, computes
  C_i(n,c)=F_{i+1}(n,c,B(0),...,B(i−1)).
It writes the first n bits of C_i if its length is n+1 (then its final bit necessarily equals one), otherwise writes any n-bit string. For i>=r output zero; invalid candidate lengths already falsify ψ. Then enter a stationary output-preserving final loop (or ordinary halting if Run's convention is persistent). The finite candidate list and r are hardwired into the algorithm, and c is embedded by a standard compiler. Decode binary n into unary if needed; a simple generation of n unary symbols costs polynomial in n. Generate unary c as needed. The time, including uniform interpretation overhead of fixed code algorithms, proof-independent pairing, output cleanup and one-tape simulation, is bounded by A(n+c+log n+2)^k for fixed A,k not depending on c (c is data, not a runtime exponent of any candidate). Choose a c in the hypothesized infinite set exceeding k by enough fixed slack; choose arbitrarily large padded n with D(B(n))=P_c and n>=c,r,n0. Program code length is bounded by log n and simulation overhead polynomial. Ensure actual output has been fully written and is stationary before n^c steps. There is no recursive self-reference: P_c receives n as input, rather than needing to compute its own code. The external choice of n containing P_c's code is legal.

For i=0..r−1, either |C_i|≠n+1, already falsifying ψ, or R(n,i,n^c)=C_i by construction. In the latter case Y_{i+1}=B(i) supplies the explicit violating index. Hence every disjunct in the hypothesized universally quantified F_i witnessing conclusion is false at this standard assignment and n,c. Standard VPV soundness contradicts its alleged proof. This applies to every fixed finite family of candidate functions, for every sufficiently large c, even before requiring VPV provability of their correctness. It therefore refutes H4.14 (infinitely many c) and H4.11 (all c) as printed.

## Other variants checked

1. A simpler equality schema with dummy Y can use X=norm(n,Run(M,B(n),p)), where fixed M parses and executes the program encoded in n. The same uniform witness term works; choose P_c that writes one of r+1 marker-normalized strings distinct from all F_i(n,c,empty,...). This also refutes both broad hypotheses, but the negative-only indexed variant avoids reliance on equality rather than avoidance.
2. An alternative dummy-Y negative-only schema has Run output n explicit n-bit blocks. Assert X differs from each normalized block. A diagonal witness makes bit j the complement of block j's j-th bit. Then P_c writes each normalized absolute candidate into distinct blocks, and outputs n² bits, which still fits fixed polynomial time. Indexed version above needs only n-bit program output on each queried index.

## Caveats
- VPV bit-manipulation facts here have direct standard textbook proofs as bounded comprehension or FP defining equations. No fresh complete object-calculus formalization was run; Run portability and exact stationary tape conventions are as in Lemma2.12 and ordinary universal simulation. A stationary self-loop can replace halting to eliminate uncertainty about how later time steps treat final tape.
- This result is independent of P=NP/P≠NP and does not settle the high-K-specific conjecture or yield PV1 SAT independence. A narrower statement would require a different, meaningful restriction beyond runtime-variable location or negative polarity alone, e.g., restrictions on the candidate-execution source and its dependence on n.
- It is not a blanket refutation of KPT witnessing, which fixes one exponent at a time and allows the extracted terms to have degree depending on that exponent.
- The authors' H4.16 has a polynomially-many-round oracle (different conclusion). Do not infer its falsity from finite-family diagonalization without a separate argument.
