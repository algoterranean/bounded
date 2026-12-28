# ATG Cycle 1187 — literal self-forecasting, restricted all-round theorem and succinct native SAT barrier

## Summary
The full first-terminal trace is a genuine resource in the KPT learner game for conventional D_mag. We establish (i) a causal obstruction to materializing one's own eventual actual trace before deciding; (ii) no winning learner of any fixed round count if its output grows only within a precise compressed-history exponent budget; and (iii) satisfiability of succinctly described raw native CNFs is NEXP-complete despite unary variable names. This rules out a universal polynomial-size satisfiability-preserving compression of these formulas into ordinary SAT or any NP-verifiable representation. Restricted proof-strategy and compression results, not general PV1 independence.

## 1. Exact causal obstruction
The original C1171 reparametrization retains the genuine clock rectangle, actual first-terminal computation and positive witness. Review the pinned PaperI.Native.packTrace_length and packedClock_length (same source in C1130): for decision machine of q states, raw input length n and actual elapsed t, the full marked trace word has length
  Zlen=(q+2)*width(q)+(t+1)*(q+2+n+2+15*(t+1))+1
and the clock rectangle length Wlen=(d+1)*(t+1)+1. The coefficient 15 comes from five work head arrays and two bits per cell on each of five work tapes. In particular Zlen>=15(t+1)^2. A five-work-tape native machine starting at the origins can reach at most 5(t+1) work cells by its t-th transition; trits use at most two bits each. It cannot write or hold an explicit fresh record of its entire eventual actual execution on those tapes by terminal choice: writable capacity <=10(t+1)<Zlen. For d>=10 even Wlen exceeds capacity. A contiguous marked record also requires reaching the distant marker. This is a physical causality/size obstruction to explicit self-materialization, not an information bound on compressed traces; input and code are read-only, external teachers can produce records after termination, and shared/sparse/on-demand representations are different.

Consequently the proposal 'predict the later learner by constructing the actual NO record of this very run, then change to YES if a later witness emerges' cannot materialize that record during the run. Simulating learner on an alternate trace does not solve it: future behavior can depend on checking genuine Q_mag record validity. A black-box learner may return the previously withheld valid assignment only if it sees a valid NO history, and dummy data otherwise. Two such black-box continuation functions can agree on all fake histories while differing on the genuine one. Inspecting the learner source or using a restricted projection is different; no impossibility theorem here about arbitrary clever forecasting.

No obfuscation hypothesis used: standard functional iO does not identify programs on which output changes, and an actual native trace exposes intermediate configurations. Encrypting a computation does not by itself construct a valid alternate history or provide a hidden decryption mechanism.

## 2. Quantitative restricted all-round obstruction
Use C1171 magnitude outer degree (compact binary d, with original actual rows recovered from supplied rectangle). Fix r rounds of polynomial-sized batches. Let A be ordinary native exhaustive decision solver, independent of d if desired. It solves all true raw CNF instances with elapsed <=2^{a sqrt(n)} poly(n), via distinct-name bound and actual unary syntax (C1186). For prefix n <= (d log d/(4a))^2, large d gives terminal within inclusive clock (n+2)^d. Teacher independently constructs a satisfying assignment for YES and supplies literal genuine trace/clock records after each call. True NO cannot be contradicted by any candidate witness.

Let B_j be cumulative length of formula/assignment queries through j batches, augmented by binary degree and fixed metadata (at least log(d+2)+2). Suppose on genuine truthful transcripts of A the learner has B_1 <= poly(log d), and for fixed C, alpha>=0, beta>=1,
  B_{j+1} <= C d^alpha B_j^beta
for j<r. This restricts actual output growth, not general polynomial time on explicit record length. Inductively,
  B_r <= d^{alpha G_beta(r-1)} (log d)^{O(1)}
where G_beta(k)=1+beta+...+beta^{k-1}, G_beta(0)=0. The recurrence for fixed r and real alpha,beta is elementary; Lean checks integer multiplicative formulation.

If alpha G_beta(r-1)<2, B_r=o(d^2) and all queries lie inside protected prefix. Induction across rounds: truthful replies exist first, then growth hypothesis applies to that actual history. Every Q_mag answered truthfully; learner cannot win. In particular any fixed-round learner factoring through polynomial-size compressed response projections in query lengths and log d has alpha=0 and cannot win. Examples: using only verdicts, positive assignments, numerical elapsed time in binary, and bounded sparse initial configuration samples, while operating polynomially in projected data. More general random access to actual bits allowed if total output obeys recurrence. A polynomial-time computation on entire explicit trace need not obey it; even knowing binary length may cause large output if runtime isn't bounded in compressed size.

This improves the two-round obstruction only for a specified class of learners, not general KPT witnesses. Any normalization proving all strategies fit this budget would contradict such a proof. C1171's separate width argument shows that a winner necessarily causes a >epsilon*d distinct-variable reversal, corresponding to raw length Omega(d^2). New theorem gives compositional exponent budget across arbitrary fixed rounds.

## 3. NEXP-completeness of succinct unary-name native SAT
Take standard NEXP-complete succinct 3SAT in clause-index form: a polynomial-size circuit C on binary clause index returns three variable indices i,j,k in {0,...,M}, each with sign; binary J determines number of clauses, padded with tautologies as needed. This is usual succinct tableau encoding (sources below). Reduce to a circuit that on binary *bit position* returns bit of a single genuine marked raw formula in the project's unary-stroke syntax.

Native raw tokens are clause opener 0, closer 1, signs 2/3, positive stroke 4 repeated i+1 times for index i, terminator 5; each token a three-bit field. A triple has 11+i+j+k tokens. Direct concatenation is problematic because clause blocks have variable length and extracting a raw bit would require a cumulative sum over exponentially many clauses. Fix with a local padding identity:

For each original triple T, write TWO copies of T followed by THREE tautological two-literal clauses, one for each index u in T on complementary index M-u: (x_(M-u) OR NOT x_(M-u)). Complement indices remain in same variable domain. The block has exactly
  2(11+i+j+k) + sum_{u in {i,j,k}} [8+2(M-u)] = 6M+46
tokens irrespective of indices/signs, satisfied iff original triple satisfied. No new logical restriction. Canonical assignment width is largest referenced index+1; original witnesses can be restricted/padded with zeros as appropriate.

Concatenate J equal-size blocks, encode tokens in three bits, append genuine marker. Length 3(6M+46)J+1 has polynomially short binary representation. Given binary position p, determine marker versus content, divide by 3(6M+46) to identify clause index, use C to get triple, subtract at most five block-section lengths and at most three literal lengths to select exact token and bit field. All arithmetic polynomial in succinct input length; deterministic polynomial-time procedure on random-access request hence uniformly constructible polynomial-size circuit. No expansion of exponentially long unary name. Python reference implements expanded and random-access views, checks all positions for small M and queries boundaries with 256-bit M without expansion.

Thus succinct native raw SAT is NEXP-hard and in NEXP by full decompression then guessing/verifying genuine assignment. Since NP != NEXP by nondeterministic time hierarchy, a deterministic polynomial-time map from arbitrary such circuit descriptions to explicit polynomial-size equisatisfiable SAT instances is impossible. Same for uniformly computed polynomial-size target instance in any NP problem, e.g. ATG encoding with polynomial-size NP-verifiable witness certificates. This is universal uniform compression; it neither forbids special structured subclasses nor makes a nonuniform circuit-size lower-bound claim. Does not show a particular proof-extracted learner produces NEXP-complete queries: strategy-specific normalization remains meaningful even though universal compression fails.

## 4. Status
Unrestricted PV1 proof could use the entire literal history, not projected interface. Neither forecasting by fake records nor generic compression enough. Need property of actual proof-extracted learners beyond ordinary polynomial runtime, or a separate noninitial-model construction. C1185 fixed-degree equality of provability and C1186 compact diagonal remain subject to native object-calculus audit. No bare P!=NP or unconditional conventional independence proof.

Sources:
- Actual PaperI.lean from pinned snapshot and C1130 archive, wireCodec_size, packedCodec_size, packTrace_length, packedClock_length.
- C1171 and C1186 project archive notes.
- Ryan Williams, Non-Uniform ACC Circuit Lower Bounds, https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf , succinct 3SAT hardness.
- Ji et al., NEEXP subset MIP*, https://www.cs.utexas.edu/~wright/papers/neexp.pdf , appendix discussion of Papadimitriou clause-index succinct encoding.
- Standard nondeterministic time hierarchy. No novelty claim for general succinct 3SAT completeness; exact unary-token padding conversion is the project-level construction.

Verification: 7 Lean declarations, no sorryAx; 704,732 finite Python trace arithmetic, recurrence, random-access positions and satisfiability controls. Full circuit synthesis and NEXP reduction are mathematical, not entirely Lean-formalized complexity theorem.
