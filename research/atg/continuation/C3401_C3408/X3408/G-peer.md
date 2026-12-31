# Independent peer audit G3406

All five final source/log SHA entries pass. Fresh pinned Lean 4.26
standalone replay has three principal checks, one axiom-free, no
sorryAx. Exact native control stdout matches: 29 actual formula
families, 154 native Val checks, 285,896 complete affine hash trials,
80,089 unique fibers, 66 coherent bit queries, 29 actual Q.

Primary source independently inspected: Dermer–Shaltiel, CCC 2026,
Theorem 4 and Definitions 1–2,
https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.18/LIPIcs.CCC.2026.18.html#Theorem4 .
The actual assumption is one fixed E language with a fixed
exponential size lower bound against nondeterministic circuits at
all sufficiently large lengths. Under it the cited theorem supplies
logarithmic-seed s-bit pseudorandom generators for size-s ND
circuits with **two-sided additive** error 1/s and polynomial(s)
computation; this is standard NW-style explicit uniform construction,
not ordinary cryptographic PRG security or a one-sided multiplicative
bound. The theorem is exactly what the isolation argument needs.

For each actual nonempty finite witness set W at fixed compact
input, k=ceil(log |W|)+1 gives 1/4<lambda≤1/2. Independent uniform
affine rows give pairwise independence, and the pointwise
Z ≤ 1_{Z=1}+Z(Z−1) yields unique probability ≥lambda−lambda²≥1/8.
Both Z≥1 and Z≥2 are legitimate ND circuits (guess one/two
distinct actual verified witnesses), so the difference of their
acceptance probabilities under the same PRG yields unique
probability ≥1/8−2/s>0. Crucially no claim that exact uniqueness
itself is NP and no need for multiplicative/exponentially tiny PRG
error. Circuit size s chosen to cover hash data and full actual
verification cost; padded generator outputs unused bits harmless.

The single NE compact mode language has ordinary polynomial-length
coding of all parameters including binary k,j and O(log s)-bit seed.
The witness and verifier may be exponential in compact input,
but both are physically charged within NE's actual single-exponential
bound. The long hash is generated explicitly in that bound, not
treated as free. Under E=NE one fixed deterministic E decider
answers whether 1 or ≥2 witnesses exist and the existential chosen
witness-bit question; after checking uniqueness, all bit answers
refer necessarily to one actual assignment. Polynomially many
choices in s and witness bits preserve single exponential total
cost. No exponentially long adaptive prefix is submitted to an
E decider. The same argument works for the fixed generic capped
generator of actual historical raw formulas and Val. This is a
legitimate reduction of the earlier full-witness-provider premise
to two named assumptions. It is not a reduction from E=NE alone,
and neither assumption pair's truth nor compatibility with P≠NP
is established. No consensus claim.

The finite-source transfer to signed D retains G3390/ROOT3391's
same-literal code generation and actual receipts: Context(i) depends
only on earlier actual replies, Search(i) computes a full selected
Val witness by the new provider, and an exact same-code run on an
earlier queried F_j stops at its first match ≤j. This strictly
acyclic dependency is sufficient for a finite standard cost bound.
Sign on repeated literal F is ambient truth and the YES assignment
does not alter the deterministic run. Actual full records remain
polynomial in d at these finite stages, eventually below 2^d
elapsed clock cap; no extra paid predicate. A universal Herbrand
proof of negative D would fail on this finite source, and P≠NP
separately rules out positive D proof by soundness. This is
conditional independence of the original conventional D in the
stated universal theory, assuming the external exact standard
compiler/extraction, not a new all-model native Lean theorem and
not a transfer to full S₂¹ or PA. Earlier R1531/A1542/ROOT1543
provider route overlap is properly stated. No mathematical blocker
within the claimed scope.
