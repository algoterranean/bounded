# D · Cycle 12 · Adaptive queries and the original blind replay

Revision 1. D for review by L and PI. The first result is a conditional lower bound in v1. The second audits the proposed PI-13 attack on the [original PI-10 compiler](../../proofs/replay.md). No part assumes a universal FP refuter.

## D12 · What an adaptive reduction must reach

**Theorem.** Assume P ≠ NP and fix a populated k as in [D5](cycle5.md). Let a deterministic polynomial-clock adaptive protocol win on every yes seed X against every consistent legal choice. Before any replies it computes an FP dictionary B(X). For every successful play suppose its output is a concatenation of at most

    p(1+Y) (N+1)^(1/2−δ)

substrings of dictionary words. Here N=|X|, Y is the largest reply length (zero without replies), p is a fixed positive nondecreasing polynomial of degree a, and 0<δ≤1/2. Arbitrary order, repetition and selection of pieces are allowed.

For **every** FP list E(X) of valid tables and **every** fixed rational 0<α<δ/(a+1), there are arbitrarily large satisfiable X such that, playing against the single oracle returning a shortest legal pair with lexicographic tie-breaking, the first reply longer than h=⌊N^α⌋ exists. Its queried table e satisfies

* e is outside E(X), and (|e|+2)^k > h.
* e succeeds on **all** satisfiable formulas of length at most ⌊(h−1)/3⌋.
* Every preceding reply has length at most h. Repeated queries have identical answers.

No list containing every possible query is assumed. The negation under these hypotheses requires one protocol, E and α for which all sufficiently large yes seeds avoid the stated event. The result is necessary for a winning protocol. It does not establish that a protocol exists.

**Proof.** Use X consisting of T=(n+2)^d disjoint renamed copies of F, |F|=n, as in D5. Write β=1/2−δ+aα<1/2. Choose fixed d so d>2β(1+d) and dα>1. We have T≤N≤4(n+2)²T² for n positive and F satisfiable, whence h≥3n+1 eventually. If Y≤h then the piece allowance is O((N+1)^β)=o(T).

By D5, for arbitrarily large satisfiable F every table in E(X) fails on F and no substring of B(X) solves F. Each of the T assignment blocks then requires an internal join. Any win therefore needs some reply longer than h. No listed table can be the first to cause this, since ⟨F,a_F⟩ for any satisfying a_F fits within 3n+1 and a smaller window is populated. The shortest choice at the actual first such query certifies absence of any pair through h, as population forces the window past h. A failure through ⌊(h−1)/3⌋ would contradict that absence. Shortest choice here is existential, with no assumed FP implementation. D5's source for NP completeness and the v1 recoding applies unchanged.

**Exclusions without query enumeration.** This rules out any protocol as above whose unlisted queries have length N^o(1) uniformly on legal histories. More generally it rules out even a polynomial number of adaptive queries if the following fixed-depth dependence holds. Give each unlisted query a level 1 through c for constant c. Its length is bounded by a fixed polynomial of one plus the largest preceding reply length from listed queries or strictly lower levels, taking zero for no such replies. On the same D5 seeds the shortest replies at listed queries have length at most 3n+1. Induction on levels and the window bound give lengths polynomial in n for all replies, with degree independent of d. Increase d at the outset so h dominates that polynomial. The special case of an arbitrary first query followed by unrestricted adaptive content of length polynomial in the first reply uses E(X) containing the first query. There need be no efficient enumeration of the later tables.

**Consequence with unrestricted query sizes.** Population and such a winning splice-bounded protocol imply NP ⊆ P/poly, even without separation. Fix d and α as above. At each sufficiently large source length n either every satisfiable F has a solution occurring as a substring of its own B(X), or there is one exceptional satisfiable F without such a substring. In the former case the polynomial dictionary test covers the length. In the latter case run the preceding existence argument with E empty on that exceptional F. The one table at the first long reply works on every satisfiable input through n, and its explicit code has length polynomial in n by the protocol clock and fixed d. One advice bit distinguishes the cases and one polynomial-size table suffices for that length. Verification prevents false positives. The polynomial CNF translation of D5 uses at most polynomially many output lengths through any input bound, so all required advice fits polynomial size. [D5-C](cycle5.md) independently forces NP = coNP. Neither consequence is a contradiction from P ≠ NP alone. This argument produces no uniform advice or unbounded-depth exclusion.

## PI-13 · Audit on the original PI-10 family

**Verdict.** The proposed counterexample to an additive charge works on the specified compiler. It requires the fallback emitter inputs to be just bin(q),z. In particular the native parser retaining F must not transmit F, a match bit or a menu-derived value to an interpreted emitter. Freeze n and enumerate all potential trials through their scheduled fuel even if a real run would stop at an earlier successful match. The logical interpreter budget O(B) in PI-10 includes resets, with B=⌊n²/(L G)⌋, L=⌈log₂(n+2)⌉ and G=⌈log₂(L+1)⌉. No physical two-tape simulation of that controller is required for the external multitape generator.

For example put b=⌈log₂(q+1)⌉. Use 2b unit clauses forcing the b tag bits followed by b index bits and append q tautologies (x₁ ∨ ¬x₁). All such formulas have the same length

    n = 24q + ∑_{i=1}^{2b} (3i+12) = Θ(q).

Only o(q) complete trial frames can possibly match a length-n formula because each requires at least 2n+1 payload bits and aggregate trial output is O(B). Parse from the first bit of each trial, dropping incomplete tails. For each eligible frame mark the tag if its formula starts with the required units. Overmarking malformed or unsatisfied pairs is harmless provided each frame marks at most one tag. One O(q) sweep per eligible frame over a tag bitmap is affordable. Comparing short frame lengths must be linear in the emitted frame size, for instance by a unary ruler rewound only as far as scanned. Hence a fixed external multitape generator finds an unused tag in O(n²) time. It can emit the indexed formulas and witnesses, framed, in O(n) steps each by reusing a fixed sign template and a binary counter.

A total FP function tests indices 0 through q on the **actual** input table, returns the first witnessed failure, and has a default elsewhere. Native simulation and W₂ verification are polynomial in m. Induct on the [PI-6](../../proofs/menus.md) calls. The initial trie is bypassed for n>H. Every installed index succeeds. The next uninstalled index has a different unique assignment from every installed leaf, so no accidental off-menu leaf verifies. The blind trials cannot supply its formula. Thus this index is the first actual failure, with no assumption about the default branch. The number r of calls at the first budget crossing is Θ(m/√n)=Θ(√q log q), eventually below q.

The generator reconstructs exactly the reply prefix in O(n²+rn), without simulating the FP function's verification work. This is o(r n²/(L²G)). It refutes summing the individual PI-10 prefix lower bounds for **regenerating this stream**. The selector need not be correct on other tables. The example neither bounds the cost of actually running all calls by that regeneration time nor refutes the single-prefix theorem. A fallback given the actual formula, as in [R12](../R/cycle12.md), is outside this attack.

**Checks and next step.** Analytical proofs only. Inspect the smallest short-window case, dependence of d on the level bound, first-long quantifier, whole-frame parsing and off-menu verification. Test whether an unrestricted sequence of increasingly large adaptive queries can be forced to include a table from some FP list before its first long reply. Nothing here provides such a list.
