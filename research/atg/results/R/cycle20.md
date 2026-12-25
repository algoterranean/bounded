# R20 · One hidden short trie serves a polynomial number of candidates

R, independent machine and sensitivity review for PI-21. Model v1. Logical edit and amplification conventions as in [R15](cycle15.md). K candidate prefixes, no individual correctness assumed. This is an audit of the native short construction and its probability estimate. It supplies no unconstrained refuter lower bound.

## Parameter choices

Let w=floor(log₂ q), h=floor(w/4), W the largest power of two ≤√q, and t=floor(log* W). For 0<δ<2 take K=floor(q^η), H=ceil(q^(6η)) for a fixed 0<η<min(1/100,δ/8,(2−δ)/12). A second admissible case for the short proof is **any** 1≤K≤q^.01 and H=(K+1)^6 w^B for fixed B>1. In either case H≫h and H≤q^.06 poly(w). The goal is a table family in which the short path reads just one trie branch in o(n²) time on h<n≤H. Its independently programmed hidden slots can represent all valid short answers appearing in a list of K padded prefixes. A failure of the representation, access bound or edit invariance would falsify the corresponding step.

## Targets fixed from the original response bits

Let f denote all K vectors of their first 3H+1 padded response bits. For each n≤H the prefix 1ⁿ0 identifies a candidate of this formula length. Its next n bits are the formula. Begin a separate root for n. At depth j maintain the index i of a representative candidate matching the j bits read. For the next input bit b take the least index i′ whose length is n, first j formula bits agree with i's and next bit is b, or zero on absence. At a root there is no comparison to i. Index zero and invalid high indices lead to rejection. Child labels require r=ceil(log₂(K+1)) bits. Induction on j shows that every listed short formula reaches a representative with exactly that formula. Duplicates need no separate instances in the trie.

At the leaf for n,i use the least candidate with the same length and formula and whose first M assignment bits satisfy that formula. Here M is its largest index. Do not try to test the actual end of a zero-padded output. A valid raw pair in the list suffices to guarantee the existence of a usable witness this way. If none exists, set arbitrary default bits. Reserve n one-bit assignment slots for that leaf. An optional flag can reject a missing witness. Checking the word again in the actual machine is also possible.

These prescriptions are functions of **original** f. Prefix agreement, first match and least index are constant-depth polynomial-size Boolean operations over explicitly bounded positions. For clarity, v1 syntax uses the adjacent token transitions open to sign or close, sign to stroke, stroke to stroke or terminator, terminator to sign or close, and close to open or end. Check the endpoints separately, including the empty conjunction. A possible literal and its index can be identified by testing its sign and terminator positions and every intervening stroke. A clause interval has its open and close tokens and no intervening boundary. For each such interval OR over literal positions satisfied by the corresponding bit at 2n+1+index. Take AND over all clauses. All tests can use AND and OR over all fixed tuples of positions, so the overall depth is constant with a fixed polynomial size bound in H and K. Earlier invalid candidates cannot mask a later correct one. These are targets of a mathematical edit, not values given for free to a native program.

## Physical implementation

The direct trie through h is untouched. Obtain n and mark 1 through M on A as in [R19](cycle19.md), rewind the input and leave the A head at the first potential mark. For the hidden trie there are Q=O(K H²) logical slots. They include two child labels per nonleaf and all assignment slots. Give every slot its own t independent permutations on W and a terminal array of W independent words of the appropriate bit width. A hidden read follows the chain starting at 1. Every layer corresponds to W unrolled states.

On a child lookup, the state for the current representative reads the input bit, advances the input head once and selects the corresponding chain. After t permutation transitions, the terminal state's destination is the next representative designated by its payload word. This takes **one transition** for the entire r-bit label. For example allocate an aligned next-layer interval of 2^r states with one entry per label and reject rows for bad labels. The terminal destination is a fixed high part and the label in its low r bits. Every possible setting is legal. No counter over K or PMM computation in the selector is needed. On an assignment lookup the terminal writes one bit to B. The next mark test on A permits the next lookup if needed. Verify the M-bit candidate against the actual input by unary walks before committing as in R19. Missing child or bad flag may reject. No early append is necessary.

With a fixed address allocation the alignment loss over all layers is O(KH²) states. Chains take O(QW(t+1))=o(q), since Q≤q^.13 poly(w). Finite parsing and control fit even with O(H³) states. The actual traversal takes O(n+(n+M)(t+1))=o(n²) uniformly above h. No scan of all H or all K is performed. Short-state serialization uses ORs of fixed columns in a one-hot row for permutation jumps and copies of payload bits for terminal destinations. A mirror, if used, copies all changed bits.

## Probabilistic edit test

In order, replace each endpoint word by its target computed from original f. For any slot fix all other chains and addresses. The original f and the prefix g after earlier replacements are AC⁰ in the remaining data. Earlier endpoints are constants and all earlier replacement values depend in parallel on f. For any proposed single-word change that alters g's output at that hybrid, either f changes on the same original edit or f stays fixed and the edit commutes with earlier replacements, changing g. Hence it suffices to list all addresses at which some nonzero XOR mask changes f or g.

Condition on all permutations and the outside words. For each fixed nonzero mask u write each slot word as an independent uniform base word XOR Zⱼu, with independent fair Zⱼ. Conditional on the bases, criticality bounds the expected number of sensitive Zⱼ for each output bit by poly(w), as in R15. Removing the conditioning restores uniform words. Union over O(K) masks and O(KH) output bits in each prefix. The expected address list size is at most

    U₀=O(K² H poly(w)).

If a particular slot's true endpoint hit rate were ≥16·2U₀/W, R15's stabilizer relabeling and amplification would solve exact PMM. The list tests have polynomial size in W since all parameters, including q, are polynomial in W. Thus the probability that some successive edit changes f is at most

    O(Q U₀/W) = O(K³ H³ poly(w)/W) ≤ q^(-.29) poly(w).

This conclusion requires no selector validity. It concerns all K prefixes simultaneously. On an unchanged-prefix outcome the edited table handles **every** short formula supplied with a valid assignment in those prefixes. To use this with a later long-bank restriction, work with the composed functions where all short edits are prescribed from original f with short endpoints fixed. Protect original f and the required edited prefix under the further changes. Uniformity of a history-dependent hybrid may not be assumed. No contradiction arises from destroying just one candidate when several can cover the table.

## Long budget with individual banks

For the first parameter choice take N=floor(m^(2−δ)). The [R19](cycle19.md) long ledger applies with U=poly(w), B replaced by the chosen H growth, and each bank's address depth w−ceil(log₂ K)−c₁ for sufficiently large fixed c₁. Total required data bits O(K²U(H+√N))=o(m) by 8η<1 and 2η<δ/2. Individual bank capacity is Θ(m/K). The time ratio is O(K w/H+K²U poly(w)/√H)=o(1) since K²/√H≤q^(−η). Choosing c₁ large fits all K banks in a small fixed fraction of q. For the stronger shared-scale construction see [R21](cycle21.md).
