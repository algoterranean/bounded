# L24 · A finite dialogue for the pure negative sentence

L, revision 1. Analytical proof submitted for independent review. Uses the model and T₀ extension of [L22](cycle22.md), the term hull of [L1](logic.md) and the [X14 permutation test](../X/cycle14.md). Neither SAT separation nor an FP refuter is assumed. The supplied terms use no non-AC⁰ predicates as gates.

## Theorem and negation

Fix a rational 0<β<1/2. Write H=⌊m^β⌋ with m the v1 program length. In ordinary V⁰, and even the T₀ of L22, the following sentence is **unprovable**.

    ∀E ∃Y [Good(Y) ∧ n(Y)≤H ∧ ∀Z ¬Succ(E,Y,Z)].

The final universal string quantifier can range over all full tableaux, or have the polynomial ceiling of L22. No *positive* trace is required. Negation of the theorem would be such a proof at some fixed β in range. This conclusion does not assert that the displayed sentence is true. It does not imply unprovability for arbitrary larger caps or for the unbounded L⁻. Marked inputs, normalized dimensions, invalids, output and inclusive deadline are those of L22.

## Finite dialogue lemma

Enlarge the elementary diagram of the standard enriched structure by a distinguished valid code c of nonstandard length. Add a fresh unary function symbol G, unavailable to induction or comprehension. For every string term t built from c, constants and the old shallow functions and G, impose

    Good(t) ∧ n(t)≤H → Succ(c,t,G(t)).

If every finite fragment is satisfiable in the standard structure, compactness and the term hull generated with G give a T₀ countermodel. Indeed each hull string is a term value, and the bounded-number checks are absolute by the old shallow least-witness functions. The new function G is used only to close this hull. There is no arbitrary run-oracle strength in the base theory.

Flatten a finite fragment including all G calls nested inside other terms and the concluding G(t) calls. Obtain a fixed number J of attempts

    Y_i = A_i(E,Z₁,…,Z_{i−1}),    1≤i≤J,

where A_i are shallow polynomial-size functions at the relevant polynomial budgets. Standard parameters from the diagram have fixed size. The old arbitrary relations do not appear in terms. For a fixed finite fragment all reply lengths stay polynomial if each eligible Y_i receives its canonical full success trace, and ineligible ones receive a fixed empty default. Repeated attempts with the same word receive identical replies by determinism and canonical padding. Thus these prescriptions extend to a single total G. This gives a finite interaction necessity directly, without assuming any stronger witnessing theorem for an existential-universal matrix.

## Native layout and shallow trace map

Let q tend to infinity through even powers of two, W=√q, h=⌊(log₂ q)/4⌋ and k=⌊log* W⌋. The exact trie through h is the L22 one. For h<n≤H, try J records in order. Each record can hold one exact formula and one assignment. A record contains

* one active bit,
* one two-bit symbol per formula position through H+1, encoding end, zero or one,
* the same slots for the assignment, using end after its M bits.

Use independent one-bit slots for the two bits. A slot consists of an independent uniform k-layer permutation chain on W points from 1 and W independent uniform terminal bits. Each traversal costs k+1 transitions and reads its endpoint payload. A constant number of finite continuation modes suffices, including retaining the first bit of a symbol, comparing the second bit, and remembering an already detected mismatch. Every copy uses the same logical data. A missing symbol or overflow may reject that trial. The physical serialization is AC⁰ on one-hot rows. Total states O((h+1)2^h+JH(k+1)W)=o(q), since β<1/2. Pad legally.

Determine the length range by a finite-state scan up to H+1 and rewind. No H-step initialization occurs on shorter words. At each active attempt read a symbol for each input bit, and the end symbol on the sentinel, making the same fixed passes even on mismatch. Reset on a miss. On a match output the stored assignment through end and accept. In the histories used below every active record tested through its answer is well formed with a verifying assignment. No verification pass is needed for these particular installed records. If an arbitrary unexplained record has no end or an overlong answer, no success guarantee is used. To bound even such a read one can stop at the input length by moving the input head back once per emitted bit. On relevant successful trials the time above the trie is O_J(n(k+1))=o(n²), and the trie itself obeys T. The machine sees only F. No computation of the adaptive strategy occurs in its control.

Fix the matrices of the first i records. The synthetic reply for an attempt Y_i runs the table through **at most** those records, returning default for ineligible, unmatched or invalid outcomes. This map is AC⁰ in Y_i and their payloads. At each possible n the length and trie path are direct tests. For each record its endpoint addresses and all traversed states are constants in that record's slot matrices. Match on the entire word is a conjunction. Earlier mismatch status at any position is the disjunction of mismatch tests through that position. The first assignment end and the state of each emitted output cell are fixed-position tests. One may enumerate the n, M, active flags and successful record index to locate each phase. J is fixed. Every PMM call has the same duration and phase lengths depend only on these enumerated parameters. Thus each full tableau field (including the frozen tail and the static width certificate) follows by parallel bounded-depth selection. If Y_i uses a short trie word, use the common short trace of L22. Importantly the map is total as a shallow circuit even on off-history choices, with arbitrary consistent defaults there. An actual success by this stage is independent of every later record.

## Editing the records

For each stage j, evaluate the history up to Y_j on the current table by recomputing, from the beginning, the synthetic replies through stage i at each i<j. For i≤j form the target record R_i for Y_i, active precisely for an eligible Good pair of length h<n≤H. Store the complete actual formula and answer and pad after the end. These are AC⁰ functions of the Y_i. Ineligible records have a canonical inactive default.

Write f=(R₁,…,R_j) before editing stage j. Overwrite each slot of record j at its own endpoint with its value from this **same** f. Monitor the tuple of recomputed records through j. If no edit changes the monitored tuple, then all active records through j have the right values. The earlier synthetic answers used in producing the final Y_j are correct, since the relevant records are installed. Induction on stages gives a real consistent history when this stability holds throughout. Even a stage that never activates is allowed. Only the last stage needs to give a genuine full dialogue on the final table.

To analyze a current edit, condition on the matrices and original payloads of all past stages. Their installed values may depend on the current stage, so do **not** condition on their installed values. Instead recompute their edits as shallow functions of current variables. Indeed at each prior stage the earlier endpoint addresses are constants, each overwrite was computed directly from its pre-stage target tuple, and the earlier synthetic trace maps have all their own matrices fixed. Composing through J stages adds a fixed depth. Later stages can be held at their untouched old data. The history through Y_j never asks for a trace through the record being edited.

At a subset of already edited slots within j, fix also their original data and matrices. The pre-stage tuple f and the current recomputed tuple g are AC⁰ in **all remaining** current slots. The earlier overwrites of this stage use f and have constant addresses. For each still available slot, list its payload positions for which flipping that one original bit changes either f or g. These tests are AC⁰. If the next edit changes the tuple, its true endpoint lies in this list. Either the flip alters f itself, or it does not, in which case every earlier overwrite of this stage is preserved and a changing step alters g. In checking the latter assertion, earlier **stages** must also stay fixed. Include their pre-stage target tuples in both monitored lists as additional bits, O_J(H) in total. If any earlier pre-stage tuple changes, that alone puts the flipped location on the list. Otherwise earlier physical overwrites are identical, as required.

## Random order and amplification

Choose an independent uniform slot order in each stage, exclusively for the analysis. The final overwrites for a given pre-stage tuple are order-independent. Conditional on any earlier order prefix, before testing the next edit there are r remaining independent slots. Average over a uniform choice of the next one. Conditional on the matrices, all remaining payload bits are independent and uniform. The expected **sum** of their list sizes is O_J(H polylog m), by the average sensitivity bound of [X14](../X/cycle14.md) on the O_J(H) shallow output bits just described. Thus the expected size for the chosen slot is ≤M_r=C H w^a/r, enlarging a,C so M_r≥1, with w=log₂ q.

In the PMM reduction draw the slot index uniformly before supplying the relabeled input chain there. Draw all its other data and background independently with exactly the above law. The expected list size is the averaged one, and so is its hit probability. The tested circuit never sees the relabeling coins. As in [X14](../X/cycle14.md) the false acceptance probability is ≤M_r/(W−1). If the hit rate exceeds M_r w⁵/W, take an OR of ⌈W/(M_r w²)⌉ copies, an AND of W² independent groups and an OR of W² such ANDs. The first true miss is ≤exp(−w³), the first false acceptance O(w^−2), and the final errors beat a union over (W!)^k chains. Fixing coins contradicts the [Rossman full permutation extension, §1.4 following Theorem 1.6](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6). This is uniform over earlier conditioning with the same circuit bounds, because any offending constants on infinitely many sizes can be hardwired. No conditioning on prior edit **success** occurs.

Summing the hit bounds over r and stages gives

    O_J(H polylog m / W) = o(1).

Without random ordering the cruder bound O_J(H² polylog m/W) already suffices for β≤0.01. With positive probability every monitored preservation holds. Some actual final table answers all the finite attempts, realizing the required fragment. This proves the theorem.

## Checks and limits

Trace assembly must ignore later records even on provisional histories. All repeated requests receive canonical full traces on the actual final table. A completion symbol G may not be added as an operator on arbitrary user-chosen tables. The argument is a countermodel for a capped statement and does not provide a general SAT solver, any truth of that cap, or PV₁ unprovability. Literature inputs are only compactness, criticality and PMM as cited above. No finite test certifies the asymptotic step. The next test is a shorter checked record that permits candidate formulas to change while keeping answers valid.
