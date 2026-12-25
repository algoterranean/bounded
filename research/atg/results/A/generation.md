# A · What a batch of witnessed replies can establish

## A1 rev 1 · Conditional dichotomy

For each fixed FP selector R correct on **every** valid table, each fixed width cap k ≥ 2, and each uniformly constructible archive family satisfying the scanner and port hypotheses of [R0](../R/recovery.md), there exist H and C such that for every h ≥ H the prescribed run has one of the two outcomes below. The rank inequality in the second outcome additionally assumes R0 and R1. The negation has a fixed correct R, k and qualifying family with counterexamples for every H,C at some h ≥ H. This is a conditional external calculation over finite strings. It requires no complexity separation or internal arithmetic proof.

A owns this record. Reviewer requested R. Dependencies M0, R0 and R1, with scanner-only consequences separated. See the preserved plan pp. 3 and 11–13. We assume the family's 2^O(h) construction and uniform scanner behavior. This review does not certify the universal interpreter.

Fix p and start with empty history. Set u=2^floor(h/7), q=p·2^(4h) and m=q+1+36q(ceil(log₂(q+2))+12). Each round builds the whole current table. Only the external selector sees the code. It returns a pair, checked by W₂. On any failed check the purported selector already loses. Otherwise stop if n=|F|≥u. If shorter, append the record 1^|a| 0 1^n 0 F a and continue until u² calls. Since |a|≤n, each short record uses ≤4u−2 bits, even for the empty word. The ratio 4u³/2^floor(h/2) tends to zero. The length, rank and cursor fields fit h bits. No previously stored formula can recur because any verified output suffices, independently of the new a.

* **Long.** Some n≥u appears. Since h<7(log₂ n+1), the total experiment costs polynomial time in this n. This includes prior short responses.
* **Short.** There are u² distinct formulas with n<u. At most u lengths imply some length occurs at least u times. Aggregate pair length Y≥u², so the run costs polynomial time in Y. For **every** earlier same-length witness of one-based reverse rank d at a later width-≤k response, let r be its distance after truncation or zero extension to the later solution set. Under the additional recovery assumptions,

      log₂ d + r log₂ k ≥ log₂ n − C log₂ log₂(n+2).

On each failure h<4n by the scanner cutoff. For d>n or r>log₂ n the estimate is immediate. Otherwise send d−1 with at most log₂ d+1 bits, allowing an empty suffix at rank one. Prefix a self-delimiting r and the fixed-width representation of the base-k path. To avoid assuming cheap exact real logarithms, compute k^r by r small multiplications and read the bit length of k^r−1, using zero digits for r=0. This costs O_k((r+1)²). A fresh two-field address, stream and normalization cost O(h+n), allowing linear-time unary counting by amortized binary increments. R1 supplies a successful path to some solution in r corrections. Substitution in R0 gives n²/log₂(n+2)^12 < O_k(d k^r n (r+2)^C') for a fixed C'. Taking logs gives the displayed estimate. No total of native clocks enters the proof.

### Cost and exponent ledger

| Resource | Unit, bound and payer |
|---|---|
| Program and preprocessing | m=Θ(h2^(4h)), one whole table per call, external 2^O(h) time under R0 |
| Selection and output | R has its own fixed degree b in m, pair length ≤O(m^b), assignment ≤n bits |
| Verification | External polynomial in m and pair bits, including any table validation or row searches |
| Storage and movement | Installed history ≤4u³ bits, all scans paid, rank trial uses O(h+n) for lookup |
| Advice, decoding and reset | One rank plus correction path as above, O_k((r+1)n) decoding, interpreter cleanup assumed in R0 |
| Native trial weight | 2^s(n+t) ≤ O_k(d k^r n (r+2)^C') for this combined message |
| Whole experiment | For a common per-call upper bound O(m^B) including construction and checks, total O(u²m^B) = O(m^(B+1/14)) |

Here m=Θ(u^28 log u) for large h. Even a fresh linear scan per short response sums to O(u³), below the length of one table. A cumulative contradiction by growth alone needs a lower bound exceeding u²m^B for the applicable B, for every fixed degree allowed, on whichever branch occurs. A single fixed polynomial lower bound cannot do this. On the long branch even m^B may scale like n^(28B) times logarithms when n is near u. Restarting from a transcript would require a paid description of state, work contents, heads, partial output and any reconstruction steps. None is supplied by the polynomial aggregate estimate.

## A-FEAT rev 1 · An obstruction with fixed clause features

A owns this proposed restricted counterexample. Reviewer requested R or X. Dependencies are v1 syntax and elementary counting. The inspiration is [R-HIST](../R/history.md). The proof is self-contained. No challenge table, separation assumption or hidden satisfiability oracle is used.

**Claim.** For every integer c≥0 and all sufficiently large h there is a common n=Θ_c(h²)<u and an online strategy for u² rounds of fresh verified pairs. Before each round the opponent, knowing the history, announces up to u^c deterministic word predictors. Each may see the entire ordered unsigned formula, counts of both signs for every variable, and answers to at most h adaptive binary probes of F. After normalizing to the correct witness length, every prediction and every previous witness differs by **more than h** from the new unique solution. The log fits the archive. The negation has some c and arbitrarily large h where every proposed common length and strategy can be defeated under these rules.

**Construction.** Set M=(c+8)h. Each M-bit key specifies M blocks of three consecutive fresh variables. A block bit zero prescribes 000. Forbid each other pattern once, then forbid 001, 010, 100 once more. A forbidden pattern contributes one clause with a positive literal at each zero and negative at each one. For block bit one complement all patterns. Exactly one assignment survives on the block. In the seven original patterns each column has four ones and three zeros. The repeats add one one and two zeros. Both signs therefore occur five times on each variable for either bit. All unsigned occurrences, clause boundaries, sign counts and index orders coincide across keys. Every clause has three distinct variables. In block i starting at one each clause costs 9i+5 tokens, giving

    n = 30 Σ_{i=1}^M (9i+5) = 135M²+285M.

The answer has 3M bits. The complete log uses u²(2n+6M+2) bits, below capacity eventually. This n has optimal order for the stated unique-witness game. Even a fixed all-zero prediction forces witness length l>h. Each name through l must occur, since a missing bit could be changed to obtain a second solution. Its unary strokes alone force n≥3l(l+1)/2.

**Exclusion count.** With the history fixed, each predictor gives at most 2^h possible outputs across this menu by its binary decision tree. For any fixed center, take the majority in each consecutive triple. A witness within radius h implies a key within radius floor(h/2) of this majority vector since each disagreeing triple costs at least two bit changes. The number of such keys is at most

    Σ_{i≤h/2} binom(M,i) ≤ 3^(h/2)(1+1/3)^M < 2^(h+M/2).

The first inequality expands the binomial and the second uses 4/3<√2. The u^c 2^h prediction centers and fewer than u² old witnesses together exclude fewer than 2^M keys since 1+2h+max(c,2)h/7 < M/2 eventually. Choose the first surviving key each round. This establishes the adaptive quantifier order. If the predictors can be listed and evaluated in polynomial time in u, direct enumeration takes polynomial time in u and hence in m. One may simply evaluate them on each candidate. There are 2^M=u^O_c(1) candidates, u² rounds and polynomial-size histories. Even scanning every stored record for every comparison is affordable in this external bound. For arbitrary strategies only the counting statement applies.

**Scope and cost.** There is no program or native time bound in this game. Selection pays for key search, feature extraction and earlier answers. The witness and verification cost O(n) per constructed pair using unary walks. Information access in the negative test is generous, even making the fixed summary free. Full input inspection escapes it. For example the first sign in each block distinguishes the two keys locally. All blocks are independent. This rules out forcing proximity from these features and limited probes alone. The construction never asserts W₂ against the recovery family. A2 remains open.

### Independent checks and decision

I checked R-HIST's clause sizes. Each of three clauses in pair i has 4i+5 tokens so n=18M²+63M. Its 2h separation justifies **open** radius-h exclusions. Its inputs meet [E2](../E/simulation.md) since each pair appears as a consecutive group and its even name occurs. Four local viability bits suffice there, with the unary base charged to occurrences. A-FEAT uses triples outside that exact pair layout. The same distinction between finite local information and a free layout matters. None of these tests forces an arbitrary selector to choose one of the menus.

For a single predictor on the M-triple menu the exact number of adaptive sign probes guaranteeing distance ≤h is M−floor(h/2). Every unprobed block can be chosen to disagree in at least two positions. Conversely, reading one distinguishing sign per sampled block and predicting 001 on each untouched block incurs at most two errors per such block.

**Finite check on lists.** At five triples and radius three, six centers do not cover every key, even though each center can cover six keys out of 32. For an arbitrary center take its block majorities. Two wrong majorities already give four errors, so each center covers a subset of an ordinary radius-one ball around its five-bit majority vector. Repeating the majority bits three times realizes that entire ball. Translation by a fixed XOR allows one center to be zero. The covering check in batches.py rejects all 169,911 choices of five more distinct centers and verifies a seven-center cover. This is a finite obstruction to tightness of the volume estimate. Its negation would be a six-center cover.

**Next falsifiable lemma.** On six triples at radius three, do six predictors with one sign probe each suffice if the queried block may differ by predictor? With a common queried block one needs seven by conditioning on its bit. Different probes give a counting lower bound of six since each predictor covers at most twelve of 64 keys. This asks exactly whether adapting the layout across predictors changes the bound. A successful construction would still need a separate argument on actual selected failures in both branches.

### Reproduction and checks

Run in this directory with Python 3.10+ and assertions enabled, tested with 3.12.3. No seeds or packages are required.

    python3 -B ../../baseline/Track_A/checks.py | diff - supplied.json
    diff supplied.json ../../baseline/Track_A/expected.json
    python3 -B batches.py | diff - raw.json

All three comparisons should be silent. The log records deterministic counts instead of elapsed times. For the finite six-call test h=35, u=32, the literal archive-only v1 table grows from 1,011 to 55,486 bits. The selector exhausts exact assignments on a fixed finite menu until W₂ holds. Five 24-bit replies precede a 33-bit stop. Each attempt logs F, a, transitions, acceptance, returned word and W₂. Charges count one simulated run per candidate, with a second independent W recomputation for audit. The family size is a separate symbolic field. No cutoff or universal interpreter is installed in these small tables.

Majority is fixed before selection across prior words, with missing bits and ties zero. The later predictor parses the ordered unsigned clauses and per-name sign counts, streaming same-length history newest first and selecting the first equal summary, defaulting to zeros. The fourth call selects rank two. The second call has majority distance one to the chosen reply and zero to another solution. Logs count table rows, assignment enumeration, code bits, scans, framed record bits, two h-bit address fields per visit including an absent final request, and scoring comparisons separately. These are external counts. For a tape budget, a direct implementation could sort or rescan to build summaries. Even the elementary bound O((v+1)(n²+h)) for v records by one pass per name prevents declaring this diagnostic a cheap decoder. Majority must also pay to reconstruct prior records. It has no free native port to all history.

The separate h=56 mock streams all 65,536 different 168-bit formulas, each with two valid one-bit answers. It logs sample rows and totals, including 22,282,240 archive bits. Its set membership is a host operation. No transition table is built there. The balanced test exhausts all 512 words on each of eight keys, checks one shared summary and all radius-two centers, then runs a six-round toy strategy. The h=280 row checks only parameter arithmetic.

**Literature comparison.** [Chen, Jin, Santhanam and Williams, Definition 1.1 and pp. 3–4](https://arxiv.org/pdf/2203.14379#page=3) permit an algorithm-specific refuter on 1^n finding n-bit counterexamples infinitely often. [Student-Teacher Constructive Separations, Definition 1.5](https://eccc.weizmann.ac.il/report/2025/045/download/#page=3) gives the student access to a counterexample oracle for a specified predicate. Here one fixed R on explicit code must produce a witnessed search failure on every valid program and the archive changes that program. Neither formalism supplies the missing native-time inequality. No external theorem is imported.
