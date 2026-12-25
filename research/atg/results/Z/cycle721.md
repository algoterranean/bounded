# Z721 — Independently compiled constant-state native unit-CNF solver and exact clock

This is a direct algorithmic witness-generation repair of Z713's hardwired menu obstruction, not a general fixed-quadratic lower-bound result. Coordinates with L716/R718; independently implemented actual v1 row serialization in experiments/unit721.py rather than only a pseudocode asymptotic algorithm.

## 1. Native mechanism

Use ordinary v1 model [L22](../L/cycle22.md), exact baseline/Track_A/checks.py table/read_table/run, including physical raw input sentinels, two independently writable trit work tapes, old-position writes before each head movement, one-bit append action, and accept/reject terminal destinations. A nonempty well-formed unit formula consists of k positive or negative literals with unary names j_1,…,j_k≥1, each in its own clause. Let S=Σ_i j_i, m=max_i j_i. Its raw bitlength is exactly n=3S+12k. Empty conjunction has S=m=n=0. Dense assignment must have exactly m bits including unused names.

The two work tape heads are always synchronized, so they index a unary name directly, with no binary arithmetic or state-count cost proportional to m.

- A cell at positive index j initially blank 0; store 1 if unit X_j requires false, 2 if it requires true. Blank at output means either value works, choose false.
- B cell0 is initialized to 2 as origin sentinel in the initial left-sentinel step. At all positive visited positions store 1, and all further cells remain blank 0. B represents a contiguous visited interval, not a counter requiring repeated access to another tape. A never uses cell0.
- A finite parser buffers 0,1,2 bits of the next triple token; phase labels are open, sign, first stroke, more strokes, close. The latter two carry sign. Each complete stroke token moves both work heads right one position while input advances normally. This arrives at the literal's intended index after j strokes. If B is currently blank, the next raw bit step writes B=1 on the current cell. This is valid even at the deepest newly visited index because the final stroke is followed by a literal-end token, with at least one ensuing data step before any work rewind.
- At complete literal-end, require at least one stroke, compare A[j] to desired sign, reject a conflict, otherwise write desired trit. The same terminal token transition advances input to the next raw bit (start of close token) and both work heads move left one step. Hold input fixed while moving both work heads left until B=2. One held-input transition at B=2 re-enters close-token parse. Neither work tape status is overwritten during rewind.
- A legal close returns to open phase. The parser therefore rejects empty clauses, non-unit clauses, missing delimiters/strokes, bad tokens or partial final triple. Empty conjunction is permitted.
- At the actual right sentinel with complete open phase and both heads at origin, keep input there and move both work heads right. While B=1, emit bit1 iff A=2, otherwise bit0, advance both heads right. At first B=0 enter accepting terminal without append. B is exactly marked through m, so output has length m, includes default zeros for unmentioned names, and satisfies every parsed unit. On conflicting unit requirements reject immediately; no output witness is needed.

No external checking assignment Y.a, native-code inspection, interpreter overhead, numerical clock change or hardwired menu family is used. Every actual row action is a legal native field value. All unused combinations default reject. The proof relies on raw unit syntax, not all CNF.

## 2. Exact elapsed clock, including empty case

All n physical data bits consumed in one normal input-moving step each. One initial left-sentinel dispatch and one final right-sentinel step are counted. For each literal name j, first work-head move left occurs in the literal-end data step already counted among n; then j−1 held-input left moves and one held-input origin-detect transition total **j extra steps**. There is no other input rewind. Output takes m append steps and one final blank terminal step. Thus every accepted formula halts exactly at

    t = n+3+S+m.

For empty input the three steps are initialize/move input, right sentinel move both work heads to index1, terminal accept on B=0; thus t=3≤4. For any accepted nonempty input, m≤S≤n/3, hence t≤5n/3+3, and

    (n+2)^2 − (5n/3+3) = n^2 + 7n/3 + 1 > 0.

Every terminal row and all output actions fit the *original* n-dependent inclusive clock, with large slack. Conflict or malformed rejection is not a required acceptance; parser never pauses except for bounded rewind after a completed literal-end and final output. No extra asymptotic multiplier hidden.

Actual controller has 3 standalone states (boot, rewind, output) and seven phase/sign combinations each with seven prefix buffers, 52 live states total. Serialize 52×36=1872 physical rows, legal 33,749-bit raw table. Running python experiments/unit721.py returned exit0: 57 unit controls including indices300, conflicts/repeats/mixed signs and empty, plus seven malformed/non-unit rejects; exact elapsed identity checked on every accepting control via actual baseline run, all actual output checked by V. Finite controls corroborate the displayed algorithm proof for arbitrary standard finite unit input. Not machine-verified inside PV₁.

## 3. Prefix installation and proof-specific portfolio criterion

L700's fixed-prefix family initializes at live state h with blank origin and input one position right of left sentinel. Install this solver in q−h≥52 free suffix slots, repurpose its boot state as a one-step entry initialization on any current raw symbol (including right sentinel): write B origin2, preserve blank A, hold all heads and enter open parser. The fixed prefix already paid the left-sentinel input move. Relabel destinations by h and q/q+1, leave other rows legal reject. This costs exactly one extra tick compared to standalone solver; new t=n+4+S+m. For n=0 t=4, exactly original deadline; for all n≥0,

    (n+2)^2 − (5n/3+4) = n^2 + 7n/3 ≥ 0.

Four actual padded-prefix controls using q=59,h=3 (including empty input at exact deadline t=4) also passed the baseline run and dense verification; the installation compiler is in the same unit721.py.

Therefore for any fixed prefix of L700's described form with this suffix capacity, this completion solves **every satisfiable genuine unit formula**, including empty, irrespective of widths, syntax repetition, signs, assignment value or the prescribed supplied witness. It can be padded with unreachable legal states to any sufficient q. The insertion proof has no term-dependency or code-advice circularity.

Consequence for an actual finite stage of U: if every selected Good candidate of its excluded terms is a unit formula at the installed solver (sufficient stronger premise: all candidates across prefix family are unit), actual standard code supplies a satisfying valuation of that finite authenticated ground diagram. No menu-width bound and no prefix-oblivious evaluation requirement. This handles both Z713 obstruction families: single positive unit X_|e| with dense length |e| and unit formula pinning every bit of native code uniquely. Even when the number of possible uniquely verifying assignments across the prefix family is ≥2^(q−h), this solver reads the candidate raw formula itself and generates the correct bits, so that combinatorial cardinality is not a native state lower bound.

An analogous proof-specific criterion works for any class of raw formulas on which one fixed native controller provably solves all satisfiable members within exact Q. To use it on full U stages under P≠NP, still need proof-selected restriction/normalization or an argument covering arbitrary generated formulas. The universal actual language contains arbitrarily complicated FP terms, and the fact that an excluded pair supplies its verifying assignment does not make that assignment visible to the native input. A fixed unit solver cannot solve arbitrary satisfiable CNFs. This distinction between **provided semantic witness** and **native algorithmically derived witness** is the representation gap in the prior hardwired menu sufficient condition. Finite Herbrand extraction bounds term count in each alleged proof, not syntactic class/variable name or computational complexity of their raw outputs. No KPT theorem licenses such restriction. The original fixed L₂ nonproof therefore remains open.
