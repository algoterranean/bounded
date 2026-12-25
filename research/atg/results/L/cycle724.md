# L724 — Actual fixed-control native solver for unate and bounded mixed-prefix CNFs

Dependencies L716/Z721/R718 exact unit solver, L700 fixed-prefix completion, L708 source portfolios, Z713 hardwired width/menu obstruction. We extend state-efficient algorithmic witness generation to arbitrary clause sizes and arbitrary unary name widths, provided all variable names above a fixed finite prefix r have consistent polarity. The original input, checker and inclusive deadline (n+2)^2 are unchanged. This covers unate CNFs with r=0 and every satisfiable unit CNF at r=0, but not arbitrary CNFs. R726 coordinates actual native serialization for small r; mathematical execution proof below does not claim a machine-verified PV proof of full correctness.

## 1. Source class and semantic reduction

Fix standard r≥0. Define mixed-prefix class C_r of actual genuine native raw CNFs: every variable with unary name j>r appears only positively or only negatively (or not at all); variables 1,…,r may occur with both signs. Arbitrary number of clauses and literals, arbitrary unary widths, repeated literals, empty conjunction allowed. An empty clause is unsatisfiable and need not be accepted.

Given any such formula, assign every appearing j>r its satisfying polarity (positive→1, negative→0), default unused high names to0. This makes every high-name literal true. It never makes any previously true literal false for a variable with that consistent polarity; changing a high variable in any satisfying assignment to this value therefore preserves satisfaction. Thus the entire formula is satisfiable iff at least one of the 2^r low-bit assignments, combined with these high values, satisfies all clauses. Every clause containing a high literal is automatically satisfied; other clauses are actual Boolean disjunctions on the r low named variables. No reduction of the raw input is performed by the solver; it evaluates this finite assignment family in one pass and constructs the full actual dense assignment itself.

## 2. Genuine two-tape native representation and masks

Use L716's exact synchronized work heads on actual index j; A positive cell stores trit0 unset,1 negative,2 positive; B at true origin0 stores unique marker2 and positive cells visited1, beyond visited extent blank0. Initialization at left input sentinel writes B2, stays work origins, input moves right. A remains blank at indices≤r throughout; A only stores/checks polarity for indices>r. Neither tape stores the supplied external checking assignment. Actual position j is represented by the synchronized work heads, not finite-control numeric amplitude.

Finite control stores:
- ordinary unit716 triple-token prefix buffer (≤7 possibilities), parser phase and sign bit;
- bounded index counter ĩ=min(j,r+1), values0,1,…,r,r+1, reset at each new literal sign, saturating increment on every completed stroke (actual heads still move right regardless of saturation);
- two masks on the 2^r low assignments: G = assignments still satisfying every prior *completed* clause, C⊆G = assignments of G satisfying current partially parsed clause according to occurrences already completed (when not in a clause C may be retained or reset). Initially G is all assignments, C=0. Empty r=0 means a single zero-bit assignment, not empty candidate set.

These are fixed finite-state labels depending only on r, not raw length or high name width. For low name ĩ=j≤r and literal sign s, the truth mask T_{j,s} is hardwired in finite control: those 2^r bitwords whose j-th bit makes this literal true. At each genuine literal end:
- if j≤r, replace C by C ∪ (G∩T_{j,s}), leave A unchanged;
- if j>r, read A at actual head. If unset write required sign trit; if already same retain; if opposite reject (this is an intended C_r restriction, not general SAT rejection). Replace C by G because this high-name literal is true for every remaining low assignment under chosen high sign.
No full width assignment stored in finite control. High polarity data on tape can cover arbitrarily many names.

## 3. Exact native parser and movement

Actual tokens 000 open,001 close,010 positive sign,011 negative sign,100 unary stroke,101 literal end. Parser phases Between (outside clauses), Inside (expect sign or close), NeedStroke(sign), Strokes(sign). Read one raw bit per ordinary parsing update with fixed buffer. Accept token transitions only on third bit; reject malformed triples, missing delimiter/stroke, unfinished clause, illegal boundary, etc.

- Between completed open: enter Inside, reset C=0, preserve G. All heads origin (true B2).
- Inside completed sign: store sign, reset low counter to0, enter NeedStroke. No work movement until first stroke.
- NeedStroke only accepts stroke; Strokes accepts additional stroke or literal-end. At each completed stroke move **both physical work heads right once**, increment saturated index, input advances one. On next token bit transition at new positive cell mark B1 (if blank; preserve existing marker). Every valid literal has an ensuing token after final stroke, so deepest visited index is marked. B2 remains unique origin. No A changes during scanning strokes except at actual literal end.
- On completed literal-end, j≥1 (must be Strokes), perform the above low/high actual mask and A sign update at the current old heads; B current positive mark1. This same third-bit transition advances input to the first bit of subsequent token, moves both work heads left one, enters Return. In Return, hold input fixed, move both heads left while B1 (actually visited); at B2 origin, stay heads and switch to Inside with empty token buffer in one held-input transition. Unexpected B0 here reject. Thus another literal or close can follow, not forced to close as in unit716. G,C retained throughout rewind.
- Inside completed close: set G=C. Reject if C=0 (including empty clause and incompatible low assignments). Otherwise enter Between. All heads origin.

Use legal native write-old-position-before-move fields for all these operations. Store each mask update as a finite-control destination based on old control label, input bit and scanned A/B trits; there is no asymptotic computation cost for operating on the fixed finite masks at runtime. State labels include G,C, sign, phase and saturated index through the token/return process. Each physical state has all 36 scan rows; unused combinations have legal reject actions, including invalid work marker/phase data. No hidden numerical index sensor, no arbitrary precision arithmetic, no input of a checking witness, no additional work tapes. Only actual fixed trit operations and one-bit raw scans.

Standard correctness invariant (external induction on actual finite completed literals/clauses): A at each high visited name stores its consistent prescribed sign, low A unused, B1 forms contiguous interval through greatest visited name M_so_far. Heads return to origin between literals. G contains precisely the low assignments satisfying completed clauses when every encountered high literal is deemed true, and C comprises those surviving assignments satisfying at least one completed literal in current clause under that rule. Low update adds exactly those satisfying this low literal; high update makes whole G satisfy current clause; close intersects by replacing G=C, as C⊆G. On a genuine satisfiable formula in C_r no opposite high polarity conflict and some low assignment survives every close by §1. Conversely any accepted input of this parser with a survivor has genuine satisfying assignment constructed next. The tests do not silently accept a malformed formula or assert every satisfiable formula lies in C_r.

## 4. Dense output and constant controller size

At actual right sentinel in Between with empty token prefix and both heads at origin, G nonempty. Choose (e.g. least indexed) surviving low assignment a* using fixed finite-control destination. Stay input at sentinel, move both work heads right one; start Emit retaining a* and saturated output counter 1. While B1:
- if output index j≤r, append corresponding fixed bit a*[j];
- if j>r, append 1 iff A=2, else 0 (A1 negative, A0 unused).
Preserve data, advance both work heads right and cap index at r+1. At first B0 halt accept with no append; unexpected B2 in Emit reject. B1 exactly through greatest actual unary name M, because each literal walks from origin through every index≤its name and never erases markers. Thus output contains exactly M bits, including gaps, even when M<r (remaining low bits not emitted). Each high occurrence gets its sign value, low literals evaluated by chosen G survivor. Exact dense verification holds. The supplied checking assignment is irrelevant and not read.

For empty conjunction choose any low assignment, then first B0 terminates empty output. May instead add fixed flag for no clause and accept immediately at right sentinel; either exact clock below.

Explicit conservative live control size bound: masks G,C⊆G give ≤3^(2^r) combinations (each candidate outside G, in G only, or in C⊆G). Take at most 7 token prefixes ×4 phase kinds ×2 signs ×(r+2) capped index values times this mask count for parser; Return retains masks (and could retain capped index if convenient), requiring at most (r+2)3^(2^r) additional labels. Emit needs ≤(r+2)·2^r labels for chosen assignment and capped index. Initial/fixed routing/reject handling constant. A generous bound on required live states is

    q_r ≤ 64(r+2)·3^(2^r) + (r+2)·2^r + 4.

If one keeps independent Boolean G,C without C⊆G pruning, use 2^(2^(r+1)) in place of 3^(2^r), still fixed finite. Terminal accept/reject are separate destinations; actual unreachable rows legal. Any reachable-state compiler may greatly reduce count; this is a mathematical existence upper bound, not an exact count of R726 artifacts. r=0 reduces to unate parser and one low assignment, C bit true iff a completed literal seen in clause, with actual high sign storage. For general fixed r, only low-prefix assignment family is hardwired in *control*, not actual high-width dense answers, so neither high width nor number of distinct required assignments across code families costs more states.

## 5. Exact uninflated native time bound

For k clauses and ℓ literal occurrences with unary indices j_i≥1, S=Σ_i j_i, maximum M (0 if empty), actual raw bitlength is

    n=3S+6ℓ+6k.

Count physical native transitions:
- initial left-sentinel dispatch1 and every actual raw bit parsed once (n updates); on every completed stroke and literal-end the planned head movement is in this already-counted raw bit row;
- literal end at j moves left in its raw-bit row, so j−1 held-input rewind moves plus one origin-dispatch transition, exactly **j extra**. Total S across all literals, including multiple literals within a clause;
- one actual right-sentinel dispatch to first positive output index; M append updates and one no-append accepting terminal at first B0.

Total τ=n+S+M+3≤n+2(n/3)+3=(5/3)n+3 because M≤S≤n/3. For every n≥0 this is at most (n+2)^2 (difference n²+(7/3)n+1), including empty τ=3≤4. With immediate empty flag τ=2, same bound. No constant coefficient depending on r in elapsed count: mask and capped counter updates are table destinations of fixed r-controller. There is no work-tape multi-track interpreter, hidden arithmetic, or source-code parsing charged. Terminal bit chronology counted real rows.

For L700 fixed-prefix family whose initial dispatch leaves both true origins blank and input already at first raw bit/right sentinel, install an extra fixed suffix initialization transition writing B2 while all heads stay, then parser Between. Adds exactly one tick; τ≤(5/3)n+4≤(n+2)^2, empty τ=4 (or3 with immediate empty). Thus actual suffix installation fits original inclusive deadline even for empty input. State bound add one setup state if prefix cannot initialize B itself. Relabel live destinations to suffix slots, terminal labels to q,q+1, preserve all earlier table bits and fill unused rows legally. R726 can test small r actual serializers; mathematical proof is for arbitrary fixed standard r and all finite standard C_r inputs.

## 6. Exact proof-selected structural condition and necessary obstruction

For a finite actual U ground stage with given excluded terms t_i(c), if there is an actual valid source table using this controller (possibly fixed-prefix padded, q−h enough) such that every Good(t_i(c)) has raw formula in C_r, then every selected exclusion is false Wshort because this source generates a verifying answer within exact Q. With genuine paper-source U roots true in standard arithmetic, that standard c supplies finite SAT interpretation. A stronger sufficient condition is each Good candidate throughout the prefix family lying in C_r; no tail-obliviousness, menu width bound or code-dependent advice needed. This applies to L708 actual terms, Z713 unit-width and all-code-bit unit-CNF generators, even though their widths or possible unique answers unbounded across growing source sizes. Their genuine satisfiable unit formulas are unate automatically.

A quantitative necessary condition follows for a hypothetical finite UNSAT genuine stage. Choose arbitrarily large fixed q, fixed initial prefix of h≤q/2 rows as in L700; set

    r = max(0, floor(log₂ log₂ q)−3).

For sufficiently large q, this controller fits suffix capacity q−h even with setup: using the looser independent-mask bound gives 2^(2^(r+1))≤q^(1/4), so q_r=O((loglog q)q^(1/4)+(loglog q)log q)=o(q). The ternary-mask bound is even smaller. Complete actual table by that controller and legal padding. Since finite stage allegedly UNSAT, this particular actual valid standard source must have at least one selected genuine failure (else evaluate standard atoms as L700). Its raw formula cannot lie in C_r because the controller solves every satisfiable such formula exactly. Good means raw grammar and genuine supplied satisfaction; in particular no empty clause. Therefore at least one appearing variable with name **greater than r** must occur with both polarities in a selected Good candidate on this completed source. This is stronger than merely requiring very large dense width or arbitrary tail dependence: even arbitrarily huge unate high widths are handled. It does not prove a hard-SAT formula or many mixed variables, does not entail every code has such candidate, and does not rule out arbitrary real proof portfolios. It identifies a concrete required structural escape from these actual algorithmic completions.

The proof relies on a fixed known mixed numerical prefix 1..r: when the mixed names are arbitrary unknown high indices, even if only r of them, this finite-control algorithm does not track/search those mixed names; it rejects a high polarity conflict. No arbitrary-name mixed-variable compression, general SAT algorithm, or transfer from a SAT-equivalent relabeling claimed (an arbitrary raw rewrite need not preserve actual native fixed-source failures). Nor does giving a valid assignment in Good expose it to the source. The main cofinal task is still proof-specific restriction/normalization or broader coherent completion for arbitrary used terms; complete fair U contains arbitrary FP source formula generators. This is a direct actual native solver for a structurally larger class and a necessary candidate escape for hypothetical proof, not bare PV L₂ independence or ordinary unrestricted P≠NP-only higher theorem.
