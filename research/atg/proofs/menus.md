# PI-5 · Simultaneous hardwiring for a fixed menu

PI, revision 1. Proposed v1 theorem. No assumptions on P and NP. Uses the elementary gap encoding in PI-1 §1, not the certification theorem. This concerns nonuniform coverage of a **given finite list**. It makes no search claim for unknown formulas.

## Statement

There is an absolute η>0 such that for all sufficiently large q and every finite set M of satisfiable v1 strings, if

    |M| ≤ η q,     ∑_{F∈M} √|F| ≤ η m(q),

there is one valid q-state table with S₂(e,F) for every F∈M. Negation means every η admits arbitrarily large q with such a menu missed by every table. Thus with the paper's convention τ(m,N)=∞ if no hitting menu exists,

    τ(m,N) ≥ Ω(min(q,m/√N))   for N≥1.

Indeed a hitting menu cannot meet both inequalities. This gives Ω(m^(1−α/2)) at N=m^α for fixed 0<α<2, and no singleton through a small constant times m². It gives no superpolynomial lower bound. It excludes a universal selector whose set of distinct formula outputs at any one sufficiently large admissible length satisfies the displayed budgets. The number of different assignments in that range is irrelevant.

## Proof

Let h=floor((log₂ q)/4), and d=floor((log₂ q)/3). Handle all lengths through h by the PI-1 prefix trie and rewind on longer inputs in O(h) steps. This uses o(q) states. Delete those short words from the menu. The two menu bounds imply all remaining lengths are at most m² if η≤1. The builder is given the set and can use any satisfying assignment per member, for example by offline enumeration. This time is not attributed to a native run or treated as a uniform refuter.

### Dispatch by a compressed trie

Fix a large **constant** a, chosen below. Make each longer input a sequence of a-bit symbols with an end symbol. A last partial symbol is tagged with its actual length and ends the sequence. Full final symbols are followed by the end symbol. Reading one symbol uses at most a+1 transitions with a finite control depending on a. No sequence is a proper prefix of another. Build the trie on the menu and suppress unary paths. At each internal node keep the number of whole common symbols skipped before the next branching symbol, and the destination for each branching value. A missing branch may reject. A leaf stores the starting and inclusive final word addresses of its chosen answer stream. It is legal to stop identifying the word as soon as its leaf is known, since behavior outside the menu is unrestricted. At most 2|M| nodes remain. A run on a member of length n tests at most n/a+1 branching symbols, and skips at most n/a whole symbols in total. The latter are full symbols because the common path has at least two distinct continuations.

### Store the data in v1

Use fixed-width words of d bits. Store node type, skip count, child pointers and leaf stream offsets in a constant number of words per field. Addresses through q and counts through m² fit in a fixed number of words independent of a for large q. Reserve a whole table of outgoing pointers per node for the finite alphabet. The **space** constant depends on a. Pack each gap stream separately into words, padding only the final word. Total words required are at most

    C_a (1+|M|) + C₀ ∑_F √|F| / d.

Any K≤q such words can be read as a static array using O(K+2^d) states. A complete binary address tree of height D=ceil(log₂(max(2,K))) has one leaf per address, unused leaves rejecting. At each leaf jump to the root for its prescribed d-bit word in a common suffix dictionary, which emits one bit per transition onto tape B and then returns to fixed control. There are fewer than 2^(d+1) nonempty suffixes. Tape A holds the binary address, B the destination. This lookup costs O(log q) transitions inclusive of resetting A. Roles of A and B may be exchanged by duplicating the tree a fixed number of times. A constant number of possible return modes can use separate dictionaries. No branch value needs to survive an array read. Reserve addresses in powers-of-two strides for the rectangular node records, with the low bits indexing a fixed field or branch and word number. Such padding enlarges C_a only. Gadget control, offsets and fixed-length counters cost at most C_a poly(log q) additional states.

More explicitly, between lookups the tapes may hold fixed tracks for a node address, the skip count, scratch and the temporary address or returned word. A constant alphabet of track tuples can be implemented by constant-length blocks, with the origin marked, on the v1 alphabets. A node access copies and shifts its binary index, writes the field offset, walks the tree and returns the answer, each by a bounded number of O(log q) passes. The branching symbol selects its field in finite control and can be written into the low address bits in a pass. The shift amount depends on a, but the prefix and offset occupy disjoint regions and can be copied by aligned passes or by a fixed shift register. Increment, decrement and zero tests use binary sweeps. Thus the number and per-cell cost of passes for **one selected child**, one skip count or one skipped symbol are bounded by absolute constants independent of a once q is large relative to a. No loop visits all possible children on a run. Use distinct control states for distinct branching symbols, never distinct tape alphabet sizes. This independence of a in the **time** coefficient matters.

Once a leaf is found clear scratch and use fixed tracks of A to hold current and final stream addresses and compare them by a sweep between lookups while B receives contiguous output bits from the dictionary. After rewinding B, decode as in PI-1. This costs O(log q+√n+(n+1)log(n+2)) steps after dispatch. There is no simulation with a hidden logarithmic factor. All output goes through the append-only channel.

### Two budgets

Dispatch including input movement costs at most

    C₁ (n/a+1) log q + O_a(n+log q)

for an absolute C₁. Since n>h, log q ≤4n. First choose a>16C₁. The leading term in n² then costs at most n²/4. The remaining terms, including decoding and the initial rewind, are o(n²) uniformly as q grows. This meets the inclusive clock. Next choose η small enough depending on this fixed a, using m/d=O(q), so the array, trees, track expansion and all remaining states fit in q. Fill spare rows by rejection. The empty-menu and single-leaf cases require no branching. This proves the claim.

## Scope

The bounded menu result for the public subcube in PI-4 and this theorem for **all** tables are compatible. Here the table can distinguish the two opposite formulas. Once the menu has size above the capacity estimate the argument neither proves nor rules out simultaneous success. The next falsification test is to allow an arbitrary permutation of outputs and group formulas sharing a valid witness. Such grouping only saves storage if routing to the shared output is also financed.

## PI-6 · Consequence for actual selected replies

There are an absolute ρ>0 and one polynomial-time procedure with the following property. For every sufficiently large q, given oracle access to **any** selector, the procedure makes at most floor(ρq)+1 calls on valid q-state tables. It either finds an incorrect reply, or obtains distinct witnessed formulas F_i such that

    #replies > ρq    or    ∑_i ceil(√n_i) > ρm.

The external polynomial bound is in m plus total returned bits, excluding oracle time. In particular with any fixed FP selector the total is polynomial in m. The negation is failure of every fixed choice of constants and procedure on unbounded q for some selectors. This does not presume that any everywhere-correct FP selector exists.

Take rational 0<ρ<η, initialise the menu empty, and synthesize the table in PI-5. Query the selector and check W₂. If the answer passes, append that formula and its supplied assignment. The formula cannot have occurred before, since the current table succeeds on the entire stored menu. Stop as soon as either budget is crossed, otherwise synthesize again. Integer ceiling square roots avoid any exact-real comparison. Prior witnesses replace offline search on the menu, and zeroing unnamed coordinates preserves each witness. The universal prefix setup takes poly(q) time. Every stored input before a new table has length ≤(ρm)². Sorting the finite strings, building the suppressed paths and writing out every row of each table thus costs poly(m) with fixed constants. A final arbitrarily long answer need only be read and verified. Every new call has its own native deadline.

If all replies have n_i≤N then there are Ω(min(q,m/(1+√N))) distinct replies. If there are r≤ρq replies, Cauchy–Schwarz and n_i>h give

    ∑ n_i ≥ (ρm−r)²/r

because ∑√n_i > ρm−r and r=o(m). Thus a refuter forced to stop after o(q) calls must spend aggregate output proportional to at least m²/r. The conclusion holds on the actual sequence, independent of any particular planted formula. This is still polynomial, so it is consistent with arbitrary FP degrees. The new tables do **not** provide the R0 local ports. One cannot import its incompressibility inequality for these same replies.

The result also gives the following restricted win. If for some sufficiently large q a proposed refuter's entire valid-reply range on q-state tables has ≤ρq distinct formulas with ∑ ceil(√n)≤ρm, the procedure finds a miss, without being given the range. No implication from P ≠ NP to this range bound is known.

## PI-7 · Combining the menu with the original recovery family

**Conditional theorem.** Assume the concrete R0 construction in [R's report](../results/R/recovery.md), including its uniform slack on successful runs. Take q₀=2·2^(4h), q=4q₀. With possibly smaller ρ, PI-6 still holds for these q, with an additional conclusion. For every fixed decoder D and all sufficiently large h, at every correct reply, for any legal small archive A chosen before that query, every message z giving D a satisfying output in t steps on F,h with the **original** e(h,A) ports must satisfy

    2^|z| (n+t) > n² / log₂(n+2)^12.

Here the procedure constructs that query with the chosen A. One may always use the empty archive, or an efficiently chosen legal subarchive of earlier answers. This is not a universal statement about other archives on the same selected pair. For the polynomial aggregate bound, choosing A is also charged. Negation with these hypotheses would exhibit no such integrated procedure at any positive constant, with violating runs for unbounded h. This is a consequence of the specific construction with slack, not of the bare displayed R0 inequality.

**Interface.** Reserve q₀ states for a relabeled copy of the original table, translating its two halts to the new global halts. It is never informed of the larger table. Its transitions and raw-port data implement the old row names and contents. Set the overall start at the separate PI-5 trie. Retain a constant fraction of q for the remaining operations by reducing ρ. The PI-5 off-menu routing must be made safe. Use its initial trie through H=floor((log₂ q)/4) and a full rewind on longer inputs. Before dispatch count n on a growing binary work counter by walking to the high mark and back, O(n log(n+2)). For n>m² bypass the menu after cleanup. Keep the count on a fixed track. During skips stop immediately on premature end, and after any terminal or partial symbol allow only a leaf, otherwise fall back. Thus even on unlisted words no more than n/a+1 branching steps and n/a full symbol skips can be completed. Truncated skips cost only actual moves plus a constant test. Missing branches go to fallback. Store n of the intended word at each leaf using a constant number of extra fields. If the actual count differs, fall back. This prevents decoding an arbitrarily long payload on a short unlisted word.

**Late output.** At a length-matched leaf obtain the predetermined valid stream, rewind B and buffer the proposed assignment on A. A holds a growing prefix and an O(log(n+2))-bit gap counter immediately to its right. Shift this counter one cell when appending a bit, so each output costs O(log(n+2)). No candidate exceeds n bits since the leaf is for this length. Rewind input and verify the candidate on the actual formula by unary walks, marking the largest visited index and testing the exact length. Emit only on success. On failure clear all tracks and return the three heads to their initial positions with no output. Fixed track encodings with left and high-water markers permit linear cleanup even through internal blanks. Then jump to the copy of e(h,A) in its genuine initial configuration. The empty input was handled by the initial trie. On each stored formula the designated leaf is reached and verified.

**Time.** Choose a in PI-5 sufficiently large for the enlarged control so the prelude costs at most n²/3+o(n²) on n>H. The remaining terms include validation, reset and buffered output. The prefix case keeps the original 2n+3 bound. R0's successful scanner costs O(n+1), and its entire post-miss execution is O(n+n²/log⁴(n+2)) with constants independent of the legal contents. Thus any original success on n>H still fits after the prelude for all large h. This is why simply composing arbitrary quadratic tables would be unsound.

**Consequence.** Every success of the original is preserved and the stored menu also succeeds. A verified failure on the new table therefore transfers to the original one with the **identical pair**, and the repeated-query argument is unchanged. The old lower bound now constrains an actual selected reply at every successful round. It grants no access to the larger menu or its table. In particular PI-6's offline description of the answer is not a short message for D. Neither the lower bound nor the aggregate alternative contradicts arbitrary polynomial time in the code length.
