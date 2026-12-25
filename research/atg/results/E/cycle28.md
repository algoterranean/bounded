# E28 · The machine in TC28-PMM and a uniform extension

E, revision 1. Proposed proofs for independent review by L, X, Z and PI. I obtain the stated TC28-PMM implication and a stronger conditional conclusion. I assume no separation. Baseline v1 as in [Section 1](../../Geometry_and_Independence.tex), marked words from [L22](../L/cycle22.md), [common contract](../../baseline/Track_A/WORK_ORDERS.md). Negative-only questions are separate.

## E28a · Any sequence of transition maps

Let W≥2 be a unary number and h=⌈log₂ W⌉. Take unary k≤h², a starting point s∈[W]={1,…,W}, and k one-hot tables on [W], each row containing exactly one 1. The table at i represents an arbitrary total map fᵢ. A layered output gives p₀=s, pᵢ=fᵢ(pᵢ₋₁) for each 1≤i≤k. Take the v1 sentence

    L⁺ = ∀E ∃Y,Z [Good(Y) ∧ Trace(E,Y,Z,T) ∧ ¬Succ(E,Y,Z)],    T=(n(Y)+2)².

**Claim.** If VTC⁰ proves L⁺, all such layered outputs are in uniform FTC⁰ in the two-sorted Cook–Nguyen convention. Define the function to return a fixed default on malformed inputs. In particular for k=⌊(log₂ W)²⌋ and permutation inputs, all product entries have polynomial-size nonuniform TC⁰ circuits. A negation of the main conditional claim would be a proof together with failure of every such uniform family. A clock overrun or invalid table in the construction below would invalidate this proof.

**Witnessing.** By the [Cook–Nguyen draft, Corollary 9.25](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=241), proofs of existential string blocks with bounded-number matrices yield FTC⁰ string functions. Instantiate E as a free input. The displayed quantifiers on Y and Z require no supplied external bound. Good, Trace and Succ are bounded-number tests using L22's static certificate inside Z, fixed tuple locations and all configurations including 0 and T. Their conjunction with the negated success test has the required shape. The output lengths are polynomially bounded as part of the function class. The standard interpretation of the defining functions satisfies the relevant theory, so these outputs pass on every standard E. This step does not apply directly to M_f or L⁻ because of their additional universal string tail.

### Table and precise clock

For all sufficiently large W set q=W². Nonhalting state 0 is the initial state. Reserve the following other nonhalting states in successive ranges.

1. A trie indexed by every bit word F of length d≤h, with identifier u=2^d+value(F) from 1 through R=2^(h+1)−1. Leading zeros are preserved by the length. Reserve h emission states per word, indexed by that u and offsets 1 through h, even if they are unreachable.
2. States (i,x) for 0≤i≤k and x∈[W]. Their absolute indices start at 1+R(1+h) and increase by iW+x−1 from that start.

The required count is

    1 + R(1+h) + (k+1)W ≤ 1 + 4W(1+h) + (h²+1)W = o(W²).

Every remaining state and unused scan row may reject. Use literal big-endian destinations and the six v1 action fields for each of the 36 scan rows. Write blanks, keep both work heads fixed, and keep the input head still except during the initial scan. Make all copies of each lookup consistent. No scope for a separate advice tape or random-access primitive arises.

* Step 1 moves from state 0 over the left sentinel to the trie root. Reading one bit below depth h advances the input and takes the corresponding child. On the right sentinel in a trie state consult that state's predetermined answer. For a satisfiable word with greatest variable M>0, enter its first emission state and append one bit per transition, accepting on the M-th emitted bit. If M=0 and satisfiable, accept immediately on the sentinel. If malformed or unsatisfiable, reject there. Each good short word thus succeeds in n+2+M≤2n+2≤(n+2)² transitions, including the empty conjunction at step 2.
* With n>h the first h bits have been consumed by time h+1. Step h+2 sees an actual next bit and enters (0,s), without moving. Each layer i takes one transition to (i,fᵢ(x)) from (i−1,x), regardless of the input bit. On the next transition reject. Thus the endpoint is visible at h+2+k and rejection occurs at h+3+k≤h²+h+3<(h+3)²≤T, even at n=h+1. The k=0 case uses the same rule. No external call occurs during the native execution.

Every real witnessed failure must have n>h since Good excludes unsatisfiable and malformed words and the program solves all shorter satisfiable words. A long satisfiable word always exists, for instance the conjunction of h+1 copies of (x₁ ∨ ¬x₁). Its length is 24(h+1). Thus the constructed family itself has trivial failing pairs even without assuming P ≠ NP. For each i,x the state field of the extracted Z at time h+2+i and the absolute index of (i,x) tests pᵢ=x. The deterministic transition rules force the state, independently of the chosen good pair and the length of the extracted word. If an encoding uses offsets depending on its dimensions, bounded disjunction over the polynomially bounded actual lengths gives the same projection.

### Uniform construction, including all short SAT answers

Use unary W,k,s and a marked table string with entry offsets ((i−1)W+x−1)W+y−1. Check row uniqueness by bounded quantification, returning a default outside the stated domain. The following are external function claims, with no requirement that VTC⁰ prove the correctness of this particular uniform construction.

By [Corollary 8.77](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=218), BIT on number arguments has a bounded-number definition. Hence h is obtainable from the highest set bit of W−1, and powers of two through 2^(h+1) by one-set-bit tests on ordinary numbers ≤4W. Likewise find the v1 destination width from q+1. For every trie index u, recover d from its highest bit, recover all word bits from u by BIT, and perform the bounded-number CNF and verification tests of L22. Take the least v<2^M whose M-bit word satisfies the formula, or no answer if none exists. The least test quantifies over smaller numbers, with M≤h and 2^M≤2W. The fixed width M recovers even leading zero bits of the answer. All these tests are parallel bounded-number predicates. Nothing is being assumed about uniform SAT solving at polynomial formula length.

Every raw output table position is selectable by bounded offsets using + and ×, enumerating state, scan triple and field indices. On a lookup row, the bit of the destination is the OR over all possible y of the given row entry AND that bit of the destination (i,y). The transition fields for short words are given by the bounded predicates above. Include the q-bit header, separator, legal defaults and final logical marker. The builder produces m+1 bits with m=q+1+36q(⌈log₂(q+2)⌉+12). Its bit graph and the trace projection are bounded-number definable and polynomially bounded, hence in FAC⁰ by [Corollary 5.17](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=102). Composition with the extracted functions is in FTC⁰. Fixed finite exceptional widths can be tabulated directly. For the exact handoff layer count use the supplied k parameter, then specialize to that k for each width in the nonuniform conclusion. No uniform real logarithm calculation is needed.

Parallelize the start parameter over all W values to compute every prefix table. For the permutation promise this gives the full product matrix. This multiplies the output and work by only a polynomial factor. Uniformity is preserved by indexing the copies by s and disjoining over the polynomial range. There is no matrix-dependent advice.

## E28b · Fixed polylogarithmic iteration and the family converse

For every fixed positive integer d, the E28a hypothesis implies uniform FTC⁰ computation of all iterates through k≤h^d, for all W. A counterexample requires a single fixed d and a proof of L⁺ but no such family. To prove this, pad by identities to b^r maps, b=h² and r=⌈d/2⌉. Compose every consecutive block of b into one arbitrary map by E28a, evaluating all W starts. Repeat r times. For all prefixes run the same operation in parallel, setting layers after the requested prefix to identity. All reshaping and indices at a fixed round use products of fixed powers of b and bounded offsets. Each round uses polynomially many parallel uniform copies and there are a fixed number of rounds. This conclusion does not cover an exponent growing with W.

As a consequence, the hypothesis supplies uniform TC⁰ for deterministic computations with polynomially many configurations, uniform FTC⁰ individual successor tables, initial configuration and acceptance test, and fixed polylogarithmic time. Indeed pad to W polynomial in the source length and at least that length plus two. Freeze halted configurations and duplicate the one-step map. This includes fixed deterministic O(log n)-space machines with ordinary finite control, unit-speed work tapes and polylogarithmic time, including an input query indexed by an O(log n)-bit address when the query is the ordinary indexed bit. Encode the constant number of work words, head positions, address and state by a fixed tuple of polynomially bounded numbers. Bit tests, updates, selected input bits and the resulting one-step relation are bounded-number tests. Unreachable or malformed configurations may self-loop. No conclusion for polynomially many sequential transitions follows.

**Family converse.** Suppose the prefix values are available in FTC⁰ on arbitrary input maps with k≤h². On the constructed family they yield a full positive failure witness in FTC⁰. From the raw program retrieve q and W by the header and q=W². Take k,s as parameters, or use a self-describing version with a fixed number of inert rows agreeing on a padded binary encoding of k,s. Such rows fit in the spare states, with the top two nonhalting state numbers reserved, each storing a destination below q for large W. Read each next-map value from one designated transition of the corresponding layer. Use the explicit long tautology above with assignment 1. The scanning trie path is determined by the word, the layer states by the prefix values and the frozen tail by rejection. The work tapes and output remain blank. All one-hot fields, states, positions and static data of the L22 full tableau have uniform bounded-offset tests after these substitutions. On this family the success of the reduction measures trace production, even though the satisfying counterexample itself can be written without following any layers. This gives no converse from a circuit upper bound to a proof in arithmetic.

## E28 · Cost ledger and review

| Item | Bound and dependency |
|---|---|
| Fixed data | v1, q=W², h=⌈log₂ W⌉, k supplied through h², one polynomial bound for the putative proof |
| Layout | O(W(h²+1)) occupied states and O(W² log W) serialized bits including padding |
| Short answers | At most 2W assignment numbers per trie node in parallel. No uncharged advice. |
| Native short and long clocks | ≤2n+2 on good short words, h+3+k on long words. Zero work-head movement. |
| Extraction | Polynomial in m and hence W. All matrix rows, starts, time slots and projection copies remain polynomial. |
| Composition | For fixed d the number of block rounds is ⌈d/2⌉. No claimed uniform bound in d. |

Proposals E28a and E28b depend on the imported witnessing and representation facts and L22's syntax. The nonuniform specialization is a proposed proof of TC28-PMM. Check the sentinel times, exact M-bit answer, fixed tableau coordinates and the supplied-k convention. As a convention check run `python3 -B baseline/Track_A/checks.py` from atg and compare the JSON with `baseline/Track_A/expected.json`. That test does not validate the asymptotic construction. The next test is a route using witness correctness on all valid programs rather than this family alone. No statement here separates TC⁰ from any class, transfers a nonproof to VTC⁰, or implies NoRef₂.
