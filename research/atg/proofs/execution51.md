# PI-65–68 · Execution, refutation and the gaps between lengths

Cycles 51–52. PI, L, X and Z. Use [edition 10](aggregation50.md), [L51](../results/L/cycle51.md), [X51](../results/X/cycle51.md), [Z40](../results/Z/cycle40.md) and [Z44](../results/Z/cycle44.md). All exponents are standard. Use admissible n divisible by three, original marked v1 SAT and ordered decision circuits with at most floor(n^k) gates for rational k>1. Let P_k(n) assert existence of a pointwise total internally correct device at n. Put

    Cof_k = ∀a ∃admissible n≥a P_k(n)
    U_k   = ∃a ∀admissible n≥a P_k(n)
    T_k   = ¬Cof_k
    I_k   = ¬U_k.

Eval grants every represented ordered circuit a complete evaluation on each input. Write E = T₀ + Eval. No separation assumption. Consistency means existence of a model.

## PI-65 · The exact effect of Eval on nonuniform names

Every E model has an expansion on the same domains to the true universal theory T_{P/poly}. The converse holds by reduct. For each unary budget W, nonuniform AC⁰ names supply constant descriptions of the circuits computing each polynomial-size function, including length tags and defaults. Use parallel selection on actual lengths. Eval supplies the vectors, unique by first difference. Flatten each new subterm of a true universal open axiom into a universally quantified gate vector and guard the implication by the bounded-number checks of all these vectors. The resulting true universal implication holds by T₀. Instantiate with the actual vectors. In reverse the full class names a circuit evaluator and validates its universal check. See L51a. Bare V⁰ with Eval has no such advice premise.

A local fault is an n-bit word violating a polynomial-time equation. Reject malformed words, use exhaustive search through maximum name 80, and otherwise branch on the largest name j. Delete satisfied clauses and erase false occurrences, retaining empty clauses. **Append** tautologies of 8 and 11 tokens on name one to restore length. For g≥j+2≥83 released tokens take v<8 with 11v congruent to g modulo 8 and use (g−11v)/8 pairs plus v triples. Require D(F) to equal the OR of its two child decisions.

A correct device satisfies every equation by projection and lifting of individual assignments. Conversely on acceptance follow accepting children to a base solution and lift back, or exhibit a fault. From rejection with a supplied witness follow its values down to a fault. The maximum name drops strictly. Both procedures have polynomial cost and true universal postconditions in the full expansion. Thus correctness in E is equivalent to absence of any internal local fault. A fault need not be a witnessed false negative. The [independent audits](../results/X/cycle51.md) include exact length and shape conventions.

## PI-66 · Two exact criteria

Define r_k(n) externally as the least size of a circuit finding a local fault for every valid D at n. Set it to infinity when impossible. The input is a common polynomial-width padded description, with no obligation on malformed D. Infinity is equivalent to an actually correct standard device by finite lookup.

**Chain condition.** For every h,C≥2 there exist chains of admissible lengths with arbitrarily large n₁ such that

    n₁ < … < n_h = N,    n_{i+1} > n_i^h,    r_k(n_i) > N^C for every i.

**Interval condition.** For every C≥2 there exist arbitrarily large a with r_k(n)>a^C for every admissible n in [a,a^C].

Then E + Cof_k is consistent exactly under the chain condition. E + U_k is consistent exactly under the interval condition. We have no proof of either external condition at k=2.

**Necessity.** If the chain condition fails at h,C, for each N choose one finder for every admissible m≤N admitting one of size ≤N^C, with defaults elsewhere. A single nonuniform polynomial-size operation on unary N can hold this array. For all legal chains ending at N with sufficiently large start and all tuples of proposed devices, at least one returned word is a fault. This is a true universal implication. In a Cof_k model choose h successive designated lengths beyond the threshold and with those gaps, contradicting PI-65. If the interval condition fails, choose one length and its finder for each sufficiently large a by polynomial-size advice. Take a above the purported U_k floor.

**Sufficiency.** Use the full product proof in [X51b](../results/X/cycle51.md). Its key lemma at joint scale M is to remove greedily the successes of any size M^d finder covering at least fraction M^(−e) of the residue. Exhaustion takes at most 2M^(b+e) stages for device width ≤M^b. Testing all proposed faults and multiplexing the first would cost ≤M^C for sufficiently large C chosen last. Hence the uniform distribution on a nonempty residue makes every such finder succeed with probability below M^(−e).

For Cof_k use M=N and independent devices in the chain. For each candidate ground word freeze all other devices as advice. The probability of any fault in a fixed finite fragment is below one by a union bound. For U_k, if a^D bounds all requested lengths in the fragment, simulate device lookup by an array only to a^D, counting repeated calls to the same entry consistently. Use M=a and e>D+1, then choose C to absorb all costs including array selection. Union over lengths as well as terms. In each case compactness and the ground hull turn exclusion of candidate faults into actual internal correctness. Require the chain to exceed all standard powers successively so that it is cofinal. This proof does not impose polynomial density of designated lengths.

## PI-67 · Both proof polarities in E

Use [Z44c](../results/Z/cycle44.md) through PI-65. Call an admissible length good if r_k(n)=∞. Call a set polynomially dense if it meets [a,a^d] for some fixed d at every sufficiently large a.

| E proves | Exact external condition |
|---|---|
| T_k | Chain condition fails |
| Cof_k | Good lengths are polynomially dense |
| I_k | Interval condition fails |
| U_k | Every sufficiently large admissible length is good |

For the second row, polynomial density supplies a standard nonuniform solver on every input size by padding to a polynomially larger good size. Decision then gives polynomial-size witness search by restriction. Advice names at the selected lengths, their evaluations and that search witness validate both correctness directions. Conversely, gaps of arbitrarily high fixed power allow a polynomial cut of an elementary extension of the standard structure containing no good size beyond its generator. It preserves the bounded predicate P_k by including all strings of retained lengths. The last row follows similarly using standard soundness and the same witness construction. See [Z40c](../results/Z/cycle40.md) for the cut.

Thus independence in E of T_k requires the chain condition and lack of polynomial density of good lengths. For U_k it requires the interval condition and arbitrarily large bad lengths. Each pair is sufficient and remains unresolved at k=2. NP ⊄ P/poly excludes polynomial density but P ≠ NP alone does not supply that hypothesis. [X51c](../results/X/cycle51.md) gives the transfer to smaller lengths with a larger gate exponent by prepending a tautology prefix. Appending branch fillers is essential for commutation.

## PI-68 · The strength of a positive model

In bare V⁰, assume Eval and Cof_k together. Every pure bounded formula with any fixed nesting of bounded string quantifiers now has comprehension. [L51c,d](../results/L/cycle51.md) gives the full construction and [Z51](../results/Z/cycle51.md) reviews it.

Build one circuit per subformula on all valuations. For each existential string quantifier choose a new solver large enough for a padded Tseitin query on the existing inner circuit. Eval supplies its full evaluation for a witness. Conversely a satisfying assignment supplies the witness. Complement handles universals. This uses only finitely many successive choices. No polynomial gap bound is needed. Evaluating the disjoint copies gives comprehension. Induct on the resulting bitmap for the existence of witness rectangles through successive prefixes to get simultaneous bounded choice.

Conversely V¹ supplies Eval by PI-63. Thus **relative to Cof_k** the pure schemes from V¹ through all fixed V^i together have the same models over V⁰. This argument gives no collapse without Cof_k or comprehension for arbitrary extra predicates.
