# L2549: exact historical packed clock and pure arithmetic exponent equivalence in arbitrary PA

## Completed actual bridge

This cycle closes the reverse reconstruction from L2541 numerical power graph to the literal original paid packed clock. No standard-natural-number equivalence is used. For every arbitrary carrier model satisfying the six literal Peano axioms and literal full induction, all the following proofs pass Lean.

* `HalfShift2549.divAt_eval`, `div_at_succ`, `half_shift`: actual pure formula for arbitrary quotient after a variable internal number of divisions by two. An internal induction compares shift histories, proving division after i+1 corresponds to division of the half after i. This applies to nonstandard indices.
* `AppendBit2549.prepend_bit_zero/succ/highest`: for z=2x+r, with r∈{0,1}, the new low bit is r, every higher bit is the preceding bit of x, and a quotient-one marker shifts by one. Derived from actual quotient/remainder uniqueness, not assumed standard bit algebra.
* **`Comprehension2549.actual_marked_comprehension`**: given any literal pure PA formula f with free index and arbitrary internal parameters, and any internal bound N, there is an actual canonical marked numerical string of length N+1 with bit(j) iff f(j) for every j<N, and the marker bit at N. Proof performs literal full induction, building the word from high index down. This is a general arbitrary model marked comprehension theorem. No PA-external infinite bit sequence or standard-index recursion is used.
* `ClockPack2549.pack_cap`: take an independent actual β capped-clock history and form the original paid one-hot rectangle using the above comprehension. Address uniqueness is actual division/remainder uniqueness. Every row and terminal endpoint, marker and length, and clipped transition is checked.
* **`ClockPack2549.paid_clock_iff_power`**: for b≥1, existence of the literal old `PaperI.NativeFormula.clockFormula` witness iff τ≥1 and τ≤y for the unique internally recursive pure-arithmetic exponent graph y=b^d. Both directions apply even to nonstandard b,τ,d.
* **`NamedEquiv2549.actual_named_PA_exponent_iff`**: literal historical PA_TDec iff the same valid decision code, marked input semantics (all nonzero arithmetic strings), same original firstRecord and actual OrdinarySatI polarity, with the independently encoded primitive-recursive exponent graph instead of the paid bit rectangle. Positivity of elapsed t is extracted directly from the actual original firstRecord live-flags check, not an extra premise.
* **`AlternativeD2549.actual_PA_power_sentence_iff`**: exact two pure literal DFormula sentences are equivalent in every genuine PA model. The new literal `PA_PowerTDec` replaces the old clock-witness component with a separate arithmetic β-recursive PowGraph and elapsed bound, while preserving exactly the original terminal and SAT predicates and valid code. Capture-safe de Bruijn substitutions and all parameter environments checked. This is not merely an equivalence of two Lean predicates over standard naturals.

## Scope and remaining gap

The actual firstRecord predicate and ordinary SAT predicate are deliberately preserved while replacing the clock encoding. Further arbitrary-model comparison of those predicates to an **independently implemented ordinary Turing machine or BinaryTDec machine checker** remains open. The result does not itself yield PA independence or a PA-positive model. It is semantic equivalence in every literal PA model, not yet a derivation in a particular PA object proof calculus. Marked comprehension is established here; unmarked canonical V0 comprehension and full V0 satisfaction are not asserted.

## Verification

Lean 4.26.0, pinned exact prior archive and L2517/L2525/L2533/L2541 modules. Replay order HalfShift2549, AppendBit2549, Comprehension2549, ClockPack2549, NamedEquiv2549, AlternativeD2549. All 20 principal printed axiom checks ordinary foundational axioms only; no sorryAx. Source, logs, run script, and hashes retained. No commit/push.
