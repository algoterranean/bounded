# L2541: arbitrary-PA historical paid clock arithmetization

Goal: not another standard-natural-number equivalence, but direct semantic comparison of the literal old paid clock against an independent internal primitive-recursive numerical power graph, including nonstandard degree.

* `ClockLocal2541.clockFormula_actual_PA` evaluates the original `PaperI.NativeFormula.clockFormula` over the actual L2525 PA-derived word model. It gives exactly the marker, length, endpoints, one-hot rows, and clipped multiplicative transitions on the arbitrary PA carrier.
* `ClockExtract2541.paid_clock_extract` collects those one-hot row values into one internal β-sequence, using actual pure PA induction and L2533 finite choice. It does not enumerate only standard rows. The sequence starts at 1, ends at τ, has values ≤τ, and recursively clips b·v to τ.
* `Power2541.pow_graph_total_unique` uses a literal pure PA formula and actual β append induction to obtain the total, unique internally recursive power graph (starting 1 and multiplying by b through internal d). This is a numerical primitive recursive graph, not an external exponent or a presumed function.
* The intended comparison is `CapSeq` iff existence of an internal exponentiation result y with τ≤y (for b,τ≥1). Clipping satisfies min(τ,b min(τ,x))=min(τ,bx); literal PA induction compares the two encoded histories. For the converse, clip every actual power row and collect the result by PA finite choice.
* The historical formula itself entails the numerical exponent bound; the converse from internal numerical power to the **original packed bit rectangle** needs exact actual PA bit packing/comprehension. Neither arbitrary-model comparison to the complete independent machine Bad formulation nor PA positive model construction is claimed.

All proofs are written against actual imported historical formulas. No added arithmetic, β coding or standard-model assumption. See logs for check status. Local only; no push.

## Final verification and exact useful endpoint

Six source modules passed Lean 4.26.0; 16 principal axiom audits, no sorryAx. Replay order ClockLocal2541 → ClockExtract2541 → Power2541 → ClipPower2541 → NamedPower2541 and CapExists2541 (last two independent).

* `cap_iff_pow_bound` is the two-direction result on numerical β histories, valid in arbitrary literal PA models.
* `actual_named_PA_exponent` is the strongest exact native endpoint: if the literal historical `PA_TDec` holds in a genuine PA model, there exist one actual valid decision code a and internal d≥1, such that every nonzero arithmetic input z has true/false native firstRecord with matching actual `OrdinarySatI` polarity, and actual internal elapsed t≤y for y equal to the independent total unique primitive-recursive internal power graph of (n+2)^d. Here n is the original quantified trace length parameter (not externally substituted). The original firstRecord remains; an additional bridge to directly computed machine runs is not implied.

The binary word re-encoding missing direction would follow from exact arbitrary-PA bounded bit comprehension, with explicit row addressing and marker, and is the natural next formalization. Neither this result nor the prior model interpretation is by itself independence from PA.
