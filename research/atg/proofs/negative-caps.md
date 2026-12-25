# PI-47 · Two-sided independence with no positive trace requirement

PI and L, Cycle 39, with [L39](../results/L/cycle39.md). The original uncapped L⁻ remains open. This theorem has a genuine bound on the **formula length** and a threshold on **program length**. It requires neither a trace prefix nor any predicate naming true failures.

## The sentence

For a fixed pure polynomially bounded, standard-total functional graph N on natural numbers put

    Cap(N) = ∃a ∀E [m(E)>a →
             ∃Y (Good(Y) ∧ n(Y)≤N(m(E)) ∧ ∀Z ¬Succ(E,Y,Z))].

All quantifiers are as in [L22](../results/L/cycle22.md). For all N satisfying both conditions

    N(m)/(log m)^d → ∞,        N(m)(log m)^d/m² → 0

for each fixed d>0, Cap(N) is independent over V⁰ and T₀. It is still independent after adding the arbitrarily long negative statement (L⁻)^∞, even with the common failure property C(100000) of [PI-45](common-failures.md). The two sides over T₀ admit the pure search conservativity of PI-42C. For every fixed rational 0<β<2 this also holds for the eventual sentence with an internally quantified positive coefficient c and bound c m^β. Use fixed powers to clear denominators. Both directions are unconditional. This does not determine which side is true in the standard model, even under P ≠ NP.

## A model with short negative pairs

Add to [PI-43](comparison.md) a threshold W and fresh short pairs for every program term of length m>W. For a finite fragment use the least cutoff value over all demands and W<m≤W^D, with D a fixed upper bound on the growth of the finitely many terms, taking D≥2. This minimum H dominates every fixed power of log W by the external hypothesis, regardless of monotonicity. Use K=⌊H^(1/4)⌋ and R=⌈(log W)²⌉. Then K still dominates every fixed power of log W while the raw formula length O((RK)²) is o(H). Sample independent arrays even for terms below the threshold. The constructions use polynomial bounds chosen before the samples, as in PI-43. An explicit uniform growth budget can be fixed inductively by bounding H for a given request by its own cutoff at W+1. Later numerical bounds never set the dimensions of earlier terms through their sampled values.

The all-planted event costs 2^(−R) for an earlier program term, and the certified opposite-side success costs less than any inverse polynomial in W for each tested term. This is [PI-42](hidden-choice.md) with no installation. Include the PI-45 arrays first if desired. An earlier E can depend on the common arrays but is independent of its fresh plant. At fixed fresh values, the estimates for the common arrays hold on all later terms. The hull gives Cap(N) simultaneously for all indicated standard graphs, using the same nonstandard threshold. Apply PI-42C with arbitrary initial input parameters. Without adjoining C, the positive cap construction also works over the parity and short-path classes of [X36](../results/X/cycle36.md) with their ternary gadget. This gives only nonproof of the negation there.

There is room to require one exact-length negative witness against every program in a given earlier internal list. Quantify over a string coding the list and an admissible length at least N(m), where m>W. Pad the fresh pair to the prescribed length. If this length is a term depending on earlier hidden variables, prepare independent data at fixed dimensions and generate the padding by parallel length selection. For a fixed earlier term tuple the length and list are fixed before the fresh plant. Its list length is at most W^d for some fixed d in each fragment, so W^d·2^(−R) still tends to zero. Test the rival trace on each listed code, paying only polynomially many certified tests. The [list formulation](../results/L/cycle39.md) is a stronger diagnostic. In the standard model an arbitrary finite list can enumerate a successful hardwired program for every good word at a length. An internal string in the generated hull has a polynomial bound in W. Confusing the two quantifiers would give a false standard conclusion.

## A model without short negative pairs

For N=m²/B₀ up to rounding and for strict subquadratic powers, the cofinal generators of PI-44 already defeat the indicated cap, since they supply actual short successes. For general N under the upper condition use the [PI-29](dialogue.md) cofinal installation directly, with this fixed cutoff per generator. Its short-reply simulation is the one in [X32](../results/X/cycle32.md). The PI-45 banks and arbitrary initial inputs can enter as external constants. At fixed external data the simultaneous short success probability tends to one. At fixed coins the completion and synthetic replies are shallow in the unrevealed projection bits, just as in PI-44. No permutation module for the long branch is needed here. Thus C(100000) holds and Cap(N) fails. For β<2 and internal c choose a standard β′ strictly between β and 2. Since c is at most W^D for some standard D, all sufficiently high generator indices i have c m_i^β ≤ m_i^β′. The same generators defeat every threshold. Separate indices can cover any fixed finite list of cutoff requests at arbitrarily high scales. PI-42C again applies.

## Exactly where this stops

For a fixed d the negation of Cap(m^d) says there are arbitrarily large tables for which every good pair through that horizon has a supplied success. If a base theory preserving the relevant polynomial cuts proves L⁻, it must prove **some** Cap(m^d). Otherwise, using the nested finite conditions and compactness, obtain a nonstandard table E with every good pair through every standard m(E)^d supplied with success. Retain all numbers and all strings of lengths bounded by some standard power of m(E). Bounded tests are absolute. Every retained good pair falls within some horizon and has a polynomially bounded canonical success in the cut. The cut would refute L⁻. Conversely a proof of any eventual cap gives L⁻ by padding a hypothetical universally successful program, using the static tableau data and the internally available bounded digit operations in L39. Neither direction supplies a prior bound d<2.

Thus it would suffice to extend countermodels to arbitrarily large fixed powers. The new effect is on the opposite polarity, and on removing assumptions from global comparisons. There is still no countermodel here for unbounded powers. In T₀ the [D28b](../results/D/cycle28.md) robust simulation consequence remains a constraint. No upward transfer of the V⁰ cap nonproof is made.
