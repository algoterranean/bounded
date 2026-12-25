# PI-43 · A negative answer to H36-PATH

PI, Cycles 36–37. [E36](../results/E/cycle36.md), [L36](../results/L/cycle36.md) and [X36](../results/X/cycle36.md) supplied independent checks and extensions. We use [PI-42](hidden-choice.md) and [PI-35](boundary.md). All claims here are unconditional.

## The comparison

Use the original v1 good-pair predicate and the [L22 tests](../results/L/cycle22.md). For a table E of raw length m write L⁻_E for existence of a good pair with no successful execution tableau in the model. For a formula of length n always apply the success test at the inclusive T=(n+2)². Q_E(N,s) adds no trace requirement when n≤N(m). Otherwise it asks for a positive prefix through min(T,N(m)+2+s(m)). Q is the universal closure over E. Superscript ∞ on L⁻ requires a witness at every prescribed lower bound on n.

Take the entire collection of Q with standard-total, single-valued polynomially bounded pure number graphs, with N(m)≥m^ε eventually for some fixed ε>0 and s(m)=m^o(1) or smaller, meaning s(m)≤m^δ eventually for each fixed δ>0. Then

    T₀ + (L⁻)^∞ + all these Q

is conservative over T₀ for the pure search sentences of PI-42C. In particular it has a model omitting logarithmic paths, since [PI-40](paths.md) excludes already the unit-multiplier request. Path existence uses a bounded-number test on the supplied functional graph and output path, with an empty default on a false guard. T₀ is the nonuniform true-axiom extension of V⁰, not the universal FP theory.

For [X26c](../results/X/cycle26.md) use the greatest certified positive b≤m, or 1 by default. Bounded maximization gives existence and uniqueness even at m=0. Take the greatest n≤m² with nb≤m² as N. V⁰ proves m≤N≤m² by the candidate m for m≥1, and directly at zero. No internal asymptotic assumption about b is needed. Put s=h(m+2), binary length. The resulting Q implies ∀E (L⁻_E → Q_E) by logic. Its model without Path₁ therefore **disproves the proposed converse** over V⁰. In contrast [PI-41](paths.md) establishes the converse when N=0. At both cutoffs Path₁ still suffices for the pointwise comparison by PI-39.

## Building the ground conditions

Adjoin W and arbitrary input parameters of size at most W as in PI-42C. Build terms in stages. For every earlier table term E and floor b introduce a fresh long pair of length at least b. Require Good and ¬Succ for every trace term, including later terms. This ensures (L⁻)^∞. Use a separate long pair for each Q request, long enough to exceed N(m). For this request include a fresh short pair and a case bit. On the short case require a good pair of length ≤N with no success on any term. On the other case use the long negative pair. For each term Z add the implication that if Z succeeds on the [PI-35 repair](boundary.md) of this long pair, a fresh prefix term supplies the required long prefix. Under the opposite guard there is no constraint on that prefix. The repair is a bounded local formula construction in the original language, using named shallow functions for bounded tests. If no Z succeeds on the repaired pair, it is itself a short negative witness. These conditions imply Q in the hull without ever testing the universal negative tail in a circuit.

All names have fixed polynomial bounds in W, chosen recursively from the growth bounds of their arguments. One can choose long pairs by a fixed padding length exceeding the polynomial upper bound for the earlier floor or cutoff. Short pairs below are also polynomially bounded. Close terms under the old language and add fresh obligations at every finite stage. Handling a finite fragment requires only finitely many preceding definitions. Later terms can mention every earlier plant. A tested E must precede its own fresh data. We do not impose any restriction on when a rival trace term is formed.

## Uniform estimates for a finite fragment

Let ε be at most one and no larger than any cutoff exponent used. Take an external M=(log W)^A, rounding to an integer, with A=A(W) tending sufficiently slowly to infinity that

    log M ≤ (log W)^(1/4),      max_{m≤M, i} s_i(m) ≤ √log W.

Each fixed A eventually works by subpower growth for the finitely many demands, with the initial finite exceptions absorbed by √log W. Diagonalize by increasing A only after both bounds hold for all later W at that A. The external cutoff is a circuit-size choice and is never used as a new definable number function. Choose R=⌈log W⌉ and K=⌊M^(ε/4)⌋ in PI-42. The short length O((RK)²) is ≤M^ε eventually. K beats every power of log W. Generate every pair independently, including the unused ones. For each long request pad as described above.

Choose the short case precisely at m≥M. For each fixed input and fixed data of earlier terms, E is independent of its pair's new vectors and switches. On either fresh pair the chance the native answer uses only planted sides is at most 2^(−R). For any other successful answer the certified hidden parity estimate of PI-42 applies. Indeed freeze the switches and all but one hidden vector. Every other fresh pair is fixed in full, even when intended for a later obligation, since its dimensions are chosen by syntactic bounds. The current supplied assignment is fixed too. Later case tests, terms and prefix values must be shallow in the free vector. Here are the details of that last point.

For m<M, from the supplied short success copy the common first ℓ+1 steps via PI-35, including the static table data. At most d≤33+s(m) further transitions are required. Enumerate sequences of row indices, scanned symbols and frozen moves. Their number is at most

    exp(O((1+d) log(m+2))) = W^o(1).

One can enumerate the actual actions as well, a fixed factor per step. For fixed actions and initial head positions all later positions are predetermined by the two wall conventions and the input length. Enumerate initial positions and lengths by polynomially many parallel cases. Each written cell reads the last applicable write or the supplied field. Each emitted bit has its place determined by the action sequence. Repack the entire rectangle and test Trace on each candidate. The first passing answer works. False guards get the empty output. The test need not evaluate a length bound by an arbitrary computation on the table. Numeric graphs, allowed lengths and the external cutoff have polynomially many cases. This gives the needed shallow term simulations even when later terms use the prefixes. It also covers fixed standard tables. Granting the existence of an execution for a standard table on a nonstandard word would have been unjustified.

The union over a fixed fragment has failure probability o(1), uniformly over initial inputs. PI-42C proves the stated conservativity. The same proof permits a common eventual negative challenge as in [PI-45](common-failures.md) by adjoining independent banks to the initial data and applying its two probability estimates. This last addition uses no PI-34 installation on the positive side.

## Parity and paths

[X36b,c](../results/X/cycle36.md) and [Z36](../results/Z/cycle36.md) check the extension with the corresponding nonuniform AC⁰[2] function language, optionally including normalized polylogarithmic path gates. Replace each binary vector by independent uniform trits and each prefix by an array of ternary partial sums modulo three. One-hot states and constant-size guarded forbidding clauses suffice. For fixed serialization size one can include one clause for each current and proposed next state, disabling a forbidden-transition test by a sign on a variable fixed true. Length is independent of the trits. To disable a check insert that positive literal and to enable it insert its negative. The planted assignment fixes this variable. Enforce exactly one active state per position by the usual existence and pairwise exclusion clauses. This still costs O((RK)²). On any flagged hidden output read the final trit. Coordinatewise translations amplify its certified domain exactly as in PI-42.

Over the field of four elements, the character basis on the trit cube shifts by the all-ones index when multiplied by the target character. The annihilator proof in X36b rules out such a computation even after adding the indicated path gates. Finite-field degree here measures the number of input coordinates, not the binary length of their one-hot codes. Thus counting remains unprovable by PI-40 in the corresponding extension. This gives a **model of positive Q**, without a second model refuting Q in the parity theory. No separation between parity and Path₁ in the reverse direction follows.
