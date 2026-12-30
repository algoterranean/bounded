# A1597 — Late-descriptor witness images, adaptive observation menus, and bounded-exponential actual prefix replay

This is a delayed-upgrade-specific constructive interface for A1589. It avoids identifying the whole early raw query family or globally bounding the degree of its SAT predicate. A later actual witness may have a descriptor selected from full later physical records; provided the descriptor has an independently bounded length and its witness-generation dependence on old residual witnesses has a short observed path, a fixed early provider can enumerate the descriptor and find a genuine candidate before the first raw occurrence's verdict. The exact original same-code self-fold remains total even with a controlled base-exponential provider. No assertion that arbitrary ordinary PV source has this property.

## A1597.1 Actual late witness image, not a global SAT classifier

Fix a structured A1558 residual group, inclusion-minimal nonzero label i, and conditional sole-live antecedent S_i. Let S be the genuine satisfying assignment set of old raw residual R_i, with old marked assignment data width m≤poly(n) for base input length n. Under S_i it is nonempty. Fix old public p (possibly with an existentially chosen polynomial-size witness menu from S) and actual same-code self-fold e(p,d) of A1589, constructed before any replay.

Fix one ordinary FP decoder

    C(p,e,u,K,a,η) = candidate marked assignment of actual raw K,

where a is an old residual assignment, and η a bitword descriptor. Code, literal degree and K are the real earliest raw inputs, never virtual projections. Decoder may reject/malformed; actual Val always checked.

For a regular delayed-upgrade failure of A1589, the later actual source submits genuine marked w on the SAME raw K previously answered NO. We only need a source certificate proving that this late witness is in a bounded decoder image:

    exists a in S, exists η with |η|≤B(n)+c ceil(log₂(|K|+2)),
    C(p,e,u,K,a,η)=w,

or the weaker assertion that the decoder produces *some* valid K witness. B is a fixed polynomial in original base length, c fixed. The descriptor may be computed from arbitrary eventual prior physical records, other source terms, complete visible code and positive witness feedback. It need NOT be reconstructible at first occurrence. A fixed early provider enumerates all bounded η and a candidate old menu, evaluates actual C and checks actual Val. Thus the late description is anticipated by ordinary finite enumeration, not by inventing later physical records.

There is no requirement on decoder completeness for unrelated SAT keys, fresh invalid challenges, or arbitrary theoretical source branches. The actual source proof must establish this image claim at every prospective delayed upgrade on the designated actual canonical path, using the actual final code and records and checked earlier Q premises. It cannot assert that future replay has passed or assume the very witness needed to pass a prior Q. At a genuine later upgrade its submitted witness is already an actual concrete valid word; the guard concerns its representation. If early provider finds a valid candidate, earliest physical answer would have been YES, contradiction to a delayed upgrade. For general finite E source, chronological coherence and off-obligation reply requirements remain as A1589.

Brute enumeration of all 2^m old assignments and test of original R_i gives a complete finite S domain under image property, with no efficient search assumption. The menu below avoids this cost and accommodates branch-local low-degree observations without analyzing entire early SAT query.

## A1597.2 Universal adaptive observation menu, chosen before code

For fixed integer D, choose a row basis of feature vectors ν_D(a) for a∈S, indexed by squarefree Boolean monomials of degree≤D over F_p (G1586). Store any actual marked a for each basis row. Menu M⊂S has polynomial cardinality ≤∑_{j≤D} binom(m,j), with genuine witness data polynomial in n. Existence under S_i follows finite linear algebra; no efficient construction from arbitrary SAT promised. It is chosen before constructing actual e(p,d). Source may inspect all menu/code bytes.

Suppose the actual successful decoder execution in §1 (with fixed p,e,u,K,η) is deterministic and reads old a only through an adaptive sequence of observations. The observations may be ordinary individual bit reads, or (more generally) bounded-degree polynomial maps h_j(a) over F_p, with output in F_p. Each later observation's coefficients/address can depend on earlier observed values and on all fixed public data. Along the particular successful execution, freeze those coefficients and desired values b_j. The cylinder

    χ(a') = product_j [1-(h_j(a')-b_j)^(p-1)]

is a polynomial indicator of matching all these observations, with degree ≤∑_j(p−1)deg(h_j). For bit reads over F_2 this is exactly the number of distinct observed bits (duplicate reads can be discarded). For actual integer linear observations modulo p^h, G1586's digit/Lucas equality indicator contributes degree at most p^h−1 per observation; sum the actual path budget, not just field rank. Work over Boolean a', reduce x_i²=x_i to multilinear form. If budget ≤D, χ(a)=1 on the successful old witness a. Basis spanning implies some real menu witness a' has χ(a')≠0 and hence exactly matches the observed values. Determinism now implies identical adaptive address/observation choices, branch decisions and final candidate output C for this a'. Any marker/length accesses fixed by original old assignment width have known values. Other old data dependencies must actually be included in the observation transcript; one cannot count a bulk checksum or arbitrary FP word operation as a single bit read.

This is a **branch-local** guarantee: other η, decoder paths or other old satisfying assignments may trigger full-word reads or high-degree predicates. We require only one successful decoder execution representing the actual late witness with total observation budget D. There is no need to prove that the global query predicate Val(K,C(a,η)) has low degree, which may fail even if a successful observation cylinder is very small. Early provider enumerates η and scans M, runs actual C, verifies actual Val; it need not decide whether any observation budget bound holds before evaluation. The path-specific budget is a source proof obligation guaranteeing coverage if a delayed upgrade would occur.

An explicit useful source pattern: later candidate is generated from an old semantic residual witness by a fixed deterministic decoder, with at most D adaptive queried bits/parities along the observed actual branch, and all remaining late parameters encoded into η, of logarithmic or polynomial base length. Coefficients, chosen addresses and η can be functions of full later actual code/records, with no read-pattern invariance. Since provider does not need the actual η in advance, this handles feedback through a compact later descriptor more broadly than fixed affine raw-query shape. General opaque FP operations that inspect entire old witnesses require an independently sound observation/decoder image proof, not a syntactic assumption. A short actual guard proof can use ROOT1591 branch-specific adaptive read traces to establish such a representation; but no record in that proof is substituted for a genuine earlier reply.

Equivalently allow a checked positive-degree slice certificate for the valid decoder output: there exists an F_p polynomial of degree≤D nonzero at a and nonzero only on old witnesses yielding valid decoded K assignments. The adaptive cylinder construction automatically supplies such a slice. This formulation accommodates local affine/Smith witness sections where a genuine later witness proves chart coverage. It remains weaker than requiring a uniform low-degree acceptance predicate for all raw keys.

## A1597.3 Physical resource extension of the actual challenge-aware self-fold

For η length logarithmic in n+|K|, menu size polynomial and fixed FP C, provider is ordinary FP and A1589/D1577 literal clock analysis applies unchanged. We can also use genuine **bounded base-exponential** provider, for polynomial B(n) as in §1, and still satisfy the original physical clock. This is a source-chronological extension of ROOT1567's standalone search budget, not an assertion that an arbitrary old source witness has polynomial-time retrieval.

Let β(n) be a fixed polynomial bounding B(n)+m(n)+1 (if scanning menu no m exponential factor is needed). The descriptor/candidate enumeration costs at most

    2^{Cβ(n)} (n+d+|K|+2)^A

for fixed constants C,A, including binary counters, raw verification and compiled native overhead. The additive c log(|K|+2) descriptor term contributes only a polynomial factor. Fixed p/code metadata and table length ≤poly(n), literal u reconstructed (d is its actual unary length), all explicit outputs polynomial in their input lengths. Each provider can be implemented as an actual finite bounded loop on those domains; no unbounded semantic search. Provider seed/menu and compact d fixed before source. If eta bound were polynomial in a huge earlier actual record or K length rather than base n plus logarithm, this estimate would not hold.

For A1589 earliest-match self-fold, totality still follows by strict earlier raw occurrence rank, independently of W winning or coverage. Quantitatively write U=2^{β(n)}(n+d+2). Induct over standard fixed r. Initial terms/code/u have size polynomial U. If earlier actual physical elapsed times, records and source data are bounded by U^{a_i} for fixed exponent a_i, evaluating next FP source term, provider, recursive earlier actual simulated histories and original record constructors costs U^{a_{i+1}} for a new external constant exponent. Indeed the provider factor 2^{Cβ(n)} is ≤U^C, and every remaining dependency is fixed polynomial in explicit lengths and actual elapsed work. Nested source replay depth/round count standard finite; no growing exponent depending on n,d. Thus the maximal actual canonical prefix costs at most U^{a_r}, and arbitrary input K adds at most a fixed polynomial |K| comparison/provider overhead. We obtain

    time_E(K) ≤ 2^{C' β(n)} (n+d+|K|+2)^{A'}

for fixed external C',A', including genuine actual physical simulation and packing costs (assuming the established generic original native compiler interface).

Choose d(n) a sufficiently generous polynomial in n+β(n)+2, for example C_0(n+β(n)+2)^2 with fixed C_0 chosen for C',A' and overhead. Then d≥A' and

    C' β(n) + A' log₂(n+d+2) ≤ d−A'

for all base n (adjust C_0 for small n). Since n+d+|K|+2≤(n+d+2)(|K|+2), it follows

    time_E(K) ≤ (|K|+2)^d

even for tiny raw K. This is the original literal unary degree clock. Physical history sizes may be base-exponential, not FP in n. No pretending those records are short: conditional Pass certificate under ROOT1567 symbolic sound proof interface establishes their existence and actual bounded execution using uniform fixed-program/clock reasoning, rather than listing enormous records. If the proof checker requires explicit physical prefix records, use logarithmic η + polynomial menu case only. The existence of short symbolic guard proof is a separate necessary source premise, not inferred from mere semantic truth.

## A1597.4 Conditional source consequence and exact limitation

Under S_i, choose actual old menu (or use exhaustive old S enumeration) and any independently justified bounded provider seed, construct fixed e,p,u BEFORE replay. At every regular fresh query A1589 passes naturally; repeated YES or invalid NO passes. If a delayed valid challenge to prior NO occurred, its source-certified bounded image and adaptive slice as above imply provider would already have found a genuine K witness at earliest occurrence, contradiction. Hence actual full Pass exists, without solving arbitrary earlier keys or knowing future actual descriptor at first occurrence. Physical totality independently established. Complete-pair aliases use actual coherent replies. If an actual source proof supplies such guards only up to the final round, combine A1581 terminal completion on the designated path; repeated terminal upgrades otherwise need the same image guard.

If short sound conditional proofs of this property exist for each structured negative tuple (or one full certified pruning path per UNSAT input), A1558 gives ordinary finite noncollapse under NP≠coNP. Common polynomial lengthwise advice may help provide decoder/seed/guard descriptions for actual code, and PH noncollapse covers the genuinely trusted advice regime of R1556; verified positive seed/witness menu need no trusted negative advice and can vary per input. No provider correctness assumed from NP≠coNP or PH alone.

An arbitrary late witness term can depend on exponentially long physical history through an incompressible descriptor or a decoder path that reads every bit of an old witness; the guard is not automatic from FP termhood or finite rounds. For fixed decoder/menu the candidate image is at most |M| times descriptor count; there may be valid raw K witnesses outside it (not a lower bound on arbitrary SAT algorithms, since other decoders can recognize K). Adaptive observations of fixed count are substantive: full injective checksum/header of old witness can distinguish every old assignment an unbounded-width source generates. Choosing a late descriptor or a new table after execution and inserting it into code changes earlier raw keys/records; exhaustive anticipatory enumeration is the actual permitted mechanism, not that circular repair. This note does not prove source coverage of arbitrary ordinary PV proof nor unrestricted independence.

## A1597.5 Scope of checks

Finite controls below use genuine small raw old residuals, F₂ monomial row bases, decoder with adaptive parity/bit queries whose other branches deliberately read all old variables, late descriptor enumeration, and explicit arbitrary marked CNF witness validators. They verify that successful short-read paths are represented in the preselected menu even when different adaptive addresses/coefficients are selected from a descriptor. Separate arithmetic controls check base-exponential clock inequalities. Lean checks elementary basis/cylinder coverage abstraction and descriptor image contradiction, not full native recursive compiler or unbounded complexity theorem. No push/commit.

Fresh executed totals: 436 raw old/late controls, 232 successful short adaptive observation paths and all 232 covered by preselected menu plus descriptor enumeration; 204 other high-read paths not assumed covered; 500 base-exponential clock inequalities. Four axiom-free Lean declarations, no sorryAx. Additional native_fixture.py uses inherited D1553 serialized physical table with positive menu payload and without it, two genuine first-terminal runs. The later challenge is of the same exact raw key and descriptor computed from actual elapsed terminal time and literal code bit; anticipation via enumeration succeeds with menu, deliberate upgrade occurs without it. This fixture matches provider sign for the concrete cases but is not the general recursive compiler. First printed line inherited D1553 import controls, not counted.
