# G399 · Weak-base, fixed-slot exact 3SAT witness projection

Cycle 399, G. Dependencies [PI-191](../../proofs/full_exponent394.md), [G391](cycle391.md), [G367](cycle367.md), original L22 native syntax/trace convention. User-priority formulation robustness. Exact marked v1, unary variable names, complete actual verifying assignments, inclusive Q(n)=(n+2)^2. This is a pure syntactic/geometric reduction and a concrete positive-search formulation transfer; it does not assume trace totality or establish the remaining negative-trace or decision-machine transfers.

## 1. Why a standard reduction is not yet a weak-base reduction

The ordinary SAT-to-3SAT Tseitin reduction uses auxiliary gates and variable-size output clauses. In the native unary-name grammar the lengths of those clauses vary, and computing all output start offsets by prefix sums is not automatically justified in V⁰. Similarly evaluating an arbitrary Boolean circuit is not an available V⁰ primitive. We therefore construct an explicit bounded-number relation for every output raw bit, with a fixed slot length and an auxiliary name derived from an actual original token position, not from counting earlier literals. Both directions of witness projection are proved using supplied strings only, without requiring either missing circuit evaluation traces or a variable-exponent clock certificate.

Below a token is one of the actual three-bit native tokens: clause open/close (0,1), positive/negative literal start (2,3), unary stroke (4), literal end (5). A native clause with j literals on names i_1,...,i_j has token length 2+Σ(i_h+2). All arithmetic is on bounded numerical terms and supplied well-formed syntax.

## 2. Genuine Boolean graph extension of an actual raw CNF

Let F have raw width n, exact native max name m≤n. Use base name range 1,...,M0 with M0=2n+2. For every actual literal terminator raw position t (0≤t<n, on its token boundary) assign auxiliary name y_t=n+1+t. It lies above every original name and is unique without counting anything. Positions not corresponding to literal ends have no defining equation. Let L_t be the actual literal ending there, recovered by the bounded syntax relation (sign at its start, number of contiguous unary-stroke tokens). Let s be the immediately previous literal terminator within the same actual clause if present; it is the greatest earlier terminator before t with no intervening clause boundary, definable by bounded-number tests.

Require y_t ↔ L_t if first literal of its clause (two CNF clauses). Otherwise require

    y_t ↔ (y_s ∨ L_t)

with three standard gate clauses (¬y_s∨y_t), (¬L_t∨y_t), (y_s∨L_t∨¬y_t). At each actual clause closing token, if nonempty require y_last true by one unit clause; if empty require an explicit contradiction (x_1)∧(¬x_1). These are all ordinary clauses of length≤3. Allocate a fixed number of slots to every raw position whether or not it is a literal/closing token; unneeded slots get harmless fillers below. No consecutive enumeration of actual new variables or actual emitted clauses is needed. The full Boolean graph is acyclic by raw position and each chain's local OR recurrence.

For any genuine verifying w of F, extend to all base names by copying the original first m bits, assigning unused original names zero, and setting

    y_t = 1 iff an actually true literal of w ends in the same clause at or before t.

The latter is one bounded existential over raw literal terminator positions, with actual original witness bit lookup. Assign all unused auxiliary/base coordinates zero. Bounded comprehension gives this entire string; it is not a general circuit evaluation theorem. Its local OR recurrences and final required unit clauses follow from the supplied verifier V(F,w), by actual clause syntax. No empty clause can occur on this branch because V(F,w) holds.

Conversely any satisfying assignment of these gate/output clauses restricts on the first m coordinates to a genuine verifying assignment of F. For each supplied clause, bounded induction on token positions using the actual local y_t recurrence proves y_t equals OR of actual literal values through t. The final y_last=1 implies some original literal true (an empty clause would produce the contradictory pair). This induction ranges over supplied gate values and bounded raw positions, not over a separately constructed evaluation trace. It is expressible in V⁰ by its bounded-number induction on the pure formula. Thus these actual affine/nonlinear Boolean graph constraints give an exact projection, including arbitrary verifying original assignments and sparse variable names. No guess of a canonical witness is forced.

## 3. Exact-three distinct-variable clauses, without tautological 2-clause padding

One may keep at-most-three clauses; to cover a stricter conventional variant use exactly three literals on distinct variable names, with no tautological clause. Shift every base name i to i+6, preserving its sign. Reserve the fresh helper names a=5,b=6 and fresh padding names d1=1,d2=2,d3=3,d4=4. Thus base coordinates occur in positions 7,...,M with M=M0+6. Normalize each length≤3 clause by dropping duplicates; on a complementary pair treat it as vacuous. A nonempty reduced clause of length three is retained. For two literals L,M replace it by both (L∨M∨a) and (L∨M∨¬a). For a unit L replace it by the four clauses (L∨ε a∨η b) over both signs ε,η. Every resulting clause has three distinct names (helpers fresh). Their conjunction is equivalent to the original clause for *every* value of a,b: if the original is false, the current helper values falsify one of the clauses. If true, all replacements hold. The same a,b may consequently be reused for all units/binaries; no exponential incidence copying. The empty-clause case was represented by two contradictory units above; after this conversion it is still unsatisfiable. Tautological or unused slots need not retain an original clause.

The two legal padding clauses

    P=(d1∨d2∨d3),   R=(d1∨d2∨d4)

have consecutive fixed native token lengths s=14 and s+1=15. Both are always satisfied by the extension choice d1=1, and constraints on these fresh d's cannot weaken projection onto any actual original clause or gate. They are not tautologies, contain no repeated variable and use only three distinct names. For each original raw position allocate, for example, 16 clause slots with room for the at most three gate clauses or two closing constraints and their at-most-fourfold conversions. A fixed slot identifier (position, index≤16) identifies its assigned clause, or P when vacuous/unused. Add a final slot explicitly containing (d1∨d2∨x_M), satisfied by the same filler choice d1=1; hence largest occurring name is exactly M even if n=0. M≥8 and all filler names exist in the full witness length M. When extending a genuine witness choose d1=1 and all other filler/helper bits arbitrarily, say zero.

Choose a fixed token-slot length

    B = 3(M+2)+2 + s(s+1).

Any leading actual three-literal clause C in a slot has token length c≤3(M+2)+2. Put g=B−c≥s(s+1). Let h be the remainder of g modulo s (0≤h<s) and j=(g−h(s+1))/s. Since s+1≡1 mod s, the result is an integer and j≥0. Append j copies of P then h copies of R to C. The gap equals j s+h(s+1) exactly. Thus every slot is exactly B actual native tokens regardless of the clause's unary names. The complete raw output consists purely of ordinary exactly-three distinct-variable clauses, including every filler. It preserves satisfying extensions and projection because fillers use only fresh names and the chosen extension satisfies them. No input padding is ignored by the actual SAT verifier.

The raw width is 3B(16n+1)=O((n+2)^2), polynomial in n. Each output raw bit lies in one token, one fixed slot, and one leading/padding clause at a calculable local offset. The index arithmetic uses quotient/remainder by supplied positive bounded s, B, s+1 as well as fixed 3,16; these are bounded-number definable and their existence/uniqueness follows by the elementary bounded division argument (choose maximal bounded j with j s≤g, then remainder<s). A position within a leading clause identifies its sign/start/end token or unary stroke by comparing its local offset to the at most three explicit literal boundaries. A position in padding uses the same comparison after division by s or s+1. Thus all output-bit predicates are pure bounded-number predicates of supplied F and index; V⁰ bounded comprehension constructs the exact marker-sized string R_3(F). No prefix sums over a variable array of raw clause lengths, no general counting of clauses, no witness-search computation, and no arbitrary string quantifier in the local test. If a total reduction on malformed raw words is desired, test wellformedness by the existing pure syntax predicate and use a fixed encoded contradictory pair of unit gadgets on failure.

**Projection theorem.** In V⁰, for each wellformed supplied F the constructed R_3(F) is a legal exact-three distinct-variable native CNF of fixed polynomial width. From every supplied V(F,w), the boundedly constructed extension W of length M verifies R_3(F). From every supplied verifying W of R_3(F), its actual coordinates 7,...,m+6 form a verifying witness of F. The proof is the bounded graph/OR-chain argument of section 2 plus the elementary helper and padding truth tables. It does not assert that either witness exists without the indicated premise. Externally the same reduction is ordinary polynomial time and has the usual search projection property.

## 4. CircuitSAT local-certificate interface

The same fixed-slot construction applies to an independently supplied proper conventional topologically indexed Boolean circuit descriptor with input, constant, NOT, AND, OR, XOR (or fixed binary gate basis) rows. Give each gate/input its shifted actual native variable name (reserving the fresh helpers/fillers below), insert its ordinary local graph CNF clauses in a constant number of slots per row, force the designated output true, and append the same length-regular distinct-three encoding. From a supplied input and **supplied local full gate valuation** that checks every gate and has output true, copying the gate valuation and choosing filler bits gives a native satisfying assignment. Conversely a native satisfying assignment gives a supplied accepted gate valuation and projected input. Both directions only check local gates on supplied values; ordinary circuit evaluability is used in standard semantics, not asserted as a theorem of V⁰. In particular one must not replace the local valuation premise by an unconditional V⁰ theorem that every arbitrary circuit/input has its evaluation string. This is a precise weak-base interface for a conventional CircuitSAT decision/search wrapper's trace compiler; by itself it does not translate failing execution traces from an alternative machine model.

The OR-chain special case in section 2 *does* admit a bounded-comprehension evaluation from a supplied original assignment because its values are explicit bounded existential ORs of actual literal truth tests. That tractable geometric extension is the reason the CNF projection is unconditional in the stated witness-relative directions.

## 5. Robust all-exponent positive-search formulation for exact distinct 3SAT

Let Good_3(Y) mean original Good(Y) AND the actual raw CNF has exactly three literals per clause on three distinct names. Keep the *same actual native full trace* and success verifier (on this input it is just SAT-witness verification). Define the guarded positive all-exponent variant

    Λ⁺_3 := ∀E∀d≥1 ∃Y [Good_3(Y) ∧
       ∀t,W (PowCert(n(Y)+2,d,t,W) →
           ∃Z(Trace_t(E,Y,Z) ∧ ¬Succ_t(E,Y,Z))) ].

There is no unary power-totality assertion: only supplied correct clocks are guarded. At d=2 the three-row certificate for Q(n) is explicitly constructible in V⁰ by bounded comprehension and its final value is exact. Therefore V⁰ proves Λ⁺_3→L⁺ by specialization, since Good_3 implies Good and the native trace convention is literally unchanged. No witness-format simulation is needed for this implication. This direction is useful precisely for transferring the earlier L⁺ nonproof to the restricted ordinary 3SAT language; the reverse formal implication is not claimed.

In the standard structure Λ⁺_3 is equivalent to P≠NP. If it fails, some fixed native E at fixed degree d solves all satisfiable exact-three distinct-variable inputs; ordinary finite simulation through the polynomial deadline and verification is a decision procedure for that language, accepting iff its actual returned assignment verifies. The projection theorem reduces arbitrary native CNF SAT to this language, and conventional SAT reduces to native unary-name CNF in polynomial size by dense name relabeling. Thus P=NP. Conversely if P=NP an ordinary polynomial-time search routine for SAT (by standard prefix self-reduction) handles every positive exact-distinct-three formula; compile to the fixed native machine with polynomial overhead and choose a sufficiently large fixed exponent d. In the standard structure its actual full valid traces always succeed at that certified clock, so Λ⁺_3 fails. No standard solver acceleration to quadratic time is asserted.

Consequently every already established intermediate theory extending the relevant V⁰ base that omits L⁺ also omits Λ⁺_3 unconditionally, and Λ⁺_3 is independent there conditional on P≠NP and the usual soundness/true-axiom argument. This avoids the unguarded power-totality obstacle and uses a stricter conventional SAT syntax. The actual central TV⁰/PV₁ nonproof, conventional decision-vs-search trace translation and negative-only trace variant are still separate; no inference from this syntactic witness projection to totality or to an unsupplied actual failing trace is valid.

## 6. Finite deterministic controls

[experiments/projection399.py](../../experiments/projection399.py) verifies exact fixed raw slot widths, original native parsing and V, distinct three-variable shape, supplied witness extension, and reverse projection via enumeration of the small logical gate/helper variables and direct verification of genuine padded clauses. It also checks the CircuitSAT local-certificate interface on small gate descriptors. This is a finite semantic/syntax control supplement to the bounded proof, not a Lean formalization.

### Additional mixed and restricted-syntax robustness corollary (PI-193)

Use the [PI-193 mixed-exponent sentence](../../proofs/mixed_exponent402.md), with its pure total short-prefix clock u(n)=n+g(n) and negative full-clock continuation predicate. Replace only Good(Y) by Good_3(Y):

    Φ_mix,3 := ∀E∀d≥1∃Y,P [
      Good_3(Y) ∧ Trace(E,Y,P,u(n))
      ∧ ∀t,W,Z (PowCert(n+2,d,t,W) ∧ Trace(E,Y,Z,t)
                 → ¬Succ_t(E,Y,Z,t)) ].

As before this is standard-equivalent to P≠NP: a standard failing machine/exponent has an actual full finite trace and short prefix on some positive exact-distinct-three input, since otherwise it would decide that NP-complete language; under P=NP the polynomial-time SAT search machine refutes the universal negative continuation on every such input at a fixed adequately large degree with genuine standard witnesses. In V⁰ specialize d=2 with its explicit power certificate and forget the extra syntax restriction Good_3→Good. This yields exactly the mixed fixed-clock L^g of PI-193 (not L⁺). Thus every theory for which that mixed nonproof has separately been established also omits Φ_mix,3, and conditional independence follows in the same sound theory under P≠NP. The stronger existential PowCert positive variant restricted to Good_3 also implies L⁺, although the guarded variant above avoids its separately identified unary growth artifact. Likewise any saturated/formulation-specific positive clock giving a V⁰-provably dominating actual clock supports the usual supplied-trace truncation.

More generally this is a syntax-restriction transfer for any native positive input class whose predicate implies Good purely in the base, whose language is NP-complete by an ordinary polynomial reduction, and whose genuine positive verifying witness is still the actual native assignment. Establishing the exact reduction above supplies one nontrivial strict syntax example; guarded all-exponent standard equivalence uses NP-completeness, while base implication uses literal trace/verifier identity. The conclusion for the mixed variant relies on its own independent L^g nonproof, not on L⁺ nonproof. Conventional decision-only SAT (including decision-only 3SAT) changes the success predicate from verifying output to correctness of a yes/no result, so membership in this syntax family is not a decision-trace compiler. No such implication follows by this restriction argument alone.

Finite control output: 40 exhaustive Boolean graph/helper projection comparisons, 10 full padded native raw/V controls, and 200 local gate valuation controls all passed.
