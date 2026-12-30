# R2513 — nonvacuous weighted precision mechanism and a primitive ring-DAG-to-ER compiler

## Summary and scope

Actual checked primitive ring proof JSON, an executable translator to explicit ER (clausal Extended Frege-equivalent proof) and independently replayed binary-resolution proof bytes. R2505's weakness was that after checking charge sums it could refute the guard before demonstrating the powered scalar identity. We now separately certify an arithmetic power identity on *free inputs where no contradiction holds*, prove an exact necessity theorem for two places and increased precision in the scalar receipt interface, and compose genuine Boolean CNF row-weighted identity proofs with a receipt-only proof. This is meaningful proof transport, not evidence of an inherently superior proof system. Direct resolution solves the chosen CNF far more cheaply. No standard binary-modulus polynomial translator, native archival EF proof format, general ATA/BRCP availability, or PA/Oliveira theorem claimed. No push.

## 1. Weighted precision separation: exact, all k

Choose two actual row weights w₂=18=2·3² and w₃=12=3·2². For tensor power 2k, a balanced type involving k unit anchors and k row witnesses has coefficient w_i^k. Use moduli M₂=2^{2k}, M₃=3^{2k}. For every k>0:

- w₂^k is nonzero mod M₂, zero mod M₃; w₃^k is zero mod M₂, nonzero mod M₃.
- At lower precisions 2^k and 3^k both weights' k-th powers vanish.
- Product M₂M₃=36^k > 18^k=max_i w_i^k; this is strict R2489 balanced-anchor precision excess.
- More generally w=pq² for coprime p,q>1. The exact identity w^k p^j=p^{k+j}q^{2k} implies for j<k that p^{2k} does not divide w^k p^j; for j=k it does. Proof remove the coprime q^{2k}, then smaller power p^{k+j} cannot be divisible by larger p^{2k}. Thus if Q=1, every lower power j<k fails at the intended high precision. This demonstrates genuine need for complete p-adic gain of the k-copy identity relative to the fixed coefficient and target modulus, **not a proof-length lower bound or impossibility of alternative arithmetic proofs**.

`Precision2513.lean` checks these exact natural-number facts, including strict height and both-place divisibility, with seven printed audits (no sorryAx, only propext/Quot.sound/Classical.choice).

## 2. Nonvacuous arithmetic power proof, actual primitive source and ER

For free Boolean input bits x,y let Q=x+y (so Q=1 genuinely occurs, and there are no contradictory assumptions). For p=2,3 own w as above, prove

    w^k (pQ)^k = 0 (mod p^{2k}).

Explicit primitive ring proof generation `power_lemma.py` inducts over k, using associativity/commutativity to shuffle `(p^j * Q^j)*(p*Q)` to `(p^j*p)*(Q^j*Q)`, constant fold by the zero-input local rule, and applies congruence. Then w^k p^k is explicitly checked as 0 modulo p^{2k}. The identity is nonvacuous: Q=1 and any j<k gives nonzero residue with same w^k and modulus. Neither antecedent nor result depends on a prior guard refutation. This is the exact arithmetic lift that can be composed with R2497's externally established source relation V=pQ and idempotence V^k=V. However this pass does **not** emit the complete sparse charge-proof expansion V=pQ for R2497; the standalone power example has a genuinely free Q. The subsequent actual CNF fixture derives row V=0 more directly via chain identities. Do not claim a proof-relevant full charge/tensor derivation by joining those separate examples silently.

Actual k=3 proofs: 81 primitive source dependency lines each. For p=2 (M=64), 822 compact ER/RUP records, 106,504 bytes, 2,786 literal expanded ER records / 3,278 clauses. For p=3 (M=729), 1,661 compact records, 366,272 bytes, 6,355 expanded / 7,495 clauses. Independent checker fully replayed both; source terminal zero proof contains no input CNF or impossible premises.

## 3. Generic primitive ring-DAG-to-ER translation (paid numerical modulus)

`ring_to_er.py` concretely implements the R2497 explicit ring rule family: DAG refs, signed constants, +,×,−, eleven standard ring schemas (associativity, commutativity, distribution, zero, one, additive inverse and subtraction), gate definitions, constant modular congruence, reflexivity/symmetry/transitivity and congruence, and local truth identity on ≤12 genuine Boolean input indices. Boolean idempotence is an instance of a local one-variable axiom. `replay_ring.py` reads detached primitive source JSON, checks every DAG definition/reference, input prefix, ring schema, literal arithmetic, exact prior line index, local reference inclusion and truth-table identity, and re-emits independently verifiable ER. Compiler can skip unused proof lines after their detached syntax verification; source dependency counts explicit below. Translator supports pairwise bit equivalence for any terminal equation, detached CLI emits terminal zero fixture unit. All actual source objects use Boolean-input prefix then definition cells; generalized interspersed input format not implemented. This is a version of R2497 calculus, not direct Lean AST serialization or native EF parser.

Each residue value is a Boolean bit vector with one flag per reachable numerical residue (the circuit equality of those bits), domain proof (one flag true), and lookup gate tables for +,×,− mod M. Source expression circuits use shared refs, not expanded DAG. For arithmetic rule, prove actual output bit equivalence by local case splits on at most three supplied arithmetic operand values, and check each leaf via explicit unit-propagation certificate and any prior source equations. Congruence uses only two operand case sets; local Boolean truth on ≤12 variables checked separately before deriving local Boolean cases. Sym/trans are actual prior equality implications. There is no general PIT or theorem-proving oracle. RUP only an abbreviation: independent recovered checker expands it into literal binary resolution and weakening; extension definitions freshness and every actual resolvent checked again. Actual examples succeed. A theoretical paid construction uses at most M^3 operand cases per ring identity and O(M² log M) lookup gate size. M is bounded externally by a paid numeric bound; for M=p^{2 floor(log₂(m+2))}, fixed p, still polynomial in seed m. This is **not** a verified universal translator with complexity polynomial in log M alone. The implementation relies on RUP success and is not yet proven total for every legal primitive proof; every emitted proof is checked independently. No hidden claim of historical object-PV1 proof. Standalone R2497 kernel rule soundness was previously checked; this Python compiler is not a new Lean formalization of it. Standard ER is p-equivalent to EF, but historical EF bytes not emitted.

## 4. Actual two-row CNF proof with both receipt terminals in exact dependency graph

Choose two genuine chain CNFs, lengths 2 and 3: input unit x₀, clauses (¬x_i∨x_{i+1}), final ¬x_n. Gated residual disjunction uses selector s, clauses s∨C for row₂ and ¬s∨C for row₃, total 9 actual clauses. Its validity V_R=(1−s)V₂+sV₃, ω=18(1−s)+12s. Local clause P_i=1−x_i(1−x_{i+1}); prove prefix W_i x_i=W_i using local two-bit identity x_i P_i x_{i+1}=x_i P_i plus associativity and prior equality, then V_i=W_n(1−x_n)=0 by distributivity and cancellation. This is a concrete polynomial primitive ring derivation, no assignment enumeration. It is also directly and easily refutable; that is a significant negative comparison, not hidden by the tensor construction.

At each own place p, compile only its own row V_i=0 proof dependency, plus explicit scalar decomposition

    T=[(1−s)V₂+sV₃] ω^k
      =(1−s)18^k V₂ + s12^k V₃  (mod M_p).

The selector identities are one-bit checked local truth proofs. Own term killed by its actual row proof, other term by its literal weighted coefficient divisible by that place's modulus. k=2, M₂=16, M₃=81. Crucially each local equality proof has no input CNF assumptions, and only its own row proof is in its dependency subgraph. p2 uses 116 source lines, p3 uses 139; source files contain both row candidate proofs but compiler prunes to actual dependency closure. Standalone compact ER records 497/682, expanded 693/975, independent replay PASS.

`composition.py` produces a **separate actual ER proof with three free input bits s,v₂,v₃**, no source clauses at all. Compute both scalar-zero flags Z₂,Z₃ from those free bits. Derive conditional clause ¬Z₂∨¬Z₃∨¬R, where R=(¬s∧v₂)∨(s∧v₃). Each branch exclusion uses only its own place and local other-row bit case. This proof has 125 compact records, 4,675 bytes, 221 expanded records. Its free-interface necessity is rigorous: remove Z₂, pick s=0,v₂=1,v₃=0 and Z₃ true while R true; remove Z₃ use s=1,v₃=1. Both lower moduli p^k see zero for these valid assignments. This is a true separation of evidence *at the scalar interface*, not lower bounds for actual CNFs where alternative proofs can refute rows. Higher precision and both places are needed if only those scalar receipts may be used.

`merged.py` substitutes actual CNF row validity gate literals into the independently generated abstract proof via injective literal mapping, fresh extension gates, and mapped explicit RUP hint IDs. It builds canonical circuit bridges for actual residue–Boolean row validity, proves actual weighted scalar units, and uses the imported conditional theorem. **For final composition it forces exact RUP hints of both imported scalar units plus the imported conditional clause**, not opaque search for an alternative direct refutation. `audit_dependencies.py` independently checks that exact final resolution removes both negative receipt literals from the conditional, and that both actual scalar proof terminal units occur in its dependency DAG (930 clauses). No input CNF assumptions during entire 1,309-record identity phase. The actual 9 source clauses are then prepended with exact index shift, preserving all earlier proof records/hints, and actual gate correctness transforms them to positive residual validity, contradicting the identity-derived negative residual gate. The full proof ends in empty clause. The source proof is an actual combined weighted identity/refutation, not just inclusion of unused power lines after guard contradiction as in R2505.

Verified actual proof sizes:

| fixture | compact records | compact bytes | literal expanded ER records | literal clauses |
|---|---:|---:|---:|---:|
| weighted p2 |497|15,228|693|1,009|
| weighted p3 |682|23,121|975|1,499|
| free composition |125|4,675|221|355|
| merged identity (empty source CNF) |1,309|see artifact|2,220|3,036|
| actual guarded chain CNF refutation |1,320|80,362|2,263|3,088|
| direct same 9 literal CNF clauses |5|309|10|21|

All independently checked, including regeneration of expanded binary-resolution proofs and separate checks of sealed expanded files. Direct comparison (`direct_compare.py`) derives selector unit from each chain by plain unit propagation and empty. It is dramatically smaller: weighted expanded proof 226.3× more records, compact bytes ~260×. We do NOT claim an inherent overhead or no possible ATA advantage on harder sources. This fixture shows the arithmetic method works and exactly how its evidence combines, but simpler ordinary logic dominates here. A worthwhile next experiment needs a source where known direct proof techniques genuinely struggle; proving general receipt availability or lower bounds remains open. This is especially important for Oliveira 5.15, where a large proof composer is useful only if each fixed required roster still has polynomial-size externally available receipts.

## Reproduce and exact limits

`replay.sh` independently checks all seven main proof artifacts plus the identity phase, detached source recompile tests, and the dependency/countermodel audit. `lean.log` verifies seven named declarations. Prior recovery directory `../../recovery_20261230/R` supplies ER producer/checker base; not copied or modified. Python standard library, no SAT solver, no network, no GPU. No native Lean ER verifier claimed; soundness relies on actual syntactic resolution checker and standard ER rules. The new primitive converter and arithmetic proof should eventually be deployed on the full R2497 sparse modular-charge source (V=pQ with nontrivial local quotient), converting every sparse combination macro to explicit primitive ring lines, and then reusing the genuine k-power proof; that integration is **not yet obtained**. Current merged chain identities prove row UNSAT independently; the standalone power proof and free-interface precision necessity are nonvacuous, but neither implies inherent necessity of ATA in general proof complexity or an improvement over direct proof systems. No public push.
