# R2521 — full primitive charge-to-powered-scalar derivation, and general affine contradiction transfer

## Result and exact scope

R2497 established mathematical charged local CNF divisibility and sparse macros, but did not emit primitive source proof. R2505 emitted actual graph ER, but its lifted-power lines could follow the already-derived guard contradiction. R2513 emitted generic paid-modulus primitive ring→ER and a nonvacuous free power lemma, but its actual weighted CNF was a simple unit contradiction and the full charged source was not converted. This cycle closes a substantial **stronger local transfer**: actual primitive R2497-style integral graph-charge proofs, including exact division and amplification lines, and a high-precision ER replay of the p2 local receipt. It does not prove broad ATA advantage, all-rows certificate availability, generic BRCP, or PA/Oliveira 5.15. No public push.

## 1. Actual source and primitive proof, not arithmetic analogy

Use the actual bounded-degree oriented graph CNF generator: triangle n=3, or n=4 cycle plus antipodal matching (degree three). Each edge symbol lies in F_p, p=2 or3, binary one-bit or two-bit (3 excluded). At v require signed sum S_v of incident decoded symbols equals selected charge c_v modulo p; c₀=1, others 0. Local clauses each exclude a forbidden tuple of at most six incident bits; actual CNF is concatenation, not semantic placeholder. Two rows gated by selector s use clauses s∨C₂ and ¬s∨C₃. Both places use the same exact row literal formulas (and actual input indices). n=3 gives 45 clauses, 10 input vars; matches recovered R2505 direct ER fixture literally. Unit propagation under either selector alone is stuck (zero newly forced vars), unlike R2513's unit-chain fixture. n=4 uses 236 literal clauses. No global assignment enumeration was used to make source proofs.

`charge_primitive.py` builds literal arithmetization P_v of the conjunction of local clauses, local quotient Q_v by finite interpolation over incident bits (maximum 64 assignments), and exact L_v=S_v-c_v. Named topological DAG refs preserve actual circuit sharing. Each local identity P_v L_v=p P_v Q_v and P_v²=P_v gets a checked localTruth rule on its actual Boolean input bits, with definitional expansions of P_v,Q_v,L_v. Let V=∏P_v, W_v=∏_{u≠v}P_u. Each local relation is multiplied by W_v and re-associated/re-ordered using actual elementary ring rules, giving V L_v=p V Q_v. Sum these using explicit distributivity. The literal sum of L_v cancels positive and negative edge symbols, leaving −1; the checker sees actual association/commutation proof records and additive inverse rules, not high-level sparse PIT. Thus −V=pVΣQ_v and explicit sign rearrangement gives

    V=pQ,   Q=−V Σ Q_v.

Also V²=∏P_v²=V using local idempotence and primitive AC reorder proofs. The genuinely used next source lines derive

    V=V^k=(pQ)^k=p^k Q^k.

Power congruence is explicit and coefficient isolation uses elementary multiplication shuffles (same algebra as R2513's standalone power proof). Neither V₂=0 nor V₃=0 (in either orientation as literal row-ref equation) is submitted in any source line. Thus the **primitive source dependency is actually charge divisibility → Boolean power → weighted high-precision scalar**, not a redundant power after a direct row-zero proof.

At weights w₂=18,w₃=12 and k=2, moduli M₂=16,M₃=81, use actual residual validity V_R=(1−s)V₂+sV₃, weight ω=18(1−s)+12s. Expand V_Rω^k and use two one-bit selector identities as before. At own place, substitute V=p^kQ^k and compute the literal coefficient w^k p^k ≡0; the other row's weight power is divisible by this modulus directly. This is the actual primitive derivation of the complete weighted scalar 0 modulo its place. Strict height and row-wise nonzero are R2513's checked all-k theorem. The other row's charge proof is absent from each source's dependency. Because no earlier row zero is submitted, the power proof is materially in the primitive derivation; numerical ER compiler RUP hints may still exploit earlier arithmetic implications by shorter routes, so no claim that every final expanded ER resolution derivation must depend on every intended primitive line. This is important scope discipline.

Actual detached source checker (previous cycle `replay_ring.load`) validated every ring/defn/congruence/local line and topology, and explicit dependency traversal verifies both charge division and power lines in the exact terminal proof DAG. Source records:

| graph n | place p | modulus | explicit primitive lines (all terminal-used) | DAG refs | literal gated CNF clauses |
|---:|---:|---:|---:|---:|---:|
|3|2|16|2,293|31|45|
|3|3|81|4,731|31|45|
|4|2|16|6,014|50|236|
|4|3|81|27,140|50|236|
|3|3|9 (low variant)|4,731|31|45|

Low variant a=0 uses weights 3/2, moduli p^k; high a=1 uses 18/12, moduli p^{2k}. Both exact proof mechanisms. n4 source JSON gzip retained; detached replay log `source_verify.log`. No claim of native archived RawParser exact binary serialization; these are literal ordinary bit-CNF lists with deterministic construction, matching recovered actual R2505 ordinary graph fixture. Transfer to marked native raw must compare exact literal compiler as in D2514. No Lean formalization of full symbolic source generator; detached concrete source checker is executable and local exact.

## 2. General affine-projection contradiction theorem

This is a useful broader source class than charge graph. Fixed p, bounded local arity, actual affine equations L_i(z)=0 mod p (e.g. literal XOR gates/linear constraints in an affine projection). Each local CNF predicate P_i and finite-table quotient Q_i have exact integer identity P_i L_i=pP_iQ_i, idempotent P_i. Suppose a genuine finite-field linear inconsistency certificate provides coefficients a_i∈{0,...,p−1} such that sum a_i L_i is a nonzero constant mod p. Scale so constant is −1 mod p; in integer expressions one obtains

    Σ a_i L_i = p A(z) − 1

with actual integer affine A(z), since all nonconstant coefficients divisible by p. This is verifiable coefficient equality from Gaussian elimination data, not oracle assertion. Lift actual local relations with W_i and multiply by a_i. Then

    V (p A−1)=p V Σ a_i Q_i,
    V=p V(A−Σ a_i Q_i),
    V^k=V, so V=p^k [V(A−Σ a_i Q_i)]^k.

Thus the same exact high-precision weighted receipt proof template applies to any provided inconsistent affine equation family, not merely oriented graph exact sum −1. Linear combination proof expansion can use polynomially many associative/commutative/distributive rewrites and explicitly checked constant coefficient arithmetic; each local truth rule uses fixed bounded arity or supplied paid literal gadget decomposition, not arbitrary dense truth table over all free coordinates. Actual raw construction, affine extraction and coefficient equality must be checked; never claim arbitrary CNF inconsistency follows from its affine projection. This handles specifically D2514 inconsistent-projection receipt branch, not arbitrary forbidden-flat union cover with consistent affine projection. A full primitive generator for arbitrary coefficient sum pA−1 was not emitted; the theorem gives the proof template and Lean core, while actual generator implements oriented charge special case A=0. No general EF simulation of D2514 sparse inclusion–exclusion count receipt is asserted.

`AffineDivisibility2521.lean`: 6 clean printed audits (propext/Quot.sound, no sorryAx). Checks local contextual product lift, actual finite weighted sum recurrence over rows, generic affine combination equality implication, positive-power idempotence, integral divisibility amplification, weighted modular zero given explicit divisibility pay. Does not formalize Gaussian elimination, actual graph enumeration or native PV object proof.

## 3. Actual proof transport and comparison

p2 n3 mod16 source translated by R2513 paid numerical modulus interpreter and independently checked:

- 14,165 compact ER/RUP records, 5,210 extensions, 7,554 RUP, 1,401 tautologies, 4,247,380 explicit RUP hints; raw compact bytes 23,615,219.
- Exact expansion: 70,428 binary resolutions and 4,706 weakenings, 81,745 literal expanded records, 92,165 clauses, raw 3,877,768 expanded bytes. `p2_verify.log` independent checker validates every extension and binary resolution. Gzip compressed proof artifacts preserve actual bytes. No input CNF assumptions; terminal unit proves the weighted scalar zero, not full two-row refutation alone.
- R2505 direct ordinary proof of same whole source (both places, same 45 literal CNF clauses) is 2,089 compact RUP records /443,112 bytes, 9,875 expanded ER records /11,144 clauses. Fresh recovery already replayed that proof, and this pass checks exact literal CNF equality. Single mod16 local weighted identity receipt is already roughly 8.28× the expanded records of whole direct source proof, no size advantage. This compares actual concrete compiler paths, not optimal EF complexity or a lower bound. The graph at least evades immediate unit propagation. No genuine hard-source improvement demonstrated.

A possible AC-canonical circuit shortcut was tested (normalize associative/commutative expression trees to shared canonical form), but it fails current RUP translator's congruence step when flattening changes operand groups. It is not an accepted proof or an efficiency theorem. See `canonical_translate.py`; no claim its output verified. Mod81 and optional mod9 p3 translator status follows in final sealing addendum. Full merged two-place high-precision actual graph refutation not asserted unless both local verification and explicit composition replay succeed. Current source layer plus p2 literal proof is a material step beyond R2505/2513 without hiding the remaining expensive compilation.

## 4. Replication and limitations

Historical paid compiler supports modulus M as numerical paid bound, not polynomial in log M for arbitrary binary huge M. Source proof size is polynomial in explicit bounded-degree graph data by AC sort/reassociation and local proof expansion; measured n3/n4 growth is large and not optimized. To use for BRCP requires uniform recognized affine-decomposition and paid polynomial certificate generation for all relevant actual source rosters or on a single favorable U. Source detection via Gaussian elimination works for affine contradictions, not general forbidden flat cover/NP. PA-scale prefix or Oliveira 5.15 not resolved. Files remain local. No push/commit.

### Final sealing addendum

Root requested loop closure after verified p2. Both original high-modulus p3 ER run and cheaper low-modulus p3 ER attempt were interrupted before any accepted output. **No p3 ER bytes verified or counted.** Their detached primitive source proofs and independently checked source log remain valid and sealed. AC-normalized shortcut failed current RUP congruence in exploratory run; unaccepted. Only p2 literal ER files are in manifest; p3 actual numeric source arithmetic theorem does not become an EF certificate until successful conversion and verification. `replay.sh` checks retained sources (including gzip n4), p2 RUP and expanded ER gzip proofs, and six Lean checks. Generation of p2 again from source: `python charge_primitive.py 3 2 2 /tmp/p2.er.json`; its output is large and may take a few minutes. The full independent artifacts are retained so checking need not regenerate the expensive trace. These are local verified outputs, no push.
