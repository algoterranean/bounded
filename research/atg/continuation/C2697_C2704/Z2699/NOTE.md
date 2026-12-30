# Z2699 — Object-PV transport for actual formed-view paths; proof-reply padding with explicit cap slack

This pass advances Z2691 in two distinct ways. First, the actual historical **object derivation calculus** now proves equality/substitution transport through arbitrary formed query bodies and builds/exhausts literal path guards; earlier Z2691 had mostly standard-evaluator equality and external compositional transport. Second, a genuine historical EF checker admits a nontrivial flexible proof-view family via unused arena nodes. We can characterize its cap-sensitive projection without asserting arbitrary proof-bit observation is harmless or assuming EF optimality.

## 1. Actual object syntax, not standard equality

Use archived `BinaryPVProof.Derives`, `BinaryPVFOL.Form`, `BinaryPVFormation.Term`, `BinaryPVDefiningAxioms.termAxiom`. These are historical finite-context syntax and natural deduction (including literal defining axioms and open PIND), rather than a new abstract proof relation. For any actual formed query body t of arity m, actual views a : Fin m → Term n, and object context Γ, the composition axiom and literal substitution prove

    Γ ⊢ app(compose t,a) = substTerm(a,t).

For each coordinate i suppose Γ ⊢ a_i=b_i. Array midpoint at k replaces exactly the first k views. Actual eqReplace with one new de Bruijn variable in the query application yields successive Γ ⊢ app(f,a)=app(f,mid_{k+1}), starting by reflexivity. Syntactic weakening followed by plug is identity for arbitrary formed Term; no uniform evaluator, no true-universal axioms and no induction over the inside of an arbitrary code in the object theory. The external Lean proof iterates the finite m actual equality rules. Hence

    Γ ⊢ app(compose t,a) = substTerm(b,t).

For arbitrary actual receipt predicate p(x) (including literal FOL bounded quantifier encoding), actual eqReplace in both directions gives transfer between p(app(compose t,a)) and p(substTerm(b,t)). These are **Derives** theorems, not propositions about evalCode on standard naturals. No extra object theory assumption beyond the input equality/receipt derivations explicitly required.

## 2. Actual path guard assembly

Given finite family of paths P, each a finite list of literal object receipts, define

    AllRows(rs) := r1 ∧ ... ∧ rj ∧ ¬⊥
    AnyPaths(P) := ⋁_{rs∈P} AllRows(rs), with final ⊥.

The actual historical object calculus proves:
- from actual Γ⊢r for each r on one indicated rs∈P, derive Γ⊢AnyPaths(P);
- for one paid marked tuple witness term t and actual per-row instantiated judgements Γ⊢r[t/x], derive Γ⊢∃x AnyPaths(P) by actual finite conjunction/disjunction and exI;
- if each syntactic path has a row r and actual Γ⊢¬r, derive Γ⊢¬AnyPaths(P) using actual orE and contradiction.

Combined with §1, any fixed literal view-factored student whose coordinate equalities and local pinning/proof-checker laws are derivable in this object presentation has literal receipt transport and path witness assembly within the theory. This is the actual missing *logical* step in the Z2691 alternate guard argument. It does NOT supply object definitions/derivations of a variable-size global Cook path circuit, physical tuple projection, standard ordinary EF soundness translation or a theorem that arbitrary KPT proof sources yield these coordinate equations. The family in this Lean lemma is externally finite, not an internally variable n-dependent disjunction. In a uniform polynomial source fragment one still needs actual formed serialization plus a target-theory verification of the family construction to use Z2675's NC_k argument in full generality. This is not a solved problem 5.14/5.15 or a uniform proof compiler claim.

## 3. Nontrivial proof-view freedom in the actual historical checker

A proof tag was the only allowed proof-reply observation in Z2691. An arbitrary observed bit can invalidate an otherwise valid proof and thus make local no-receipt guard unrelated to minimum EF proof length. However there is a useful physical exception for the literal historical `EFNative2545.checkEF` (same exact selected checker as D2538/R2561, **not** the original Oliveira proof numbering).

Let π be any accepted raw proof packet, A its decoded unique acyclic arena, h the number of desired metadata bits. The checker permits unused variable arena nodes. Among the first |A|+h positive integers j, at most |A| pairs {2j,2j+1} have either variable name already present: each bad pair needs an existing variable node, and pairs are disjoint. Thus choose h distinct unused pairs, append h nodes (opcode 2, variable name 2j+b), one per desired bit. Keep every old arena node, old index, proof line, premise, rule environment, and target end index *unchanged*. Re-encode count and appended nodes; suffix bytes unchanged. Metadata view reads parity of the final h variable arena names; all 2^h values are represented. The verifier checks each node's expansion size (logarithmic in |A|+h), its fresh key, and its acyclicity. No new proof-line references to these variables are introduced, so all old line variable-bound checks and old proof expansion totals are unmodified. Internal cubic checker cap only grows with packet length. Since positive node count and fresh names are O(|A|+h), prefix-coded physical overhead is O((h+1)log(|π|+h+2)); the exact old packet is never shortened by decoration. This includes actual encoded count change. If h=O(log(n+2)) and π polynomial in anchor n, extra size O(log²(n+2)).

This gives a **proof-view projection with slack**:
- any accepted decorated proof receipt with external cap C is an accepted proof within C;
- if any accepted original proof has physical length at most C−D, where D is an actual upper bound on the decoration overhead, every metadata view admits an accepted proof within C;
- unlike tag-only, equivalence at the very same cap is not automatic. In particular a proof only near the cap can leave too little room for this construction. No claim unsupported views cannot otherwise be achieved.

Consequently for a view-factored source that uses these particular metadata views (read actual decoded final h arena notes, not arbitrary raw positions), the impossible proof-slot guard gives a lower bound **C−D**, not necessarily C, on the minimum proof size for this checker. With adequate exterior exponent margin k−1<k, impossibility at C=n^k gives no proof at n^(k−1) for sufficiently large n; at superpolynomial Q cap, each fixed polynomial proof can be decorated if n sufficiently large. Use actual formula/anchor sizes and only the designated view. This is mathematically stronger than tag-only for selected checker. A local absence for a false φ remains semantically easy with an actual falsifier because every accepted proof is sound; any constrained proof guard implies unconstrained proof existence. The ordinary original proof-numbering transport and arithmetic proof of the actual bounded checker-decoder are separate needed inputs. Thus this does not imply independence for original Oliveira targets by itself.

## 4. Verification and scope

ObjectTransport2699.lean uses actual archived historical module BinaryPVProof. Fourteen clean principal axiom outputs (ordinary Lean axioms only), no sorryAx. Object derivations include actual composition, symmetry/transitivity, coordinate congruence, forward/back receipt substitution, packed existential introduction, and per-row exhaustion. Evidence is historical **object proof relation** derivation, not a serialized native KPT proof or closed global Cook correctness.

Native controls.py uses actual selected historical D2538/R2545 proof words. It preserves prefix nodes and raw proof suffix, encodes each metadata assignment for h=1..7, checks parity and actual checker acceptance and truncated rejection. 254 accepted decorated packets and 254 truncated rejects; original packet 239 physical bits, maximum added 92 bits, raw formula7 bits. Actual Lean checker cross-run on largest all-one decoration recorded separately. The fixture's original c=1 cap remains too short; decoration illustrates a slack construction only. Neither original unrestricted Oliveira open problem is claimed resolved. No push.

ProofPadding2699.lean additionally imports the actual historical EFNative2545 checker and proves seven audited endpoints: literal pushNode fresh variable insertion with explicit expansion cap, preserved old key/size/maxVar lookup, distinct labels and parity decoding, physical cap slack. These do not yet constitute a full Lean theorem replaying the entire decorated serialized packet for arbitrary original π; the external proof above follows the actual checker stages and the native cross-controls test the full packet. Final scope: **21 new verified principal printed endpoints** (14 object derivation + 7 literal arena, zero axiom-free; all ordinary Lean axioms), no sorryAx, no warnings/errors. Cross log includes historical dependency's own previous printed audits, not counted as new endpoints.
