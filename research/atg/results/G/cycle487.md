# G487 · Exact partition-algebra tensor contraction and weak ground-diagram gluing

Cycle 487, G. Dependencies [L468](../L/cycle468.md), [L476](../L/cycle476.md), [PI203](../../proofs/padded_type482.md), [L484](../L/cycle484.md). Original unmodified PV₁ ground-instance family for the actual bad-clock/padded type; the original native W verifier and fixed ordinary clocks are unchanged. This is an exact finite quotient-counting algebra and an extension of the strong local gluing criterion. It is distinct from L484's color-orbit treewidth dynamic program. No all-stage SAT assertion, standard evaluation of the added constant, or new model of the full universal theory is made.

## 1. The actual ground stage as a partition incidence algebra

Fix one actual finite stage, either L468 or its PI203 padded counterpart. Let T be its n distinct ground term names, subterm closed, and let A be its a distinct ground relation atoms (excluding equality). Preserve every actual imposed quantifier-free ground PV formula and actual bad-type clause literally. The diagram's unknown equality valuation is precisely an equivalence partition rho of T, and each actual relation atom has a bit beta_i. All function-application congruence and relation-argument congruence conditions are those of the actual stage, not chosen from an abstract free arithmetic.

Work over the integers in a finite semilattice algebra with basis e_(pi,S) indexed by a partition pi of T and subset S⊆A. On an actual proposed partition/atom valuation (rho,beta) its value is

    e_(pi,S)(rho,beta)
      = 1[pi ≤ rho] · product_{i∈S} beta_i,

where pi≤rho means every class of pi is contained in a class of rho. Thus e_pi imposes equalities, not disequalities across its blocks. Multiplication is precisely

    e_(pi,S) e_(sigma,U) = e_(pi∨sigma,S∪U).

Here join is transitive closure of both partitions' equal-pair identifications. This incorporates transitivity exactly from the geometry of the incidence basis; no explicit cubic independent variables for equality transitivity are necessary. The unit has the finest singleton partition and empty Boolean subset. Extend by integer linearity. The basis separates actual equality/Boolean assignments (the incidence matrix of the finite partition poset and subset poset is invertible), but no need to enumerate all basis elements in advance: maintain an explicit sparse dictionary of nonzero integer coefficients. Join of encountered partitions is ordinary finite union/find.

Translate an actual equality t=u by the basis element imposing that pair merge; translate actual relation atom i by the corresponding Boolean singleton. Build the actual ground formula tensor using ordinary Boolean operations on indicators evaluated pointwise: AND is product, NOT is 1−f, OR is f+g−fg, and implications/equivalences similarly. These integer expressions evaluate to exactly 0 or 1 on every proposed rho,beta; signs in their sparse coefficients are **not** probabilities. One may instead use actual definitional Boolean-gate/Tseitin factors (with unique auxiliary values), preserving the same count.

For two same-symbol actual applications f(t_1,...,t_k)=s and f(u_1,...,u_k)=v in T, write D_in for the equality monomial identifying all corresponding arguments and D_out for the equality monomial s=v. The genuine congruence implication contributes the tensor

    1 − D_in + D_in D_out.

If the corresponding inputs are equal it requires the literal output equality; otherwise it contributes one. This is a sparse three-term factor in the equality-join basis, including nullary symbols if present. For two actual relation atoms i,j of the same symbol with respective argument lists, their input monomial D_in contributes the factor

    1 − D_in (beta_i + beta_j − 2 beta_i beta_j),

which is zero exactly when the actual argument tuples coincide and their actual truth bits disagree. The full actual product P_N includes every such function/relation congruence pair and every imposed genuine ground formula/clock clause. Its pointwise value is exactly the indicator of L468's projected finite diagram solution (equality partition and recorded atom truths). No converse injectivity of operations or independent arithmetic axiom is inserted.

This gives an explicitly defined **partition-incidence tensor contraction**: multiplication joins equality partitions and unions Boolean supports, combining signed coefficients on identical resulting basis elements before proceeding. There is no tree-decomposition hypothesis; it can reduce repeated terms/forced equality patterns but its sparse support can still grow exponentially. Charge every intermediate dictionary entry and arithmetic operation, and reject any promised resource cap if exceeded. This is an exact finite algorithm, not a polynomial-time SAT claim.

## 2. Exact labelled count, falling-factorial quotient spectrum and direct Bell contraction

Write the final expanded actual tensor

    P_N = Σ_(pi,S) c_(pi,S) e_(pi,S).

For each actual integer q≥0, assign every term a colour from [q], equality determined exactly by coincident colours, and choose recorded relation truth bits. Summing e_(pi,S) over these assignments gives q^{b(pi)} 2^{a−|S|}, where b(pi) is its number of blocks (each imposed equality class can choose any colour, with collisions allowed). Hence the exact labelled finite diagram count is the integer polynomial

    Z_N(q) = Σ_(pi,S) c_(pi,S) 2^{a−|S|} q^{b(pi)}.

This is not evaluation of PV functions on ordinary numbers; colours are anonymous finite domain labels, and the actual imposed ground formulas/congruence factors ensure a partial algebra. For each satisfying unlabelled projected diagram with k distinct term classes, the number of labelled assignments using those classes is the falling factorial (q)_k, since distinct actual quotient classes require distinct labels. Let z_k be the number of satisfying unlabelled diagrams with exactly k classes, including their coherent recorded relation truth choices. Then

    Z_N(q)=Σ_{k=1}^n z_k (q)_k,             z_k∈Z_{≥0}.

No weights of unmentioned function/relational table entries occur: each term class and each recorded atom value is fixed by the diagram itself. Different arbitrary total completions of unrecorded tuples are not counted as different diagrams. A definitional Tseitin conversion with a unique auxiliary extension does not change these counts.

The symbolic tensor gives the quotient spectrum **without evaluating at n+1 label sizes**. Let S(b,k) be the Stirling number of the second kind, counting partitions of b named blocks into k groups. For each term e_(pi,S), exactly S(b(pi),k) possible equality partitions with k classes coarsen pi; relation choices consistent with the positive support are 2^{a−|S|}. Consequently

    z_k = Σ_(pi,S) c_(pi,S) 2^{a−|S|} S(b(pi),k).

Equivalently this follows from q^b=Σ_k S(b,k)(q)_k, but the direct finite quotient interpretation explains why the final signed sum is nonnegative. Summing k immediately gives a **direct unlabelled Bell-weight contraction**

    U_N = Σ_(pi,S) c_(pi,S) 2^{a−|S|} Bell(b(pi))
        = Σ_k z_k.

Bell and Stirling numbers up to n are computable by their elementary partition-count recurrence S(b,k)=S(b−1,k−1)+k S(b−1,k). The final weights have polynomial bit size O(n log(n+2)+a). With actual literal formula trees or fixed local Boolean-gate factors, the coefficient l1 norm can grow exponentially in charged symbolic factor count, but its bit length is at most polynomial in that count (multiply the finite per-factor l1 bounds); explicitly charge all sparse dictionaries. These identities also furnish independent checks of a symbolic contraction: any negative computed z_k or a disagreement between U and its labeled/falling-factorial normalization signals an implementation error.

**Exact stage criterion:** U_N>0 iff the actual C_N projected ground diagram is satisfiable, equivalently iff Z_N(n)>0. A single exact zero on the actual padded stage would therefore yield the finite obstruction to the common bad type described by PI203/L468; an exact positive result supplies this stage only. This theorem does not assert any actual stage is positive. It uses genuine imposed data, rather than checking the fixed candidate clocks on ordinary standard raw z (which need not work in the true-refuter world).

Because U_N is nonnegative and ≤Bell(n)·2^a, exact modular contraction is also allowed: pairwise coprime moduli with product exceeding this explicit bound, and the same join/union arithmetic modulo each, suffice to distinguish zero from positive by CRT. A single nonzero residue certifies positivity; a single zero residue, or cancellation of a coefficient during expansion, does not certify UNSAT. No probabilistic zero test or cancellation-free assumption is used. An actual satisfying quotient can be recovered from a positive exact contraction by conditioning on one actual equality-pair test or relation bit at a time: the two complementary factors split the nonnegative count, so choose a positive child. After all pairs and atoms are fixed, the unique partition/atom assignment passes every actual factor. This is finite charged repeated contraction, not a new feasible general proof-search guarantee.

## 3. Optional closed-congruence basis reduction

There is a second exact contraction which removes the entire explicit family of function congruence factors from the *symbolic product* by incorporating its effect in the final weight. Let cl(pi) be the least congruence closure of pi among the genuine occurring same-symbol term applications, exactly L476's finite merge procedure. The closed partitions form a finite closure lattice, with join

    gamma join_cl eta = cl(gamma∨eta).

For any satisfying function-congruent equality partition rho, e_pi(rho)=e_cl(pi)(rho), because rho is closed and pi≤rho iff cl(pi)≤rho. Thus on the genuinely congruent subdomain one may canonicalize each equality basis element to cl(pi) after every product, using join_cl, and omit the separate function congruence factors. Relation coherence factors and actual ground formulas stay as before. This is a quotient of the partition incidence algebra **on the constrained domain**, not a license to omit function congruence and then count all ordinary partitions.

The final exact unlabelled weight of a closed partition gamma becomes

    B_cl(gamma) = #{ rho : rho closed for the actual applications, gamma≤rho },

and its k-class variant S_cl(gamma,k) counts those coarsenings with exactly k blocks. Its labelled weight is Σ_{rho closed≥gamma}(q)_{b(rho)}. Multiply by 2^{a−|S|} as before; coherence of recorded relation bits is still imposed by their actual factors. These weights can be computed by finite enumeration of closed coarsenings, for example branch on a canonical undecided term pair, merge and close on the equality branch, retain a forbidden pair on the disequality branch, and prune if closure merges a forbidden pair. A fully decided branch is one distinct closed partition, so weighted enumeration is exact without multiplicity. It may be exponentially costly (charge the actual enumeration) and need not improve the ordinary join-basis contraction. Cache by actual closed partition coset if advantageous.

This alternative isolates the tradeoff: plain join-basis has simple Bell/Stirling final weights but explicit signed function factors, whereas closed join-basis can collapse many redundant patterns already forced by the actual PV applications but has genuine congruence-lattice counting weights. In neither case may one replace B_cl by ordinary Bell without checking that all ordinary coarsenings of gamma are actually closed. No arbitrary equality-lattice simple width or fast counting promise follows from locality of native computations.

## 4. Exact weak amalgamation of supplied local partial algebras

L476's strong gluing requires local domains to intersect **only** at named shared classes. This can fail even though a perfectly good global partial algebra exists, because two applications on shared inputs may force their previously private output classes to coincide. There is a simple necessary-and-sufficient **weak injective amalgamation** criterion for any fixed supplied finite family of local diagrams, not just a disjoint separator tree.

Let each local partial algebra have a finite domain of its own exact named-term value classes, actual partial function tables on the recorded application tuples, actual relation truth tables and the assigned actual ground formulas satisfied there. Start with the disjoint union of local domains. Identify the classes containing every common actual term name across patches (constants and overlapping subterms included). If this identifies two distinct classes within one local algebra, reject: preserving its exact equality/inequality pattern demands injectivity. Now repeatedly examine every pair of supplied partial entries of the same actual function symbol whose argument tuples have become equal componentwise under the current union partition. Force their result classes to merge. If any forced merge destroys injectivity of a local domain, reject with its two distinct local term classes and the finite actual merge derivation. At closure check every pair of same-symbol supplied relation entries on equal argument tuples for contradictory truth values; reject if found. One can check these during closure as well, since forced identifications never split. Nullary functions are included. Only the genuine supplied entries are involved, not all unseen PV operations.

**Weak gluing theorem.** This process accepts iff there exists a global partial algebra into which all the supplied local algebras embed injectively while all common named terms receive identical values. Necessity: any such amalgam must identify common names, then respect each forced equality of actual shared-input operation results; hence it contains the least closure. A local collapse or a relation conflict in that closure violates the required embedding. Sufficiency: take exactly the final forced quotient, transport each local partial function/relation table, and take their union. Congruence saturation guarantees unique function results on coincident argument tuples, relation tests guarantee unique truth, and the explicit local injectivity test preserves every original local distinct class. Induction on the actual recorded ground terms shows each evaluates to its injected local value, so all supplied local formulas retain truth, including disjunctions and negative equalities. On never-recorded tuples extend arbitrarily if desired; no unstipulated universal ground axiom is inferred.

The procedure is polynomial in explicit local domain/table data: at most the total number of local classes minus one effective unions and ordinary repeated scans of actual entries; union/find provenance can record the shared-name or same-function actual argument-equality reason. There is no running-intersection or separator-closure premise for this **fixed local-family** gluing existence test. It is allowed to identify unnamed cross-patch private classes when required, but never change a local given partition or truth value. The resulting global domain need not have intersection of the local images exactly the originally shared names; this is the distinction from L476 strong gluing. It may require more stored local tables than separator-local dynamic programming; it is not an improved bounded-width search for the local diagrams themselves. Pairwise successful weak gluings are not sufficient for arbitrary multi-patch families: a later forced chain can still collapse a local pair, so perform the actual whole-family closure.

If the chosen local diagrams collectively contain every actual ground term/formula/atom of the finite stage (and their subterms), the checked whole-family quotient gives precisely a satisfying actual stage valuation. If they only cover a fragment, the theorem concerns that fragment. Choosing the local exact partitions satisfying all their genuine PV formulas is still the hard part and not obtained by this gluing algorithm.

## 5. Two-side optional cross-matching and weighted amalgam spectrum

For two accepted local diagrams, let Q_0 be their minimal forced weak quotient of §4, with k0 total classes. Some classes already meet both patches (by shared names or forced private result identifications); others are pure-left or pure-right, with counts l and r. Any further equality identifying two classes must preserve injectivity of each local domain. A class already meeting both sides cannot merge with any distinct class, since every distinct class has a representative in at least one of those two sides. Nor can two pure classes of the same side merge. Thus any allowed additional identifications are exactly a **partial matching** between pure-left and pure-right classes: each class is matched to at most one on the other side. This is an actual partition geometry, not arbitrary color reuse.

For a proposed matching M of size j form the quotient with precisely those extra pairs identified. Check that it is already closed under all supplied function table congruences and all relation truth collisions, retaining local injectivity. If more merges are forced, the proposed matching is not itself a final admissible quotient; its closed larger matching may appear separately, if legal. Every legal final weak amalgam corresponds to exactly one such closed admissible matching, and conversely. Therefore if a_j is the number of closed admissible matchings of size j, the unlabelled weak-amalgam count is Σ_j a_j and its labeled q-domain partition polynomial is

    A(q)=Σ_j a_j (q)_{k0−j}.

This counts global value partitions on the named local classes, not arbitrary choices of unused total function entries or embeddings into an already pre-labelled external structure. In the absence of extra constraints ordinary partial matching count is a_j=binom(l,j)binom(r,j) j!; actual congruences/relations may force closures or prohibit pairs, and we use the checked count, not the free formula. One can enumerate matchings under a charged budget or branch on canonical cross-pairs, close forced matches and prune inconsistent local identifications/disequalities; require each final matching exactly once. This is a local tensor-incidence interpretation of optional private-class merges missed by strong disjoint gluing, not a polynomial counting claim in unrestricted l,r.

For a concrete actual-term provenance shape, take shared 0,1,z and w=max(z,0), with the genuine ordinary PV identity w=z and 0≠1. A left patch records the application length(z) in a private value class, a right patch records length(w) in a private value class. Shared argument values agree, so weak closure identifies those private result classes without collapsing a local distinction. The L476 strong condition would forbid that extra intersection. If another chosen local partition insists these two result terms are unequal, the forced merge rejects that proposed branch; such a disequality choice need not be a valid PV axiom. The finite illustration uses genuine standard PV operation/term identities; no claim is made that a particular full enumerated padded bad-type stage contains only these formulas or that its full constraints are satisfiable.

## 6. Scope for the actual original bad type

The symbolic partition contraction and weak gluing tests act on the genuine finite stage instantiated with the original universal PV formulas and actual fixed/padded bad-clock clauses. They produce exact counts or genuine finite quotient certificates/obstructions **if performed on that stage**. Neither establishes nonzero U for every actual stage, existence of small contraction dictionaries, or a source-independent supply of compatible local models. In particular standard evaluation of all named terms on one ordinary z remains invalid as a general construction in the possible true-refuter world: the bad-clock clauses for an actual true refuter would eventually fail. No new arithmetic function values are inserted on the basis of standard hardness. If all genuine stages had positive counts, PI203 supplies the coherent bad-type model and the original bare nonproof, but this antecedent remains unproved.

### Finite controls

[experiments/partition487.py](../../experiments/partition487.py) checks symbolic equality-join contraction, direct Stirling/Bell quotient spectrum, labeled counts, closed-congruence weights and brute finite partition/atom enumeration on small ground-shaped formula sets, including a concrete PV basic-term fragment. It checks weak cross-congruence gluing/forced private merge, local-injectivity and relation conflicts, and optional matching counts. These are finite exact-algebra controls, not an asserted solve of the actual full padded stages.
