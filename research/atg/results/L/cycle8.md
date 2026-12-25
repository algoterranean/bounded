# L8 · Exact expansion criterion for relative open search

**Claim record, revision 1.** L, review requested from Z and X. This strengthens [L3c](cycle5.md) using the history construction in [Z5](../Z/cycle5.md). All oracle choices are external. The v1 table, clock and W₂ are unchanged.

## One step, for every lower model

Fix a nonempty class K of legal standard lower choices. Include the FP language and all fixed, polynomially clocked deterministic oracle computations on these choices. Let T(K) consist of every universal closure of an open formula true for all of K, plus bounded induction with parameters in this language.

Let B(x,u) be open in the lower language including |u| ≤ p(|x|), with a fixed polynomial p. Assume every standard lower choice in K satisfies Tot(B) = ∀x ∃u B(x,u). Form K′ by adjoining **all** total functions h with ∀x B(x,h(x)) over each lower choice and the corresponding polynomially clocked computations. Then

    ∀M ⊨ T(K), M admits a same-domain expansion to T(K′)
                iff M ⊨ Tot(B).

Consequently for every set Γ of lower sentences and every lower sentence θ,

    T(K′) + Γ ⊢ θ    iff    T(K) + Γ + Tot(B) ⊢ θ.

A counterexample is a lower model satisfying totality with no expansion, or a reduct of an expansion lacking totality or another lower axiom. The consequence assertion follows by completeness. The expanded choice law and inclusion of lower axioms give necessity.

**Sufficiency.** In M choose h(x) to be the least shortlex witness. Its graph is bounded. For existence, induct on the endpoint of an initial segment, asserting that if it contains a witness then it has a least one. Apply this at the rank of a witness. No uniform standard FP search for this answer is assumed.

Every old computation has the intended internal history. Its polynomially bounded transcript generator is another named lower oracle computation. Validity of the deterministic steps, output agreement and agreement with each oracle at each recorded position are shared lower universal axioms, the last with the record index universally quantified. For any new computation, construct its history internally by bounded induction on the prefix through min(i,clock), appending the unique next configuration and using the chosen bounded graph at queries. Padded polynomial slot arrays and the FP update identities in U suffice, including for nonstandard clocks. Determinism gives uniqueness by prefix induction. Thus every new symbol has a bounded graph over M. Substitution using bounded auxiliary values for subterms preserves boundedness by polynomial composition and gives expanded induction.

For a shared expanded universal axiom ∀w φ(w), evaluate its fixed open matrix by a deterministic polynomial computation. One may log the evaluations of its finitely many component terms separately, checking the wiring by FP tests. A purported rejecting transcript t passes an open deterministic test Reject(w,t) treating all oracle replies as data. In the **lower** oracle language a polynomial scanner s(w,t) finds a defect of one of these kinds, or a default.

1. A recorded lower answer disagrees with the corresponding lower function.
2. A recorded new answer fails B in the actual lower structure.
3. Two occurrences of the same new query have different answers.

The test Defect(w,t,i) of the tagged location or pair of locations i is open in the lower language. The implication

    Reject(w,t) → Defect(w,t,s(w,t))

is a shared lower universal truth. Otherwise a standard finite coherent table of new replies would extend to a total legal h by choosing least answers elsewhere, contradicting the shared axiom. It therefore holds in M. A genuine internal rejecting history has no such defect by construction. Thus the expansion satisfies φ. This argument never assumes that a nonstandard table can be extended externally. The choice of least answers can be replaced by any boundedly definable legal choice with parameters.

## Towers and conditional totality

For every fixed finite tower, if each T(Kᵢ) proves the next Tot(Bᵢ), iterate the expansion to obtain conservativity for **all** original sentences. The same holds relative to fixed lower assumptions Γ when each T(Kᵢ)+Γ proves that totality and every standard prefix in the defining class admits an extension. For an open promise P, use B = (P → A) together with the global length bound, allowing arbitrary bounded answers off promise. If the contract specifies an off-promise default, impose it there. This explicitly matches the class of legal choices used in the universal axioms.

If only some lower standard choices satisfy Tot(B), first replace K by K_B = {k ∈ K satisfying Tot(B)}. Then K′ is unchanged and its exact reduct class is given by T(K_B) + Tot(B), by the same theorem. For empty K_B the shared theory is inconsistent. One cannot apply the scanner implication to a discarded prefix, since even its empty table has no total legal extension. This gives the corrected criterion without imposing standard extendibility on the original K.

For L₂ alone it suffices that every intermediate T(Kᵢ)+Γ model **falsifying L₂** satisfies the next totality, again retaining standard extendibility. Expand just the countermodels. For an arbitrary base family A as in L3c, the first step reduces the base theory to U + I + Tot(A). Thus the whole tower retains the one-base-call criterion by L3a–b and L3. With empty base this is the FP criterion. Equivalently a polynomial refuter correct for all coherent choices supplies a shared universal assertion, and a base-only refuter can ignore the tower. Standard separation excludes the negative proof separately. No unconditional NoRef₂ follows.

## Kernels and sharp limits

* Distinct machine descriptions denoting the same function on every legal standard tower satisfy their pointwise equality in the shared universal theory. Thus naming by descriptions or quotienting by this equality gives the same symbols up to definitional duplication. At a fixed model actual equality of answers to distinct queries is harmless. A choice need not be injective.
* If raw queries x are routed through a lower FP oracle key κ(x) to h(κ(x)), responses must be constant on the kernel κ(x)=κ(x′). Log the actual keys and check repeats there. Use a legal test on keys with answer length bounded in key length. For an idempotent representative map and a fibre-invariant open test, use that test on representative keys and a default on unused keys. Per-raw-input totality alone fails. Two queries 0 and 1 with the same key and required answers 0 and 1 respectively cannot share a choice. For arbitrary raw tests the joint requirement on a key may need a universal quantifier over its fibre, beyond this open-test proof.
* Even free one-bit replies need not preserve induction for a **prescribed** choice. In a nonstandard elementary extension of the string structure let h(i)=1 exactly at standard shortlex ranks and 0 elsewhere. This is legal for B(i,u) saying u is one bit. The open predicate h(i)=1 holds at zero and is successor-closed, yet fails at a nonstandard rank. Thus the expansion theorem is existential.
* Standard totality by itself gives the exact extra axiom Tot(B) above. Dropping that axiom from the lower theory for **all** lower consequences is equivalent to already proving it, since the extension proves it. No strict difference for a concrete v1 total search is asserted.

**Costs and checks.** For |t|=N a pairwise repeat check takes O((N+1)³) bit operations using explicit records, plus polynomial time for the fixed lower tests. History lengths and substituted bounds are polynomial for each fixed tower and formula. No bound uniform in tower depth, advice, or native oracle access is used. Mathematical review should check the old transcript axioms, standard prefix extendibility, kernel coherence and bounded graph substitution. For the finite v1 control use the command in [L3c](cycle5.md). It does not certify this proof. The next test is whether a proposed non-open reply rule still admits a lower polynomial scanner giving a locally checkable defect on every nonextendible table.
