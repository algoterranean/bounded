# L748 — Finite actual reply protocols characterize a positive-ambient extension of the bad hull

Dependencies L460, L692/Z697, L732/Z737, L740/X747 and Cycle618. Use T=bare PV₁ and exactly equivalent U, V=actual ValidShort606, B=actual Wshort606, R(e,p)=¬V(e)∨B(e,p), L₂=∀e∃p R(e,p), A_P(c)=¬V(c)∨∨_{t∈P} B(c,t(c)), C_P=∀c A_P(c).

L460 flagged the stronger ambient goal: M⊨T+L₂ with c valid and all LPV c-term exclusions, then c-generated hull H⊨T+¬L₂, while M has a witness outside H.

Define fixed finite actual LPV query terms e_i(c,p_<i) (i≤m) and Tr_S(c,p)=∧_{i≤m} R(e_i,p_i) ∧ ∧_{j<i≤m}(e_i=e_j⇒p_i=p_j). A legal transcript uses genuine native witnesses, exact raw code equality, and no clock change or assumed length/time bound.

**Theorem.** T+L₂⊢C_P iff there exists a finite S with T⊢∀c,p(Tr_S→A_P(c)).

Forward: add fresh unary Skolem r with universal R(e,r(e)); this expansion is conservative over U+L₂ by choosing a witness for each e in each model. Universal Herbrand/ground compactness with equality for U+R+¬A_P(c) gives finite inconsistent instances. Collect EVERY r-subterm in all selected U and R instances in strict subterm-first order r(u_i), one per syntax. Replace nested earlier calls in u_i by p_j to get genuine e_i. Include R replies for ALL calls (extra checks harmless), and pairwise congruence. If M⊨U and failed portfolio plus Tr_S, define partial r(e_i^M)=p_i, well-defined by equal-query congruence, extend arbitrarily outside the finite list (no claim all outside replies valid). Structural induction over selected ground terms gives flattened values; all used R and U roots hold, equality is genuine, and ¬A_P holds, contradicting selected finite inconsistency. Thus transcript implication is true in every U-model, hence T-provable by completeness.

Reverse: in M⊨T+L₂ and any c, take replies successively, reuse an earlier reply on repeated query key, otherwise use actual R witness (can use 0 on invalid), obtain Tr_S and hence A_P(c). Completeness gives C_P. m=0 exactly bare coverage proof; m>0 does not replace oracle replies with terms on c.

**Stuck query corollary.** In ANY T-model with failed P, every legal response path for a certified S must get stuck by m. The first missing response must be an actual valid code e_i with ∀p¬B(e_i,p), new relative to previous keys (invalid code always replies; repeated key reuse); may differ from c and depend on witnesses outside c-hull. Thus actual perfect machine, not resource-budget escape.

**Exact stronger model criterion.** The following are equivalent:
1. M⊨T+L₂ contains the full c-term bad type.
2. For every finite P and EVERY fixed finite actual S there exist M_{P,S}⊨T,c,p with ¬A_P(c)∧Tr_S.
3. Every finite genuine U-ground stage for those open transcript constraints is SAT, with c,p_i fresh constants, including all finder/equality/congruence roots.

1→2 via successive choices; 2→1 by theorem excluding T+L₂ proofs of every C_P + type compactness; 2↔3 by ground compactness/term quotient (new reply constants not adjoined to final c-generated hull, and can be outside). Can use different models for each P,S; cofinal nested stages suffice. A new concrete tensor/source target allowing arbitrary nonstandard replies; success from P≠NP would prove the bare L₂ nonproof AND stronger simultaneous ambient property, but nothing here supplies these SAT diagrams. Ambient criterion is stronger than absolute L732 model criterion; no strictness claim for actual relation. Logical counterexample to inferring it from bare nonproof: pure equality + unconstrained unary D + 0, all x valid, B(x,y)=D(0)∧y=0; totality unproved but implies singleton C_(0), so no positive-ambient bad type (toy only, not PV). No true-NoRef assumption, no new proven nonproof, no machine-authenticated theorem or rerun.
