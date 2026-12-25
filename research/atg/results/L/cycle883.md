# L883 — Nondeterministic short-index negative certificates and the proof-system alternative

Dependencies L876, L843, L850, Z866, Z834, L660/R630, E765. Main target the actual positive TotalDec model, not the negative countermodel L828. We weaken L876's E=NE demand to NE=coNE and then a relative total-search premise; give a separate route using only local infinitely-often short refutations, in particular ordinary length-optimal proof systems; and derive a concrete standard proof-size obstruction from hypothetical conventional negative provability. No derivation of any sufficient extra premise from P≠NP alone.

## 1. Replace deterministic exponential decision by nondeterministic complement verification

Use the actual FP unary native CNF generators g_i and FP witness routines h_j as in L843. IO-US is Z866's premise: every fixed FP unary CNF generator with infinitely many genuinely positive indices admits some FP unary verifying-answer routine on infinitely many such indices. Conditioning on any fixed P-decidable infinite unary neighborhood S is allowed by generating a fixed actual contradictory native CNF outside S.

Recall the padded universal NE language from L876. Its query z=(b,bin(m),1^t) contains literal clocked generator program b, short binary m, unary padding t. Run the fixed actual deterministic universal interpreter of b on unary 1^m through a cap of 2^t actual interpreter steps. If no complete terminal output by the cap, reject. Otherwise take actual raw output F, nondeterministically guess its genuine dense assignment and check the original V. This is one fixed language U in NE: unary index decoding, capped interpreter and all explicit candidate formula/witness checks take 2^{O(|z|)} elementary work. Invalid queries reject in the fixed convention. No polynomial-time decision oracle is used.

Assume standard **NE=coNE**, not E=NE. Thus there exists a fixed actual nondeterministic exponential-time machine K accepting the complement of U. Define a genuine FP relation R(1^m,F,c) by requiring certificate c to supply:

1. Literal query z=(b,bin(m),1^t) with actual binary/unary index agreement.
2. A genuine complete deterministic interpreter terminal transcript on this exact b and unary m, yielding exactly F, and actual elapsed ≤2^t under the SAME interpreter cap as U. Check on the supplied elapsed (binary bit length and equality at the endpoint, or supplied tally comparison); no 2^t word materialization.
3. A complete actual accepting computation transcript of K on this exact z, including its genuine nondeterministic choice sequence, configurations, transition/local tests and actual start and accepting terminal fields.

Verification is fixed polynomial in supplied records and actual input fields. It does not run K or the variable program to completion via an unbounded oracle. Because step 2 rules out a timeout-caused negative answer of U, actual U(z) is equivalent to ambient SAT(F). Accepted K computation really gives z∉U; thus R is genuinely **ambient-sound** against the original V. The argument does not require constructing a K accepting branch effectively in all m; only the separate certificate existence/verification is used here.

For each fixed clocked generator g_i with corresponding program b_i, choose a fixed t_i(m)=C_i ceil(log₂(m+2))+C_i large enough for its ACTUAL universal interpreter simulation with known fixed polynomial overhead. Its queries z_i(m) have O(log(m+2)) bits. The actual generator's complete trace is FP-producible in m. Whenever g_i(m) is genuinely negative, K has an accepting branch on z_i of length 2^{O(|z_i|)}=poly(m), with polynomial-size explicit transcript. Thus there exists a genuine R certificate of length polynomial m on every ambient negative index for this fixed i, though no uniform polynomial-time method of finding it is assumed. This is precisely the resource missing when an E decision decider is unavailable.

### Actual LCC coverage from IO-US

Start S₀=ℕ. Recursively for every fixed i choose an infinite P unary subset S_i⊆S_{i-1} and actual positive/negative certificate routines as follows.

* If g_i is ambient positive infinitely often in S_{i-1}, apply IO-US to the conditioned genuine original formula generator. Some FP h_{a_i} verifies on infinitely many m∈S_{i-1}; set S_i=S_{i-1}∩{m:V(g_i(m),h_{a_i}(m))}. This is a P-decidable infinite set; positive witness fixed; negative routine dummy.
* Otherwise delete the finitely many positive members of S_{i-1}; obtain an infinite P set S^- consisting entirely of ambient negatives. The finite exceptional lengths may be hardwired, with no claimed effective selection. For each m∈S^- an actual R certificate exists of length≤P_i(m) for one fixed polynomial P_i (by the preceding actual K bound). Form the FP unary native CNF generator H_i(m) encoding existence of such a certificate on F=g_i(m), using the actual fixed FP R checker and explicit polynomial bounded witness field; output a fixed contradictory CNF off S^-. The ordinary actual Cook–Levin/local tableau construction and native unary variable renaming have polynomial total size in m including every supplied trace check. Satisfying assignments project in genuine FP to actual certificate bits (length selector/normalization if needed); projection soundness checked by R. This generator is positive on every m∈S^-, so IO-US supplies an FP unary verifying assignment routine succeeding on infinitely many such m. Decode its actual R certificate (dummy on failures). The actual membership/verification success set within S^- is P and infinite; take this as S_i, with fixed negative routine h_{b_i}. No deterministic K branch search or negative oracle was assumed.

Choose a nonprincipal U containing all nested S_i. The L843 positive/negative coverage sets are U-large. Every incompatibility set is cofinite (indeed all indices) because R is genuinely ambient-sound. L843's actual fair finite pair enumeration then gives one genuine native decision code family with actual early terminal traces polynomial in unary m for each fixed represented key, and the SAME actual ordinary degree d=[m]. The fixed R checker is part of the actual source; a negative branch is reached only after verification of the supplied actual certificate. Thus:

**Theorem A. NE=coNE + IO-US implies genuine ordinary TotalDec in a canonical FP computational ultrapower (flat PV₁, separately sorted VPV/TV⁰), hence under standard P≠NP the conventional lower sentence is independent there.**

Neither computable common success set nor effective correspondence i↦witness program is required. This is genuinely weaker as an assumption than L876's E=NE + IO-US (E=NE implies NE=coNE), without claiming known strictness. No PH closure or arbitrary alternating conservation is asserted.

## 2. Relative always-positive search suffices with two-polarity certificates

Define DIO-TUS: for every fixed FP unary native CNF generator positive on **all** indices, and for every infinite P-decidable unary S, some fixed FP witness routine verifies that generator on infinitely many m∈S. Full IO-US implies this by conditioning the generator and using a genuine contradiction outside S. DIO-TUS is a relative-density version of Z866's IO-TUS; the latter asks only infinitely often on all ℕ, with no neighborhood guarantee. We do not infer DIO-TUS from plain IO-TUS or P≠NP.

Under NE=coNE and the R of §1, for each fixed g_i form one genuinely **always-positive** FP unary CNF J_i(m) encoding the disjunction:

    (tag 0 and an actual V(g_i(m),a))
        OR
    (tag 1 and an actual R(1^m,g_i(m),c)).

Use explicit fixed polynomial witness field bounds on both branches for this i. A positive original formula has an actual dense verifying assignment of width≤|g_i(m)|; a negative one has the actual R-certificate polynomial bound furnished by the fixed K machine. Raise constants for finite small cases; malformed native CNF words are negative under the actual verifier and the universal language/checker handle that convention. The actual native CNF generation and tag/payload projections are genuine polynomial bounded computation-tableau encoding, with unary names charged. A standard verifying assignment of J_i decodes a genuine actual positive or negative certificate, checked again by the respective fixed verifier. Thus J_i is always positive for all standard m.

Starting S₀ infinite P, at each i apply DIO-TUS to J_i on S_{i-1}, obtaining infinitely many verified outputs on a P subset S_i (test actual V of J_i). Decode both actual certificate routine candidates, use the selected payload on its tag and arbitrary dummy on the unused tag. The sum-of-branches coverage condition holds on S_i independently of which original polarity occurs. Choose U containing all S_i. R soundness again gives L843, hence:

**Theorem B. NE=coNE + DIO-TUS suffices for genuine TotalDec.**

This avoids even a hypothesis about witness search for arbitrary partially positive families. It does not show that bare IO-TUS can synchronize successes for infinitely many represented keys, and no density assumption is silently inserted into the latter. In particular, if no canonical FP hull has TotalDec and NE=coNE holds, there must be a single always-positive FP unary CNF generator and infinite P-tally S on which EVERY FP witness routine verifies only finitely often. This is an all-positive local almost-everywhere hardness alternative, distinct from Z866's depth-specific global family consequence.

## 3. Proof-system alternative: local infinitely-often polynomial refutations

A genuine sound complete native refutation checker R(F,c) is a fixed FP relation such that actual R implies no actual verifying V(F,a), and every standard genuinely unsatisfiable native CNF admits some c. Invalid raw grammar can be handled by the fixed trivial rejection/checker branch. The standard Cook–Reckhow optimality notions translate to this native presentation by ordinary polynomial tautology/negated-CNF encoding (actual unary variable names are fully charged). For a fixed checker R define the following structural local premise LR:

    For every fixed FP unary generator g and every infinite P unary S
    ALL of whose g(1^m) instances are genuinely unsatisfiable,
    there exists a fixed constant C such that infinitely many m∈S
    admit some actual c with |c|≤(m+2)^C and R(g(1^m),c).

LR asks for proof SIZE on some infinite subsequence, not an efficient proof finder, polynomial bound at every index, or one uniform exponent over all families. S is an actual P-decidable neighborhood, not an arbitrary infinite set of chosen unsatisfiable formulas.

**Theorem C. IO-US plus LR for a single genuine standard-sound FP refutation checker R implies genuine ordinary TotalDec.**

Proof: repeat the descending P-neighborhood construction of §1. Positive case identical. In the negative case S^- all-negative infinite P, invoke LR to choose fixed C with infinitely many actual R certs of size≤(m+2)^C on S^-. Form a genuinely FP unary native CNF encoding bounded R-certificate existence on g_i(m), with contradiction outside S^-. It is positive infinitely often by LR, so IO-US supplies actual verifying assignments infinitely often. Decode their actual R certificates by the fixed projection and verify. This gives fixed FP unary routines and infinite P success subset S_i. Thus L843's S_i coverage sets are U-large and conflicts globally excluded by standard R soundness. Its actual native first-terminal fair enumeration again yields TotalDec at same ordinary d=[m].

This is a local proof-size form of the effective safe-neighborhood co-cover route, not a polynomial proof-length requirement on all ambient negatives. The chosen polynomial proof bounds may differ for every S and g; no effective map of such bounds is used in the actual code (actual witness routines appear as fixed entries in L843's fair enumeration once existence established).

### Length-optimal proof systems suffice, with no p-optimal translator required

Suppose there is an ordinary length-optimal Cook–Reckhow propositional proof system, equivalently one standard-sound complete refutation presentation polynomially bounding proof lengths from every other such system. We mean existence of a polynomial bound on simulated proof length; no efficient proof-translation algorithm is assumed. For any fixed g and all-negative P neighborhood S as in LR, define a tailored actual sound proof system with two branches:

* On an explicit unary m proof with m∈S, output the actual negation of g(1^m) as tautology (or certify g as unsatisfiable), by fixed genuine FP computation. For nonmatching data output a fixed trivial tautology or reject in relation convention.
* Include an ordinary complete sound proof system as a second branch, so the system is complete.

Every such generated negation is standard true by the assured all-negative property on this particular S. The source contains standard programs g and S; we do not assume a uniform effective proof of that external semantic soundness for arbitrary descriptions. Each g(1^m), m∈S, has a proof in this tailored sound system of size O(m)+fixed fields. Length-optimality therefore gives actual proofs in the one fixed optimal checker R of polynomial length in m for all m∈S. This implies LR; IO-US then turns existence of those bounded proofs into actual FP certificate routines on an infinite P subset, as required in Theorem C. Hence:

**Corollary. IO-US + existence of a length-optimal propositional proof system implies genuine TotalDec, and with P≠NP conventional independence at the canonical endpoints.**

Prior comparison: Krajíček–Pudlák, [*Propositional proof systems, the consistency of first order theories and the complexity of computations* (1989), Theorem 2.1(i)](https://users.math.cas.cz/~pudlak/propositional.pdf#page=4), link length-optimality with polynomial proofs on sparse P tautology subsets and show NE=coNE sufficient for optimality. Thus our optimal-system corollary subsumes the NE=coNE + IO-US route as a standard hypothesis (Theorem A additionally gives the direct actual short-index nondeterministic certification and Theorem B uses a relative total-search premise). The LR property is a local infinitely-often polynomial-size requirement, rather than the global length-optimality condition; no strict implication separation is claimed. We do not claim the older length-optimality/proof-system results as new. The new content here is the explicit local proof-size-to-total-SAT model transfer, with genuine both-polarity native terminals and a single actual ordinary degree.

## 4. Concrete conventional-proof obstruction: local almost-everywhere proof hardness

Suppose IO-US holds and **no canonical FP computational ultrapower hull admits conventional TotalDec**. In particular this premise holds if the genuine conventional negative sentence Θ is provable in bare PV₁ or the corresponding actual TV⁰/VPV language, since all those hulls satisfy the endpoint universal axioms and genuine old-language checker interpretation.

Then for EVERY fixed genuinely standard-sound complete FP native refutation checker R, LR must fail (otherwise Theorem C yields such a hull). Thus there exist one fixed FP unary generator g and one infinite **P-decidable** unary set S, all of whose g(1^m) are genuinely unsatisfiable, with

    for every fixed C, only finitely many m∈S admit ANY actual
    R certificate of length ≤ (m+2)^C.

This is actual **almost-everywhere superpolynomial refutation SIZE hardness along that P-neighborhood**, not merely no efficient proof finder. Since actual raw formula length is bounded by a fixed polynomial in m, it also implies superpolynomial proof-size lower bounds in the actual formula length along S (the lengths must tend to infinity there, since completeness supplies finite proof lengths for finitely many bounded-size formulas). No uniform ability to locate the hard lengths beyond the P predicate S is asserted. In the fixed R=actual Extended Frege refutation checker under native-to-ordinary tautology encoding, it would supply such an EF hardness family; this is a conditional implication from a putative conventional negative proof plus IO-US, not an unconditional EF lower bound. The same logic yields NE≠coNE and absence of an optimal propositional proof system under that hypothetical proof and IO-US.

Prior comparison: Chen–Flum–Müller, [*Hard instances of algorithms and proof systems*, Definition 6.1, Corollary 6.5 and Theorem 6.7(b)](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/muller/Hard_instances.pdf), give the established equivalence between absence of optimal proof systems and length-hard sequences for coNP-complete languages, including strong length-hardness consequences for paddable languages. We do not claim our local hardness is stronger than these existing general consequences of nonoptimality. Our direct local statement follows by failure of exactly the refutation-coverage condition sufficient for the actual model; the new link is from absence of conventional TotalDec models (or conventional negative provability), under IO-US, to that proof-system regime. Likewise Z866's three-batch binary proof obstruction already forces failure of IO-US for that proof-depth class; our theorems do not extrapolate that depth argument to unrestricted proofs.

## 5. Scope and next target

All new sufficient routes concern ordinary variable-degree total decision, actual native terminal traces and original represented SAT truth. They do not add exotic clocks, replace genuine histories by proof labels, or prove fixed-degree-only variants. The model construction is at the genuine canonical FP endpoint expansion and weaker reducts; arbitrary finite PH closure remains separate. A Q-hull analog can be formulated with Q unary generators/routines and appropriate exponential bounds, but this report makes no new automatic Q or higher-level complexity collapse claim.

The main P≠NP-only target remains open. The new alternatives say that under IO-US one can obtain the required model either from NE=coNE or even only local infinitely-often polynomial refutations in one sound proof system (in particular length-optimality). Conversely a conventional negative proof under IO-US would force genuine proof-size hardness regimes rather than merely a shortage of positive witness generators. P≠NP itself is not known here to imply IO-US, DIO-TUS, NE=coNE, LR, or length-optimality. No novelty or Lean claim.
