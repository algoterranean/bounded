# L902 — Hard-input computational hulls and genuine reduction-to-anchor certificates

Dependencies L843 (exact unary computational-hull criterion), L888/L895 (blacklist and guarded negative certificates), L815/L835/L816 (actual finite literal/native execution), Z896 (relative modulus barrier), L660/R630, E765. We leave the purely unary canonical FP index class and obtain an actual internally negative hard anchor from **P≠NP alone**, by using an ultrafilter over standard raw inputs. New exact finite-parameter computational-hull characterization and a genuine compatible negative verifier based on actual witness-preserving reductions to that anchor. A coverage/completeness premise remains; no P≠NP-only TotalDec model claimed.

## 1. A genuinely hard represented positive formula from P≠NP, without unary hardness

Let I be the set of actual standard genuine raw marked native words (one can take all binary words and the original malformed convention). Standard NP-completeness of the fixed native CNF verifier is unchanged. Enumerate all actual clocked ordinary FP binary-input witness routines h_j(x), j≥1. Under standard P≠NP, for every finite portfolio of these routines there are INFINITELY MANY actual satisfiable native raw words x on which none verifies. Otherwise one ordinary FP algorithm tries that finite portfolio and the original verifier, hardwires a genuine verifying answer for each of the finitely many exceptional positive words, and rejects if none found. It decides SAT in P, contrary to P≠NP. This uses all actual standard raw inputs rather than a fixed FP unary generator of difficult inputs.

Thus the sets

    {x : SAT(x) in standard arithmetic},
    {x : ¬V(x,h_j(x))} for every fixed j,

have infinite finite intersections. Choose a nonprincipal ultrafilter U on I containing all of them. Length |x| tends to infinity along U because there are only finitely many words of bounded length. In the genuine actual standard FP-expanded structure take the corresponding ultrapower, then its computational subhull M consisting of classes [f(x)] for all fixed ordinary FP word functions of x (and actual unary-number output functions in the separate sorted interpretation). Closure under canonical FP operations is ordinary finite composition, so it models the true universal FP expansion, hence flat PV₁ or separately VPV/TV⁰ in the usual interpreted old language. The index x itself supplies a genuine raw word X=[x] in M.

Every actual represented verifying assignment for X would be some h_j(x) with its verifier true on a U-large set, contrary to the chosen filter. Thus

    ambient ultrapower ⊨ SAT(X),       M ⊨ ¬SAT(X).

This is unconditional *given standard P≠NP*, without IO-US failure, unary-generated search hardness or a conflict modulus. It does not follow for the unary FP hull unless corresponding unary hardness is established. No formula self-certification or fake trace is needed for this negative witness. The hard anchor X may have a different ambient verifying assignment at each x; there is no single actual FP witness routine choosing them on U-large indices.

## 2. Exact LCC generalization to a finite input-parameter hull

For a fixed nonprincipal U over actual words (or finite tuples of actual words with combined input size m→∞ along U), let M_U be the corresponding FP computational hull: every representative is an actual fixed FP function of this finite input parameter x. Use clocked enumerations of all such native raw output generators g_i(x) and binary output routines h_j(x). A fixed parameter p(x) may be FP in x. For a fixed actual FP-checkable R(p,F,c) define

    D_{i,j,l} = {x : NOT[V(g_i(x),h_j(x)) AND R(p(x),g_i(x),h_l(x))]},
    S_i = {x : V(g_i(x),h_{a_i}(x)) OR R(p(x),g_i(x),h_{b_i}(x))},

with fixed standard indices a_i,b_i chosen separately for each i. The actual simultaneous requirement is all these sets belong to U (existence of some nonprincipal U equivalent to infinite finite intersections). No uniform compiler from i to its good routine is asserted. Here word-index generators can include the input x itself; input parameter need not be unary or computable from its length.

**Theorem.** For this very U and finite parameter class, the local compatibility/coverage condition above is equivalent to genuine conventional TotalDec in M_U. This is an extension of L843 from unary to arbitrary finite word-parameter computational hulls, not a theorem about all substructures or arbitrary countably many independent generators.

Necessity: if A,D is a genuine total witness in M_U, choose its actual FP representatives in x and pack as p(x). Use genuine actual supplied NO terminal/in-ordinary-clock checker R, exactly L843. Internal total correctness provides the necessary positive or negative representative for every F, and checked deterministic first-terminal consistency gives all D sets in U.

Sufficiency: construct a single actual genuine native A_x code from literal x,p(x), and a finite prefix of the fair effective enumeration of all pairs (generator g_i, candidate routine h_j). At combined input size m, obtain a sufficiently progressing literal enumeration prefix by simulating a fixed effective enumerator for m actual steps; retain only complete entries, literal length polynomial in m, every fixed entry eventually present. Fixed native source loader/compiler writes the actual literal x,p(x), list with physical table data, true origins and legal 972 rows. On physical raw F, traverse pairs in order: actually compute g_i(x), compare exact raw words including boundaries; on match actually compute h_j(x) and check genuine V(F,h_j) and R(p(x),F,h_j); terminal YES on verification, otherwise terminal NO on R, else continue. Finite list exhaustion ordinary NO. This always terminates standardly, although not promised globally correct or polynomial on every raw F.

For a represented F=[g_i(x)], on its U-large coverage region the first valid certificate is found by a fixed ordinary finite pair position at latest, since the list eventually contains (i,a_i),(i,b_i). The actual fixed finite programs, literal loader, actual compare, V/R verification and native overhead give a fixed polynomial in m for these genuine first-terminal runs and complete trace size. Genuine bounded simulation produces their actual FP representative with dummy fallback if outside the bound. Every possible earlier opposite certificate is excluded on a U-large set by the finite relevant D intersections: if a fixed represented verifier witness exists, no earlier accepted R may coexist; if not, none of the finitely many prior V candidates verifies U-largely. Thus internal correct terminal on every represented key. The same actual ordinary degree d=[m] is represented (actual unary length or separate binary numeric convention), and all the supplied per-representative polynomial elapsed lengths are <2^m≤(|F|+2)^m eventually. Use the genuine supplied R630 capped comparison; no full ordinary power string is required. All actual native/chronology details are the established fair literal-list construction of L843, with the finite tuple x as an explicit literal rather than an invisible auxiliary oracle. This proves actual TotalDec.

Accordingly the lack of a common effective unary length set, or the relativized modulus obstruction Z896, does not by itself exclude totality in this different legitimate finite-parameter FP hull class.

## 3. Genuine reduction-to-anchor certificates with internal compatibility

Fix the P≠NP hard-anchor U and X of §1. We can unconditionally obtain a single actual FP negative checker compatible with *every represented verifying assignment*, using actual witness-preserving reductions to X rather than globally sound UNSAT proofs.

Enumerate ALL pairs of genuinely clocked ordinary FP relations/transformers

    Q_r(x,F,c₀),      T_r(x,F,c₀,a).

Intended standard admissibility: for all actual finite data,

    Q_r(x,F,c₀) ∧ V(F,a) → V(x,T_r(x,F,c₀,a)).

This is an ordinary witness-preserving relation to the anchor input x, not a claim F is unsatisfiable ambiently. A valid relation may accept F=x on all x; any witness is simply mapped to itself. Invalid pairs have a genuine finite counterexample, so are computably enumerable: dovetail all actual (r,x,F,c₀,a), run the genuine clocked programs, V, and emit a committed blacklist flag on any violation. This is standard computable but unbounded discovery, not a totality or theorem-soundness oracle. Recompute the first m=|x| actual elementary steps of this one fixed learner as the actual finite blacklist B_m (fixed polynomial simulation overhead). Every fixed inadmissible r is eventually flagged and never removed, every valid one never flagged. No need effectively identify all valid pairs.

Define the genuine actual FP checker R(x,F,c):
* supply the actual enumeration transcript for a selected ordinal r, a base word c₀ and genuine complete actual interpreter history of Q_r accepting (x,F,c₀);
* check r∉B_m, recomputing the bounded learner prefix;
* include every actual complete interpreter output history of h_j(x), j≤r, and require original ¬V(F,h_j(x)) on each (as in L888/L850). All first-r descriptors, framing and histories are explicitly checked, r bounded by the supplied list. No need to execute unbounded selected Q_r or T_r without supplied data. T_r is used in soundness argument, not as a new oracle. For any FIXED r with actual represented base certificate sequence, the genuine Q acceptance trace and first-r outputs/histories have fixed polynomial sizes computable in x; the exact enumeration record is a finite constant.

**Compatibility in the hard-anchor hull.** Fix any represented verifying assignment routine h_j(x), any represented candidate negative certificate routine c_l(x), and any raw generator g_i(x). Suppose the conflict V(g_i(x),h_j(x)) ∧ R(x,g_i(x),c_l(x)) holds U-largely. On such a conflict the selected ordinal r must be <j by the explicit first-r guard on actual outputs. This leaves finitely many ordinary indices; by the ultrafilter partition property fix one r on a U-large subevent. If r inadmissible, it is eventually blacklisted on |x|→∞, impossible. Thus this r has the standard actual witness-preserving implication. The base certificate c₀ is extracted by fixed FP field projection from c_l(x), and all other inputs to T_r are fixed FP representatives. Apply the actual fixed T_r to them on that U-large subevent: it produces a genuine V(x,.) witness. This is itself a fixed FP routine of x (arbitrary defaults off wellformed data), contradicting the chosen hard anchor. Therefore EVERY actual LCC D_{i,j,l} belongs to U. Unlike L888's IO-US checker, the D events need not be cofinite in the entire raw-input index space; internal compatibility uses genuine hard-anchor failure on this chosen filter. No globally sound refutation system for ambient SAT is claimed; indeed R can deliberately certify the ambient-positive X internally negative.

The checker supplies genuine negative certificate coverage for the following classes of represented keys:
* the anchor X itself, using the actual identity relation and transformer;
* any F having a standard-admissible fixed FP reduction certificate Q_r,T_r as above with some FP-represented c₀ and with acceptance U-large. Then F must be internally negative (else the transformation would solve X), so every fixed finite first-r actual candidate verification fails U-largely. Its genuine fixed-r acceptance/guard records have an FP representative, and true valid pair is never blacklisted; hence actual R certificate exists internally;
* in particular, all actual ambient-negative keys F=g_i(x) on an FP-decidable U-large neighborhood on which g_i's output is genuinely unsatisfiable. Their tailored Q simply checks that neighborhood and the literal g_i(x) equality, with arbitrary dummy transformation T. The standard implication is vacuous on all accepted inputs (exactly the old sound tailored-checker branch). Also any standard witness-preserving native reduction g_i from X (g_i(x) SAT witness can be transformed to x SAT witness) supplies this coverage by its actual reduction certificates, regardless of ambient positivity.

Thus P≠NP supplies a genuine source of model-conditionally sound negative certification in this parameter-hull setting even if LD/PCM fails in the unary setting. No FP witness for hard X and no fictitious trace is used.

## 4. Conditional reduction-cofinality criterion and precise limitation

The residual sufficient premise is:

For the selected hard-anchor U, every internally negative generated raw F admits some represented base certificate for a FIXED standard globally admissible witness-preserving pair Q_r,T_r reducing any genuine F witness to the anchor x on that certificate.

That is a local reduction-cofinality condition on the negative witness-search problems of the actual finite-parameter hull; the reductions include all ambient negative P-neighborhood cases above, and may also classify ambient-positive but witness-inaccessible formulas. Given this premise, every negative raw key has actual R certificate by §3. Every internally positive key already has some fixed represented verifying h_j by the definition of the hull. Compatibility proved under P≠NP and the hard-anchor U, coverage by the premise, so §2 yields actual TotalDec with genuine both polarities and ordinary d=[|x|]. Under standard P≠NP this would give conventional independence at the canonical endpoints and covered weak reducts.

No derivation of reduction-cofinality from P≠NP or absence of PCM is established. In particular, hardness of TWO witness families does not itself yield a witness-preserving FP transformation from one to the other. Taking a disjunction produces an upper bound in the direction needed by these reductions for finitely many negative keys, but including all negative term families at once can require superpolynomial raw length and access to an unavailable effective index list. Adding its actual description as a new parameter also creates new term keys. Merely choosing a hard anchor by the finite-portfolio filter does not prove all other internally negative formulas are reduction-hard relative to it. Conversely a genuine arbitrary TotalDec model is not asserted to imply this stronger globally valid reduction-cofinality premise; its negative certificate checker could be only internally compatible with no such global transformation.

The actual result is therefore a new **non-unary model route and compatible negative resource supplied by standard P≠NP**, with exact genuine finite-parameter LCC and a specific residual search-reduction problem. It is distinct from an oracle construction, effective count moduli, standard proof-system optimality, or an E=NE conjunction. It does not furnish unconditional negative completeness or claim that conventional nonproof now follows from P≠NP alone. No Lean or novelty claim.
