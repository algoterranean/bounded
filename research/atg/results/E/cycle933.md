# E933 — Exact VNL reversal of a genuine nondeterministic finite-automaton lower bound

**Main results.** The classical finite unary-equality state lower bound says no m-state NFA correctly decides every promised word 0^a1^b, 0≤a,b≤m. The bound is sharp (cyclic counter with m+1 states). No artificial language or padded diagonal is used. Over old two-sorted V⁰:
- The negation of genuine mixed-certificate total correct NFA decision on this finite promise is equivalent to ordinary explicit injective PHP [m+1]→[m]. Positive certificates are actual accepting paths; negative certificates are exact rejecting reachable-state arrays, or even sound forward-closed avoiding arrays. Thus unconditional independence in V⁰, provability in VTC⁰/VNC¹; the countermodel has genuinely represented terminal certificates of both signs on every promised pair.
- The positive counterexample-certificate lower for the same promise, supplying either an exact complete reachable-state array for each verdict or accepting paths only for erroneous YES, is equivalent to uniform NFA reachable-array collection and the standard **VNL** axiom CONN. The same equivalence holds for the full nonregular language L={0^a1^a} on arbitrary binary words, including bounded error words |X|≤2m. All are unconditionally independent in the proper single-prime modular/subpower trace-resource hull theories of G837. A VL proof of any would imply L=NL; no unconditional VL separation or standard class separation asserted.
- An exact reachable set is NOT a mere forward-closed superset establishing rejection, and an exact accepting set is NOT itself an accepting path. We identify precisely where the reverse extraction or PHP proof needs the stronger certificate. This is a relational epsilon-free NFA result, not a claim about nondeterministic semantics of the original deterministic native 36-row machine.

## 1. Exact language and actual certificates

Use E926's explicit two-sorted relational syntax. NFA D=(m,I,A,T0,T1), m≥1, initial and accepting subsets I,A and arbitrary Boolean adjacency matrices T0,T1 on [m]. Empty initial sets/dead transitions allowed. No epsilon transitions. The standard single-initial-state variant also works (see §4). All string positions have polynomial rectangular bounds and bounded-number validity.

For a supplied marked binary X of n data bits, an exact reachable-state array R has Boolean marks at times t=0,…,n, r<m, satisfying

    R(0,r) ↔ I(r);
    R(t+1,r) ↔ ∃s<m [R(t,s) ∧ T_{X(t)}(s,r)], for t<n.

Call the bounded-number check SetRun(D,X,R), and AcceptSet(R) means ∃r<m (R(n,r)∧A(r)). Rows may be empty or have many marks; every successor is accounted for. Deterministic uniqueness of two supplied set arrays follows by bounded-number induction comparing each complete Boolean row. This does not assert existence.

A path P has exactly one state per time, initial state in I, and genuine actual T_{X(t)} transitions. AccPath(D,X,P) adds final state in A. Given any supplied path and any supplied exact set array, bounded induction along the actual path proves every state lies in its corresponding row; no path extraction is needed. Let ExactNo be a supplied exact array with no final accepting mark. Alternatively ClosedNo requires only I⊆C_0, every actual successor of C_t belongs to C_{t+1}, and final C_n∩A=∅. This is a sound negative certificate against every supplied accepting path by the same induction, but may mark unreachable states.

Promised input X_ab=0^a1^b is explicitly defined by bounded comprehension from a,b≤m and length a+b; correct verdict is a=b. On arbitrary binary words use the bounded-number predicate L(X) iff X=0^a1^a for some a.

Define:

    NEG_mix := ¬∃D [Valid(D,m) ∧ ∀a,b≤m ∃P
      ((a=b ∧ AccPath(D,X_ab,P)) ∨
       (a≠b ∧ ExactNo(D,X_ab,P)))].

NEG_closed replaces ExactNo with ClosedNo. NEG_sets instead requires a supplied exact SetRun with correct verdict on both signs. Distinguish these syntactically.

    W_set := ∀D [Valid(D,m) → ∃a,b≤m,R
       (SetRun(D,X_ab,R) ∧ (AcceptSet(R) ↔ a≠b))].
    W_mix := ∀D [Valid(D,m) → ∃a,b≤m,P
       ((a≠b ∧ AccPath(D,X_ab,P)) ∨
        (a=b ∧ ExactNo(D,X_ab,P)))].

W_closed replaces ExactNo with ClosedNo. Subscripts L and L^2m refer to the analogous full arbitrary-binary lower, with optional |X|≤2m. All matrices apart from displayed outer string quantifiers are bounded-number formulas. Standard truth of these lower bounds follows from the classical NFA pumping proof below and standard availability of paths and reachable sets. No valid certificate can misstate a standard verdict.

## 2. Exact PHP reversal of NEG_mix and NEG_closed in V⁰

PHP is explicit ordinary injective pigeonhole principle: for m≥1 no Boolean relation f(i,r), i≤m,r<m, has exactly one mark per i-row and at most one per r-column. It is standard true, unprovable in V⁰ (Ajtai), and provable in VTC⁰/VNC¹; see Cook–Nguyen, [Logical Foundations of Proof Complexity, Introduction pp.2–3](https://assets.cambridge.org/97805215/17294/excerpt/9780521517294_excerpt.pdf#page=2), and [Ajtai's original PHP result](https://research.ibm.com/publications/complexity-of-the-pigeonhole-principle).

**PHP ⇒ NEG_mix, NEG_closed.** Assume total correct mixed certificates. Obtain the actual accepting path P for (a,b)=(m,m). Its m+1 prefix states at times 0,…,m form a bounded-comprehension row function into [m]. PHP yields i<j≤m with equal state. Delete d=j−i>0 zero symbols and splice that very path: keep P_t for t≤i, use P_{t+d} afterward. The seam is genuine by equality P_i=P_j and the next raw bit is just original bit at j (even if j=m, first 1). This is a true accepting path on 0^(m−d)1^m, still promised but unequal. The presumed actual rejecting exact or closed certificate for that word contradicts this path by forward induction. This pumping proof needs one supplied accepting path, not collection of m+1 different positive paths as in the usual fooling-set argument.

**NEG_mix, NEG_closed ⇒ PHP.** If represented injection f:[m+1]→[m] existed, construct an actual NFA (indeed DFA) with single start/accepting state f(0). On image states define actual cyclic transitions T0(f(i))=f(i+1 mod m+1), T1(f(i))=f(i−1 mod m+1); on other states both go to f(0). This is legitimate bounded comprehension because f is functional and injective. For each a,b≤m the actual singleton reach row and path at time t are f(ρ(t)), where

    ρ(t)=t                 when t≤a,
         2a−t             when a<t≤2a,
         m+1+2a−t         when t>2a.

Each residue lies in [0,m] (use bounded addition equations, not negative-number symbols); transitions check directly including wrap. Final residue is zero iff a=b. Thus actual positive accepting paths and exact/closed negative arrays are explicitly supplied by bounded comprehension for every pair. This yields a genuinely correct total promise NFA inside any V⁰+¬PHP model; no invented standard finite injection or missing failure run.

Hence NEG_mix ↔ NEG_closed ↔ PHP over V⁰. Standard truth and Ajtai establish unconditional independence from V⁰. VTC⁰/VNC¹ prove these lower sentences. The analogous full unbounded nonregularity NEG is implied by PHP but reversal not asserted: this cyclic counter on the image of f only implements the finite promise. For NEG_sets the countermodel also gives NEG_sets ⇒ PHP, but PHP ⇒ NEG_sets is not claimed in bare V⁰ since its positive certificates need not include paths (§6).

## 3. Exact NFA full-reachable-array axiom is VNL

Define NFA-RUN = universal existence of a supplied exact SetRun for every valid NFA and explicitly supplied marked X. Over V⁰ it is equivalent to VNL's defining axiom CONN, the cumulative reach rows in a supplied graph E on [a] from source0:

    Y(0,r) ↔ r=0;
    Y(t+1,r) ↔ Y(t,r) ∨ ∃s<a(Y(t,s)∧E(s,r)), t<a.

Primary source Phuong Nguyen, Bounded Reverse Mathematics, §3.5 Proposition 3.29 and Definition 3.30 [thesis pp.48–49](https://www.cs.toronto.edu/~pnguyen/studies/thesis.pdf#page=57).

NFA-RUN ⇒ CONN: use states [a], start0, both actual transitions E∪identity, arbitrary accepting set, marked word 0^a. Exact step rows with self-loops give cumulative CONN. Empty graph uses its dummy convention.

CONN ⇒ NFA-RUN: construct a genuine layered graph with fresh source0 and nodes (t,r), 0≤t≤h=|X|, r<m. Source edges go to (0,r) for r∈I. Each layer t<h edges to (t+1,r') according to T_{X(t)}; last layer no outgoing edges. Graph size a=1+(h+1)m, bounded-comprehension construction. CONN through time a includes h+1. Set R(t,r)=Y(t+1,(t,r)). Bounded induction establishes no layer-t node is marked before time t+1, since every edge advances exactly one layer from source. Therefore the cumulative old-row clause is false at the earliest admissible row and the recurrence reduces exactly to the desired NFA step recurrence; row0 matches I. Works for empty initial/reached subsets too.

NFA-RUN also yields DFA-RUN (E926) by restricting to singleton starts and exactly one successor per state; every supplied reachable row is singleton by bounded induction. Thus it yields VL and PHP. For later use, any supplied exact array with an accepting terminal mark f∈R_n∩A yields a **genuine accepting path in the presence of NFA-RUN**: form actual deterministic backward graph on pairs (t,r), t≤n,r<m. At t>0,r∈R_t choose least marked predecessor u∈R_{t−1} satisfying actual edge T_{X(t−1)}(u,r), guaranteed by exact recurrence. Give remaining nodes arbitrary legal default edges and t=0 self-loops. Start (n,f), use DFA-RUN for its n backward steps, then reverse the actual sequence. Bounded induction verifies each recovered row has the expected time and marked location; reversed path is genuinely accepting from I. This uses deterministic iteration, not mere existence of a complete set. No NL=coNL theorem needed.

## 4. Exact W_set and W_mix reversals to NFA-RUN

**NFA-RUN ⇒ all W_set/W_mix versions.** Given D, obtain actual R on 0^m1^m. If rejecting, that is an actual wrong positive input with exact negative array, as both formulas allow. If accepting, extract actual accepting path by §3; PHP loop-splice from §2 yields accepting path on wrong unequal pair 0^(m−d)1^m. This certifies W_mix. For W_set collect exact array on that new word via NFA-RUN and propagate the supplied path to a genuine marked accepting final state. Both errors fit length ≤2m and the finite promise. Thus also full and bounded full-language versions.

**Any of the exact-set/mixed witness lower versions ⇒ NFA-RUN.** Take arbitrary target NFA D' with k states and actual supplied X length h. Construct relational NFA C of m=3(h+1)^2(k+1)+1 states: live tuples (i,b,g,r) at layer 0≤i≤h, b∈[0,h] cyclic counter, g in {zeros,ones,invalid} parser mode, target location r∈[k] or dummy ⊥, plus rejecting sink. Initial set {(0,0,zeros,r): r∈I'} and (0,0,zeros,⊥). Accept all live states with b=0 and g not invalid, irrespective of target location; sink nonaccepting. At raw symbol σ from layer i<h:

* advance layer by 1;
* cyclic b modulo h+1 increases on raw0 and decreases on raw1;
* parser g updates for ordinary 0*1*, invalid remains invalid;
* real coordinate r has exactly the successors given by target T'_{X(i)}(r,r'), on the FIXED supplied bit X(i) independent of raw σ; dummy has only dummy successor.

At i=h every raw data bit sends each live state to rejecting sink, which self-loops. There is no real-to-dummy or dummy-to-real edge. This entire explicit table, initial and accepting set are bounded-comprehension relations (actual polynomial state count, numeric local tuple coding); no target reachability precomputed.

For the standard single-initial-state syntax, add fresh initial S, accepting because the empty raw word is positive. On first data bit go to layer1 with deterministic updated base, actual target locations r' satisfying ∃r∈I' T'_{X(0)}(r,r'), and dummy. Later transitions identical. Recover target time0 from supplied I' directly. When h=0 target zero-row is already supplied by I', no reduction needed. Thus the theorem also holds with one start state (actual positive paths for empty input represented by S).

For ANY supplied complete C reachable array on a raw word of length n≤h, bounded induction proves that all marks at time t share the actual layer t, deterministic parser mode, and for a promised-form prefix the cyclic balance given by §2 with modulus h+1. Dummy ensures a marked state at every such time. Since n≤h, final balance is zero iff a=b on a word of form 0^a1^b, and malformed order has invalid parser and rejects. Thus every supplied exact short array yields the correct verdict. Every actual supplied accepting path follows the same base, so no short negative word has an accepting path. Every long word n>h has only rejecting sink marks at final time, and every supplied path ends there. **Consequently no actual wrong-positive accepting path exists for C on any negative word, short or long; every supplied error must be a long positive word wrongly rejected.**

Apply any assumed W_set or W_mix to C. Finite-promise constraints a,b≤m or full length≤2m if applicable merely bound its actual witness. W_set supplies an exact rejecting full array through more than h updates. W_mix's wrong-positive path disjunct is impossible by the previous paragraph; hence it TOO supplies an exact rejecting array on a long balanced word. Project its first h actual rows to real target states:

    R'(t,r) ↔ ∃b,g R_C(t,(t,b,g,r)), 0≤t≤h,r<k.

Multiple-start row0 gives I'; single-start row0 supplied directly. For t<h exact C recurrence proves both directions of the target recurrence R'(t+1,r') iff ∃r (R'(t,r)∧T'_{X(t)}(r,r')). Indeed each actual real predecessor has all target successors with the prescribed deterministic base, and only actual earlier real states can lead to a real destination. Neither dummy nor sink feeds real locations. Thus R' is the genuine complete target reachable array on X. This is extraction of existing actual rows, not fabricated answer paths even though the raw lower-witness input differs from X. All induction/projection bounded within V⁰.

Together over V⁰,

    W_set_fin ↔ W_mix_fin ↔ W_set_L ↔ W_mix_L
      ↔ W_set_L^2m ↔ W_mix_L^2m ↔ NFA-RUN ↔ CONN.

Each adjoining exact lower sentence axiomatizes **VNL** in the relational old language. In contrast NEG_mix, NEG_closed on finite promise are exactly V⁰+PHP, not automatically VNL.

## 5. Weak modular/proper-stage independence

For fixed prime p, choose distinct prime q (2 or 3 suffices). The actual hereditary term hull class of G837 admits fixed-depth polynomial-size AND/OR/NOT, MOD_p and arbitrary subpower fan-in gates, all fixed p-power residue grants, proper B_α and their union, bounded checking/selection and optional true universal bounded-number axioms. It cannot compute the MOD_q residue vector on h independent bits, by primary Razborov–Smolensky same-field argument recorded in G837. NFA-RUN already supplies exact arrays for deterministic singleton q-residue automata. Their genuine final row projects MOD_q(X). A hypothetical proof yields a finite covering list of candidate terms, bounded-check/selection and the forbidden residue circuit (or use exact finite avoidance compactness of G837). Hence no NFA-RUN proof in any specified weak theories and by §4 no proof of either supplied lower formulation. Standard truth gives unconditional independence.

The hereditary ambient-absolute hulls retain true universal bounded-number PHP, so the finite negative mixed totality lower is true there although the exact/mixed supplied lower is false in a suitable RUN-omitting hull. This exhibits actual formulation sensitivity for a natural restricted computation. We do not infer NEG_mix independence in full modular bases, whose proof of PHP is not addressed. In VL, provability of W would imply NFA-RUN by §4 and then deterministic logspace witnessing of the NL-complete Conn function, giving L=NL. No unconditional VL nonproof or independence over VTC⁰/VNC¹/mixed-modulus ACC is asserted.

## 6. Explicit certificate limits

**Merely closed rejection arrays do not support §4 projection.** In W_closed the wrong positive certificate is forward-closed avoiding, not exact. For the hard C table, every long balanced false negative has a trivial such certificate: mark ALL possible real target locations and dummy with the prescribed deterministic base through layer h, and afterward mark sink. All edges are covered, no final accepting state. Its projection marks all k real locations at each prefix even when true target row is empty (e.g. target starts at 0 with no transitions). Thus §4 fails outright for this weaker witness; no equivalence of W_closed to NFA-RUN claimed. On other hand W_closed implies NEG_mix by sound incompatibility of actual paths and closed/exact negative arrays, hence implies PHP; VNL proves W_closed via W_mix. Exact location of W_closed between these established bounds remains open.

**Full-set-only NEG_sets.** An exact accepting set array can verify an accepting final mark without providing an accepting path. Choosing a predecessor at each time exists locally, but assembling the whole chain uses deterministic bounded iteration as in §3, not a bounded formula over the local check. The PHP pumping proof in §2 uses one such path, so we do not claim it proves NEG_sets in V⁰+PHP. Demonstrated bounds: NEG_sets⇒PHP via cyclic injection model and VL⇒NEG_sets via genuine backward extraction (VL proves PHP), no exact reversal from the present proof. Full unbounded negative-total variants have separate finite-promise-to-infinite limitation from §2. No implication to every standard-equivalent sentence is claimed.

## 7. Prior context

The classical NFA state lower is known; distinguishable pairs (0^i,1^i) i≤m give a fooling set of size m+1 (choose accepting split states). See Ian Glaister and Jeffrey Shallit, *A lower bound technique for the size of nondeterministic finite automata*, IPL 59(2), 75–77 (1996), [primary article](https://doi.org/10.1016/0020-0190(96)00095-6). Our single accepting-path pumping proof avoids collecting all split witnesses at once, important in V⁰. Ordinary NFA↔DFA subset construction does not preserve this lower state count.

Related reverse mathematics: Chen, Li and Oliveira, *Reverse Mathematics of Complexity Lower Bounds*, ECCC TR24-060 [primary](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/CLO24.pdf), prove PV₁ reversals of one-way Equality communication and Maass one-tape Palindrome lower bounds to compact WPHP variants. E926 already gave the relational DFA unary-promise reversals to explicit PHP and VL. E933's new specific method is actual nondeterministic product and forced-long false-negative witness extraction, respecting the exact reach recurrence in §4, and the mixed-vs-set distinction; not new NFA state complexity or reachability. VNL's defining reachability axiom is Nguyen's cited primary result (§3). No exact published version of these particular certificate-sensitive relational NFA reversals located in limited focused search; no novelty clearance, no Lean claim.

**Finite controls.** [experiments/nfa933.py](../../experiments/nfa933.py) PASS: 16032 actual nondeterministic product verdicts (multiple- and single-start), including all fixture short words; 96 actual long rejecting errors whose full reachable arrays project the exact arbitrary target array; layered graph CONN checked against these target arrays; 512 genuine backward-selected accepting/reachable paths with every edge checked; 118 actual NFA prefix-loop splices to a wrong unequal unary word; 84 sound closed negative-array examples with inexact prefix projections. These are finite transition and extraction fixtures, not evidence for the model-theoretic or circuit nonproof beyond the mathematical argument.

## 8. Stronger exact characterization of the closed-negative variant

Define MIX-DEC as the genuine single-instance certificate dichotomy for arbitrary supplied NFA D and marked X:

    ∀D,X [Valid(D,m) ∧ Mark(X) →
           ∃P (AccPath(D,X,P) ∨ ClosedNo(D,X,P))].

It does not specify an exact reachable set, collect all vertices' answers, or presume that closed certificates list only reachable states. We can sharpen §6: over V⁰,

    W_closed_fin ↔ W_closed_L ↔ W_closed_L^2m ↔ PHP + MIX-DEC.

The notation on the right means conjunction of the two indicated axioms (each equivalent implication is an actual V⁰ proof).

**Each W_closed ⇒ MIX-DEC.** For an arbitrary target D',X use the actual product C of §4 with one change: at the first raw symbol AFTER depth h, each live real target accepting location r goes to a permanent ACCEPTING sink; every other live location (including dummy) goes to a permanent REJECTING sink. Both sinks self-loop. Short acceptance unchanged. Use distinct sink labels. For h=0 the target dichotomy is directly obtained by bounded testing of the initial intersection with A': a marked initial accepting state gives length-zero path; otherwise I' itself is a closed negative array.

No short word can have a wrong-positive accepting path, by §4's deterministic base. Nor can a short balanced positive word produce a wrong-negative closed certificate: its dummy branch is an explicit actual accepting path, constructed using the piecewise cyclic arithmetic of §2 and the deterministic parser (single-start S followed by dummy if applicable). Forward induction through any supplied closed certificate would mark that final accepting state, contradiction. Therefore any W_closed error on this C has actual raw length >h.

- If the error is a wrong-positive accepting path, its final state must be the accepting sink, since long paths lie in one of the two sinks after depth h. Its actual state at time h has a real target location in A', because only those live states enter that sink at the next transition and dummy cannot reach a real location. Project the actual first h path rows' real target coordinates to a genuine accepting path along supplied X (in single-start version the first real location has a target predecessor in I' by definition, choose one using bounded minimization, then append those rows). This provides MIX-DEC's positive certificate.
- If the error is a wrong-negative closed array, project marks in live layer t onto real target locations for 0≤t≤h, irrespective of any extra marked wrong-layer/base states. Every actual target initial is marked, and every actual edge T'_{X(t)} from a marked real location gives a corresponding actual product successor with the next-layer real location, so its projection is closed. If any marked real target location at h belonged to A', its product state would force the accepting sink mark at the next time and thereafter at all remaining times by bounded induction, contrary to supplied final avoidance. Thus the projected final row avoids A'. This provides MIX-DEC's actual CLOSED negative certificate. In single-start version supply target row0 as I'; the first product transition explicitly includes all actual first target successors, so closure across that first step is preserved as well.

No comparison with an unknown exact target set, no uniform full collection and no false-certificate path. The proof works for all three W_closed domains since any genuine error provides the same first h rows.

**Each W_closed ⇒ PHP** as §6. Conversely PHP+MIX-DEC proves all three W_closed versions using the actual certificate dichotomy on 0^m1^m: closed rejection already certifies a wrong positive; accepting path gives repeated state by PHP and the actual pump-deletion splice to a wrong negative. Both are promised and length≤2m.

Thus W_closed has a precise positive target distinct from the exact set-collection reversal: an actual single-instance reachability-or-closed-rejection witness totality plus PHP. Its precise position relative to NFA-RUN/VNL is not established here. This strengthens the earlier certificate limitation rather than inferring exact reachability from a known overapproximation.
