# E629 — Exact saturated search proof transfers, including the binary guarded variant

Dependencies: L396/L404's specified capped one-hot multiplication and complete native trace relations; Z32 exact flat interpretation; Cycle618 actual bounded checker work; PI218/Cycle626 direct KPT nonproof of the wholly guarded saturated search sentence. This cycle proves internal equivalences and robust consequences, not the fixed quadratic L₂ nonproof.

## 1. Precisely the three saturated statements

Write C(Y,d,M,t,W) for the literal relation CapPow(n(Y)+2,d,M,t,W), T(E,Y,t,Z) for the literal supplied complete native chronological trace, and S(E,Y,t,Z) for its genuine emitted-answer success. If S is defined only on valid traces, retain T separately. The following are the exact L396/L404 variants:

    P := ∀E ∀d≥1 ∃Y [Good(Y) ∧ ∀M≥1 ∃t≤M,W,Z
                         (C ∧ T ∧ ¬S)].
    N := ∀E ∀d≥1 ∃Y [Good(Y) ∧ ∀M≥1 ∃t≤M,W
                         (C ∧ ∀Z(T → ¬S))].
    G := ∀E ∀d≥1 ∃Y [Good(Y) ∧ ∀M≥1 ∀t,W,Z
                         (C ∧ T → ¬S)].

Use the exact marked pair and raw syntax, all 36 physical rows per state, two initially blank true origins, inclusive specified time, actual append-before-halt, frozen-halt and the native output's *own* verified assignment. The same selected Y is before every cap; no later repositioning of ∃Y. In the flat translation P^b,N^b,G^b, the number variables d,M,t are lengths of unrestricted numerical word variables D,B,U respectively. String variables retain Z32's actual marked conventions. For example ∃t≤M becomes ∃U(|U|≤|B| ∧ ...). Numeric length representatives have no obligatory raw marker of their own. The parameters E,Y,W,Z are the original string representations.

**Theorem.**

- TV⁰ proves P↔N↔G.
- Bare PV₁ proves P^b↔N^b↔G^b.
- Consequently all six exact formulations are unconditionally unprovable in their respective endpoint theories; assuming ordinary P≠NP they are independent there and in their sound subtheories with those exact sentences in their languages.

The implications below are actual local arithmetical proofs. In particular, we do not transfer the arbitrary unbounded alternating sentence from V¹ to PV₁ by an invalid conservation claim.

## 2. Three supplied-data facts and two totalities

The actual local facts required, universally quantified over free parameters, are

    C(Y,d,M,t,W) ∧ C(Y,d,M,t',W') → t=t';
    T(E,Y,t,Z) ∧ T(E,Y,t,Z') → (S(E,Y,t,Z) ↔ S(E,Y,t,Z'));
    C(Y,d,M,t,W) → 1≤t≤M       (for d,M≥1).

First: each certificate starts at 1 and at each row applies min(M,(n+2)x) to its uniquely marked previous value. Bounded induction on the common row index gives equal values at every row, including the last; no uniqueness of irrelevant string padding needed. Third: the initial value and every subsequent clamped value lie between 1 and M. Second: native table and static width/rank certificate determine the same transitions on the same actual read-only raw F; fixed initial configuration (including invalid/default case), checked local row update and freeze give the same semantic configuration and appended bits at each time. Induct on supplied chronological index, evaluating all checked fields. Both final emitted answers and success flags therefore agree; equality of raw serialized padding is unnecessary. These are L404 §1's bounded-number inductions in V⁰, not a new arithmetic reflection principle.

TV⁰ has the two actual supplied-clock totalities of L404 §1:

    d,M≥1 → ∃t≤M,W C(Y,d,M,t,W);
    ∀E,Y,t ∃Z T(E,Y,t,Z).

For the first, from supplied unary d,M build the d+1 explicit one-hot rows of width M+1, value initially 1, and update with product at most (n+2)M before clamping. Every index/product and certificate length is polynomial in supplied n,d,M. For the second, build the actual static validation/rank certificate, initialize exact chronological row, then build successive rows with true scan, write/move/append/freeze rules; each used position and output length at row i is at most i. Fixed polynomial full t-sized rectangle in |E|+|Y|+t+2 suffices. L404's explicit V¹ bounded witness induction and positive conservation transfers these polynomially bounded existence theorems to TV⁰; no unary ordinary-power totality. Negative and positive formulas quantify over *all* cap inputs but each construction here depends only on the cap actually supplied.

### The five facts inside bare PV₁, separately from the outer sentence

Local V⁰ proofs above are also V¹ proofs. Translate **each local fact** via Z32's RSUV correspondence into S¹₂(BIT), conservatively name the actual PV bit and check functions in S¹₂(PV), and then apply the ordinary universal/constrained witness conservation for this theory. Here is why this use has the correct formula class:

1. After all free numerical parameters are replaced by lengths, the pure bounded-number checker quantifiers are sharply bounded or bounded by fixed polynomials of actual parameter lengths. Each can be dominated by the length of an appropriate fixed PV term built using smash. Their evaluation is polynomial time in the supplied represented input. The literal matrix can therefore be handled by an actual fixed polynomial-time Boolean check in the PV vocabulary.
2. The equivalence of a literal sharply bounded formula to its Boolean check can itself be proved in bare PV₁, not merely taken from standard evaluation. For a bounded existential step, use the FP first-passing-index search with a failure flag (or compose such searches for fixed nested syntax). S¹₂(PV) proves the universal open implications that a positive flag has an in-range passing index and that a negative flag excludes each supplied in-range passing index; these are verified bounded iterations. Universal open conservation gives those implications in PV₁. Existential introduction and elementary logical reasoning give the two directions of the literal bounded formula/check equivalence there. For bounded universals use first counterindex, or negate the preceding existential construction. Boolean operations and elementary actual bit/length arithmetic are similarly handled. Fixed nesting and polynomial bounds ensure no quantification over arbitrary binary-value ranges was covertly evaluated in FP.
3. Once these checks are named, the two uniqueness and range statements are universal closures of open formulas. S¹₂(PV)'s universal conservation suffices to place the open statements in PV₁; substitute back to the literal bounded checker matrices using step 2.
4. The two totalities have existential witnesses of fixed polynomial *bit-length* in the actual free inputs E,Y,D,B (or E,Y,U for a supplied trace clock). In the cap totality, t≤|B| so an unrestricted word U of length t has the same polynomial bound. The actual cap and trace arrays also have fixed polynomial length by the preceding construction. Thus the local translated totalities have ∀Σᵇ₁ form with explicit PV-term bounds; the matrices after naming the actual checks are open. The standard S¹₂(PV)→PV₁ ∀Σᵇ₁ conservation/witnessing used for Z32 supplies their bare proofs (equivalently fixed PV witness functions, with open universally proved checker postconditions). We need existence only at the already supplied represented numbers, not all binary values.

Accordingly bare PV₁ proves the precise flat analogues of all five local facts, and no claim of conservation is made for P^b,N^b,G^b themselves, which are arbitrary longer unbounded alternations.

## 3. Actual logical implications using these facts

The following arguments work in TV⁰ and, using the five translated facts, in bare PV₁ on the exact flat formulas.

P→N: retain the same Y and supplied t,W. For every trace Z' at this t, the supplied failing trace Z and trace-success uniqueness show ¬S(Z'). Thus the universal trace condition holds; no extra trace is generated.

N→G: retain the same Y. For arbitrary M and arbitrary actual candidate supplied t',W',Z' with C'∧T', use N at the same M to get t,W and universal failure through t. Cap terminal uniqueness yields t=t'; instantiate N's failure condition at Z'. In the flat formula this is equality of numeric values |U|=|U'|, and all checker appearances depend on that value rather than the representative word. We need not assert U=U'.

G→P: retain the same Y. At each supplied M use the local cap totality to obtain t,W with C and 1≤t≤M, then use actual supplied-time trace totality to obtain Z with T. G excludes S for these actual objects. Existentially introduce them in P's consequent. In the flat case it is the same logic with the constructed exact length representative U.

The first two implications do not require trace or cap totality, so also hold in V⁰. We do not reverse them in V⁰ merely because the three sentences are standard-equivalent. PI218/Cycle626 established TV⁰⊬G and PV₁⊬G^b; the just-proved implications P→N→G and their flat versions are already sufficient for nonproof transfer even without the reverse. Independence of each under P≠NP uses L396/L404 standard truth of the exact saturated statements, not an implication that fixed L₂ is unprovable. A proof in any sound subtheory of the corresponding endpoint would also be a proof at that endpoint, giving its nonproof; soundness forbids its negation under P≠NP.

## 4. Literal binary-numeric universal variants: directions require no arbitrary length-surjectivity

Now let P_bin,N_bin,G_bin be the exact one-sorted formulas with universal numerical parameters d,M (and universal t where present) ranging over binary values, not restricted to lengths. The supplied-data matrices, index layout and quantifier order are identical to the literal flat versions after replacing numeric length values by the binary variables. This excludes a different exponentiation primitive, a different clock check, or a wholly different trace syntax. In P_bin,N_bin the existential t is also a binary numeric value satisfying t≤M.

Bare PV₁ proves each bin variant implies its corresponding flat variant. Given arbitrary length-representative D, specialize binary d=|D| and choose its same Y. Given arbitrary B specialize binary M=|B|. In G take binary t=|U| for arbitrary U and keep all supplied W,Z; the antecedent and conclusion are precisely the literal flat checker. In P,N the supplied binary t≤M must be given a flat representative, which is available without assuming all arbitrary binary values are lengths: let

    U = msp(B, |B| ⊖ t).

The genuine PV truncated subtraction and right-shift length identities give |U|=t under t≤|B| (including t=0 with U=0). For example the source Jeřábek 2006 Lemma 3.1 msp length law and the already reviewed total PV subtraction identities give this universal open implication. This is the actual small output operation, not a term which forms exponential powers for arbitrary binary length parameters. All occurrences of t in the checker become |U|. Hence the same Y works at each supplied B. This also proves the needed direction for mixed variants where only some of the universal parameters range over binary values, as long as additional existential length-representative requirements are handled by the same bound.

Thus each of these literal full binary variants inherits direct unconditional nonproof from PI218, by specialization and the proved flat equivalences. Each has the same ordinary standard truth criterion P≠NP (every standard natural has a finite length representative; literal checker unchanged), so conditional independence follows in bare PV₁ and sound subtheories. No appeal to arbitrary unbounded conservation.

## 5. An actual reverse for the wholly guarded binary version, and why not for the existential ones

In the actual one-hot rectangular CapPow of L396, the final row d contains its unique value bit at index d(M+1)+t (or this index shifted by the fixed nonnegative framing offset). The mark is within the represented W's content. Thus from a valid supplied certificate with d,M≥1 the logical explicitly marked final-row assertion gives

    |W| > d(M+1)+t,
    d≤|W|, M≤|W|, t≤|W|.

If the raw payload width is used, its bound is even smaller than |W| and yields the same inequalities. This argument needs no iteration of d binary-value steps: instantiate the actual required final-row mark and use the universal BIT membership→index-below-length law; elementary ordered multiplication gives d,M bounds. The certificate must really use the stated one-hot rectangular indices; a compressed sparse encoding without these literal marks would require its own argument. No evaluation of a possibly enormous binary-bounded checker by an FP algorithm is assumed.

Under that literal rectangular syntax, bare PV₁ also proves G^b→G_bin:

Fix arbitrary E,d≥1. By classical excluded middle, either d has a length representative or not. If it does, choose one D and apply G^b to select its Y. For any subsequent binary M≥1,t,W,Z satisfying the guarded antecedent, the above actual certificate length bounds give length representatives B=msp(W,|W|⊖M) and U=msp(W,|W|⊖t). Instantiate the flat G condition on these representatives and the very same W,Z. This proves the binary guard without changing Y.

If d has no length representative, no valid supplied CapPow is possible at this d, by the same bound and msp construction, which would otherwise give one from W. Therefore every guarded implication is vacuous; choose one genuine Good Y (e.g. the fixed valid positive pair for the empty CNF, or just the Good witness from G^b at d=1). Both cases produce the required Y before M,t,W,Z are universally quantified; there is no dependence of Y on later W. This proves the reverse for the wholly guarded form precisely because it does *not* demand a certificate when these huge binary numbers cannot be represented as lengths. Analogous proof applies to literal mixed universal binary/length-representative placements; no reverse is needed for nonproof in §4.

In contrast, the *binary existential-capped* variants P_bin,N_bin literally require a one-hot certificate for every supplied binary M at every supplied binary d. The above rectangle bound yields a genuine independent growth burden in such syntax:

    P_bin or N_bin → ∀x ∃U (|U|=x).

Indeed choose arbitrary x and d=x+1, M=1, with any E. The supplied W must satisfy d≤|W|, hence x≤|W| and the same msp witness has length x. Or if d is length-quantified but M is binary-universal, choose d=1 and M=x+1. If d is binary-universal and M only length-representative, use d=x+1 and M=1. In all cases guards permit these substitutions and P or N forces the actual certificate regardless of actual failure.

This length-surjectivity sentence has an open matrix and cannot be proved in bare PV₁: Herbrand would give a finite list of fixed PV polynomial-time length witnesses (or its actual first-passing selection). On a standard binary x of sufficiently large numeric magnitude relative to its bit-length, all outputs have polynomially bounded bit-length much smaller than x. That contradicts the universally true Herbrand disjunction. The same holds in any sound universal FP-vocabulary theory. Thus the bin existential-capped variants have an additional nonproof from a growth artifact, not a separate complexity lower bound. Their nonproof via specialization in §4 is still correct, but the guarded bin variant and the exact flat positive/negative versions are the cleaner theorem: there is no universally demanded superpolynomial certificate beyond the supplied unary cap. We do not infer P_bin or N_bin from the flat theorem or claim mutual internal equivalence of those binary existential variants with G_bin.

## 6. Scope summary

Cycle626/PI218 now supports, by actual internal implications, the exact standard-equivalent saturated positive, supplied-existential negative and wholly guarded negative search statements in both intended endpoint theories and their exact flat translations. Literal universally binary-valued versions have the one-way transfers stated; the honest rectangular wholly guarded binary version even has the exact reverse equivalence. Binary existential variants must retain the growth warning. This uses the exact old native verification and actual cap certificates, not a blanket theorem about all standard-equivalent statements. No full decision-error transfer is asserted (no supplied positive witness in its correct-YES branch), no ordinary full-power certificate theorem, no higher-induction nonuniversal theory nonproof, and no fixed L₂ nonproof. These latter gaps remain.
