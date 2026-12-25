# L676 — One actual open PIND schema eliminates every frozen-only parser repair

Dependencies R670, R614, L612, X675. This is a robust obstruction to repairing R670 by changing the value, cut, or choice of frozen binary-recursion components. It isolates a single *parameterized actual open PIND* instance applying at every possible parser input and every saturated depth, not just the empty parser instance from R670. It does not exclude repairs changing active recurrence components and other actual operations, nor give a bare PV model.

## 1. Actual prefix term and cutoff

Work first in the elementary model M of the genuine standard stream606 structure used in R670. Keep every earlier function and arithmetic unchanged. Write f(a,y)=CnfRec606(e,p,raw,n,ans,al,y), a=(e,p,raw,n,ans,al), genuine bound BB(e,p) independent of y, and h(a,y,z)=If606(Lt606(3|y|+2,n),CnfStep606(...),z). By the actual L612 helper identity, for arbitrary numerical q define the *actual term*

    A(y,q)=msp(y,SubRec606(|y|,q,y)).

The subtraction uses its own actual y clock. L612 SUB-I gives SubRec606(|y|,q,y)=|y|−min(q,|y|), so this term is exactly the prefix of y of length min(q,|y|). There is no assumption of a full variable-length subtraction clock or exponential representation. In the unchanged old-language reduct, the following are true universal identities (also elementary consequences of the half/length/msp identities with the proved helper, as in L612):
* A(y,q)=y if |y|≤q, |A(y,q)|≤q;
* if t>0 and u=msp(t,1), then |t|=|u|+1;
* if |t|>q then A(t,q)=A(u,q). Indeed SubRec produces |t|−q and |u|−q respectively (the latter zero allowed), and msp composition gives the equality. q=0 is covered by msp(x,|x|)=0.

The genuine inequality q satisfying 3q+2≥n is a saturated cutoff: every y with |y|≥q has inactive branch h=z. Take q=n always; more sharply, take numerical q with 3q≤n<3q+3 if desired. The proof itself needs no existence or formation theorem for floor(n/3).

## 2. One PIND forces exact anchoring throughout the entire frozen region

In any modification of just f and its later descendants on the same model M, preserving its actual defining axioms, the following is one fixed open formula with parameters a,q:

    φ(y;a,q) : (3q+2≥n) → [ f(a,y)=f(a,A(y,q)) ].

Its base is true, because A(0,q)=0. For a positive actual child t with parent u=msp(t,1), assume φ(u). If cutoff antecedent false, the formula at t is vacuous. If |t|≤q, A(t,q)=t so the conclusion is reflexive; no active step equation or guard is needed. Otherwise |u|≥q, so 3|u|+2≥n. Actual h=z, and the actual unconditional bound f(a,u)≤BB makes the child value guard true since BB independent of y. Both legal even (u≠0) and odd steps give f(a,t)=f(a,u). As A(t,q)=A(u,q), the induction hypothesis yields f(a,t)=f(a,A(t,q)). Thus the **actual universally quantified PIND step is true on every modified model**, regardless of its chosen active values and without assuming any nonstandard iteration.

Consequently the single genuine parameterized open PIND schema instance for φ says

    ∀a,q,y [3q+2≥n → f(a,y)=f(a,A(y,q))].        (TAIL)

The displayed implication is already a theorem of bare PV by the actual equations, L612 helper identities and this open induction (or one may use the unchanged standard reduct identities for the narrower model statement). This particular argument does not require the full R614 parser correctness invariant, grammar, or Boolean field estimates. It does not invoke induction on numerical n externally.

## 3. Exact repair obstruction: arbitrary frozen-tail values cannot help

Fix any external support of changes, arbitrary values, and any later composition recomputations as in R670. Suppose changes to f are allowed only when 3|y|+2≥n in the sense of being strictly past the first saturated depth; precisely, for each parameter tuple choose a cutoff q with 3q+2≥n and keep every y with |y|≤q unchanged. The cutoff choice may itself be external and vary with the tuple. If modified model satisfies the one universal PIND above, (TAIL) gives f*(a,y)=f*(a,A(y,q))=f_orig(a,A(y,q))=f_orig(a,y), because the original genuine elementary standard structure also satisfies TAIL. Equality is pointwise on all y and all tuples. No nontrivial change supported strictly beyond that cutoff survives, *regardless of the tail value or which disconnected components were selected*.

For R670 choose q=n. Its support |y|>n+k for every standard k is disjoint from every anchor; even replacing zero by elaborate nonzero packed values or moving the external cut arbitrarily in that tail cannot repair this single PIND. All five actual descendant compositions must then agree with their original meanings everywhere. Under P≠NP the original M has a Wshort witness for c: standard ∀e(ValidShort(e)=1→∃p Wshort(e,p)=1) holds because the fixed actual quadratic search algorithm cannot solve SAT and actual equivalence is standard true. Since M≡S and Valid(c)=1, this transfers by elementary truth; the finite-trie constraints imply each such witness is nonstandard. Thus under P≠NP these frozen-only repair attempts cannot retain the no-witness property with (TAIL). Even without P≠NP they must equal the original f and descendants. This does not prove no-witness models of the full theory impossible or possible.

A further concrete necessary active-region change follows. To alter the actual CnfFinal for a tuple whose WC depth≥q, a repaired value must differ already at A(WC,q) for every saturated q≤|WC|. In particular choose the earliest saturated numerical q (3q≤n<3q+3), if available; the anchor is length q and contains exactly the depth where all active triples have been consumed. Any prospective model repair that retains TAIL and changes a genuine Good verifier cannot do it by decorating frozen traces after this anchor. For n standard, this anchor is a standard argument y (since its length standard); with only parser changed and unchanged earlier helpers, on genuine input ranges R614's guard proof makes each of those standard-finitely many active updates uniquely fixed even for nonstandard parameters. Thus for standard n genuine range the parser is immutable everywhere under this single PIND. This last conclusion uses only external standard-finite recurrence, not induction across nonstandard n.

## 4. Active-state obstruction using actual strengthened invariant

The frozen-only result is unconditional for arbitrary parameters. To extend the restriction into active components, retain genuine ranges n≤A, al≤C, genuine unchanged packing/helper functions of R614. Consider the actual field invariant used there, with j=|y| and decoded consumed count u:

    u≤n, u≤3j, (u=3j OR n<u+3),
    phase≤3, sign/cl/co/ok each Boolean,
    idx≤j, max≤j, idx≤n, max≤n,
    idx≤u, max≤u,
    f(a,y)=actual PackFields(decoded fields).

All fields/packing are genuine fixed compositions with actual clocks, and the inequalities/disjunction are open. Add the standard genuine range guard n≤A and al≤C as an antecedent. This invariant is true at base (consumed zero, flags 1). On an active step 3j+2<n, the consumed inequalities force u=3j: if n<u+3≤3j+3≤n, contradiction. The actual step increments consumed by 3, and updates idx by at most one (or resets or sets 1) and max by at most choosing idx, so the displayed bounds with j+1 and u+3 hold. Every other field update remains in its finite range by the actual R614 seven flags. The packed width bounds of R614 show no clipping and step value≤BB: all eight fields fit b, pack<2^(8b)≤BB. Thus guarded equation applies when invariant holds. On frozen step u remains, all fields unchanged and numerical bound remains. If u=3j old, then n≤3j+2<u+3; if saturated already it stays saturated. Hence invariant is preserved at each legal child. This is an actual finite open PIND strengthening of R614's first field invariant (uses weaker idx/max≤u rather than exact division). In particular every parser value at saturated depth with n≥3 has consumed≥n−2≥1, so **zero packed state impossible even if the modification starts in an active nonstandard component**, provided this one additional PIND is retained. For n=0 use TAIL at q=0 and unchanged initial conjunction/ok flags to exclude zero; n=1,2 also q=0. The packing identity and actual CnfField extractors are crucial: packed zero decodes all zeros. This does not forbid a nonzero but incorrect verifier state with preserved numeric fields and corrupted grammar/conjunction; authentic R614 prefix-correctness provenance is stronger.

The two PIND schemas are finite concrete barriers: one forbids every strictly post-saturation change, the other forbids blanket zero erasure even if shifted into active regions. Neither certifies a repair for arbitrary finite authentic induction subsets. In particular no all-stage SAT assertion from P≠NP. The remaining substantive model problem is a modification at active *nonstandard* depths respecting actual parser semantics and source proof invariants, or changing another genuine source component with its own authenticated theorem roots. Merely altering frozen values or moving the zero branch across the active cutoff cannot be sufficient. R670 remains exact for definitions-only and illustrates the difference.
