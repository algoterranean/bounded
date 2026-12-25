# Z681 — active ok-mask countermodel after frozen-tail repair

## Result and scope

R670's defining-only model survives several concrete genuine parser invariants, including the proposed freeze-prefix stabilization and its original explicit n=0 failed-PIND identity, after a different modification to the **same actual CnfRec606** on its nonstandard active components. This is unconditional, for the defining-equations-only theory plus the specified invariants. It still has ValidShort606(c)=1 and all Wshort606(c,p)=0. It fails a new, explicit genuine open PIND instance governing the grammar OK flag. No bare PV₁ model or full Wrun equivalence. This strengthens the exact obstacle but not the fixed quadratic nonproof endpoint.

## 1. A genuine freeze-prefix repair theorem

Write f(a,y)=CnfRec606(e,p,raw,n,ans,al,y), a the six parameters, BB independent of y. For q=floor(n/3), exact active guard 3|parent|+2<n is equivalent to |parent|<q (base arithmetic). Let cut_q(y)=msp(y,max(|y|−q,0)), i.e. its leading min(|y|,q) bits. This can be expressed with q a parameter under guard 3q≤n<3q+3 and ordinary prior-formed length/truncated subtraction/shift operations, not a new semantic marker.

The genuine universal equality
    
    f(a,y)=f(a,cut_q(y))
    
follows by one actual quantifier-free PIND on y with parameters a,q. If |y|≤q no cut; otherwise its parent has length≥q and actual frozen step equals its previous value, with unconditional f≤BB discharging step guard because BB independent of y. The cuts of y and parent agree by shift arithmetic. Base case trivial. All requisite simple arithmetic/msp identities hold in actual PV. This rules out the R670 modification whenever a frozen final state was changed but its actual active prefix was left intact: R670's threshold |y|>n+k for all standard k excludes the cut (length≤q≤n), so enforcing the equality repairs the old final state. In fact the equality repairs every strictly post-cut modification with actual canonical active prefix unchanged. The original R670 n=0 constant identity is the q=0 special case. This does not yet ensure active prefix values themselves are correct.

## 2. Actual active-mask modification

Use initial elementary M from R670 *before any modification*, with Valid(c)=1, c nonstandard and Wshort(c,p)=0 for all standard p. Let A=|e+p+255|, C=(|p|+2)^2, field width b=FieldWidth606(e,p). Under actual n≤A, al≤C, R614's standard state invariants hold for the original f(a,y) at every y (including before, during and after the active complete triples): each packed field fits b, numeric bounds and actual processed count, no cap clipping. They are standard first-order truths in earlier+original parser language, hence hold in M; their earlier packing/field functions remain unmodified. Note we are not assuming those truths for a new arbitrary recursive function.

For a fitted state s, define Mask(s) by retaining slots 0,1,2,3,4,5,7 and setting slot6 (grammar OK) to 0, repacking with exact existing helpers. Equivalently subtract its actual old OK bit times 2^{6b}; no unrepresented unbounded power is needed since established bit-pack and WC bounds supply this power. Define f* on same domain:

    f*(a,y) = Mask(f(a,y))
      if e=c, p nonstandard, n nonstandard, n≤A, al≤C,
         and |y| nonstandard;
    f*(a,y) = f(a,y) otherwise.

All conjuncts except |y| depend only on the parameter block; standard/nonstandard length classification is external and invariant along any legitimate binary parent-child edge (changes by exactly one, base never modified). Unlike R670, modification begins on all external nonstandard-depth components for genuine nonstandard raw lengths, **including active prefixes**, not only beyond the freeze threshold.

I independently inspected the actual generated CnfStep606 body by flattening the Cap606 packed sum into eight coefficients. All non-slot6 coefficients reference only other CnfField slots. Slot6 coefficient is literally mul(CnfField606_6(e,p,s), independent flags); flags do not reference slot6. Executed direct assertions on the source AST; all pass. Slot dependency sets:
    0:{0}, 1:{0,1}, 2:{0,2}, 3:{0,2,3}, 4:{0,1,2,4},
    5:{0,4,5}, 6:{0,6}, 7:{7}.
This matches R614's exact newok=oldok*OR(flags). Masking does not alter any numerical fit or range invariant. Active step from an actual fitted state and from its mask produces exactly same seven other output fields and OK respectively oldok*flag and zero. All output fields remain fitted; actual repacking cap doesn't clip, so
    
    CnfStep(Mask(s),tok)=Mask(CnfStep(s,tok))

for actual original parser state s along such active edge. This is a literal identity of unchanged formed operations in the initial model. On frozen edges h simply returns z, so also commutes with Mask. Unaffected components retain their original equations; on affected ones commutation proves exact guarded recurrence and value bound. No edge crosses affected boundary. Base unchanged. Recompute the same five downstream composition-only descendants from R670; no later recursion needs changing.

For standard p nothing changed in its parser calls. For nonstandard p with shape false, Good=0 regardless. If a standard-model genuine original Good with p nonstandard and n standard were possible, actual pair shape r=2n+1+al, actual grammar requires al=max declared unary name≤n, hence |p|=2n+al+2≤3n+2 would be standard, contradiction. This implication is a standard universal fact for original formed Good, hence holds in initial M. Therefore nonstandard p with n standard were already nonGood; their actual calls remain unmodified. If n nonstandard, actual Good parser calls satisfy n≤A and al≤C (R614 pair shape extracted lengths), final WC clock has nonstandard length (|WC|=16(A²+1)+1), and f* has OK=0. Its real CnfCheck multiplies by this OK bit and rejects. Thus all nonstandard p have modified Good=0, and actual Wshort=Good*Not(Success)=0. Valid independent and retained; every standard p exclusion retained. This yields the same no-witness sentence in the defining-only model plus selected additional genuine invariants.

## 3. Surviving exact repairs and stronger failure

- Frozen-prefix equality f*(a,y)=f*(a,cut_q(y)): on modified blocks n nonstandard implies q nonstandard. For |y| nonstandard, cut depth min(|y|,q) is also nonstandard, both canonical original values equal and both masked consistently. For |y| standard the cut is y and neither masked. On all other parameter blocks neither modified, canonical equality inherited. Thus entire universal freeze-stabilization equality from §1 holds. In particular original n=0 PIND identity holds for **all** parameter blocks, not merely c,c.
- Entire length-extensionality f*(a,y)=f*(a,y') for |y|=|y'| holds: original standard truth transferred to initial M, same mask selection by length. All R614 **numeric** parser invariants remain, including exact processed count min(q,|y|), phase/range/Booleans, index/max bounds and fit. The implication "if OK=1 then valid-prefix semantics and exact fields" is preserved, since modified states have OK=0; no new false acceptance introduced. The reverse grammar-completeness implication is not preserved.
- The elementary-extension proof of R670 still applies after this modification in the initial 119-symbol language. All these universally stated actual repairs plus ∀p Wshort(c,p)=0 and the explicit failure below are preserved elementarily when adding later formed equations. External mask cut does not need to be definable or reapplied on new domains.

**Explicit new actual open PIND failure.** Choose e=p=c, ans=al=0, n=6q nonstandard with n≤A (take q=floor(A/6)). Choose raw bits consisting of q repeats of the two actual tokens 000(open clause),001(close clause). This is well-formed complete grammar, even though empty clauses make conjunction false; OK concerns grammar, not satisfiability. Its existence can be obtained in initial M by standard universal first-order truth: for every e,p and multiple6 n≤A there exists raw of width n with this repeating pattern and original parser OK=1 for every y. In standard domain construct the explicit bitword; every active token sequence opens/closes legally, frozen suffix keeps OK. No external induction over nonstandard many tokens is used to assert this of M.

For these represented parameters, let open φ(y) be actual CnfField606_6(e,p,f*(a,y))=1. Its base true; for standard-depth y original value retained and true. For nonstandard-depth y masked OK=0. On every legitimate parent/child edge standard classification agrees, so φ(parent)→φ(child) holds universally, including base. At y=c nonstandard-depth φ false. Thus this actual parameterized parser OK PIND axiom fails, despite preservation of previous n=0 PIND, freeze stability, length extensionality and numeric invariants. The shape-specific lack of grammar completeness is a new genuine obstruction; adding an authentic proof of valid-prefix⇒OK for these raw token patterns excludes this model. It is not shown that adding this one additional instance alone excludes all no-witness models.

## 4. Sufficient semantic repair and limits

A genuinely sufficient stronger condition: demand that the changed parser f* be definable (possibly with parameters) in the unchanged arithmetic reduct of the initial M, which satisfies all first-order true arithmetic and therefore induction for every old-language formula. The genuine original parser is definable by its arithmetized finite computation graph (standard PR predicate and total uniquely determined output), and this uniqueness holds internally in initial M by elementarity. If f* is also old-language definable, ordinary first-order induction in that reduct applies to the equality f*=f on the actual controlled parameter range after translating both graphs; strong induction implies halving/PIND induction. At base actual guard satisfied; if parent equal then genuine active/frozen step value fits BB by original invariants, forcing next equality by the exact guarded equations. Thus f*=f on all actual relevant arguments. If the target lower bound true standardly, original elementary M then has some failure for c, so no-witness property cannot be produced by such definable modification alone. This is a semantic repair stronger than the literal finite structural equations, not a claimed new finite PV axiom or proof of lower bound. More precise internal equivalent repair is full authentic prefix computation/grammar completeness and all actual semantic field equalities, already established as proof-theorem targets in R614 and R670 review; numerical ranges and freeze alone are inadequate.

## 5. Primary parallels and proof-provenance lesson

[Jeřábek 2006, Def2.2, Lemma4.2, Theorem4.8](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=3) gives the exact literal guard equations **plus open PIND**, uses bit recursion uniqueness by reverse induction, and establishes definitional extension including full open PIND. This is direct source reason genuine PV cannot be replaced by literal recursion alone.

Closer model-theoretic precedent: Robert Cartwright, *Recursive Programs as Definitions in First Order Logic*, SIAM J Comput 13 (1984), [§7 pp389–392](https://www.cs.rice.edu/~javaplt/411/23-spring/Readings/RecPrograms.pdf#page=17). His recursive program zero(n)=if n=0 then 0 else zero(n−1) illustrates that externally interpreted fixed points in a nonstandard model can satisfy recursion but fail expanded-language induction; definable fixed points are needed in his arithmetic-domain semantics. This is a strong conceptual parallel to frozen and active mask modifications; he treats different recursion/fixed-point programming framework with bottom, not the 119-symbol actual PV parser/no-witness family. It supports the scope distinction, not a novelty claim or a direct completeness theorem for our model.

Result: a stronger actual defining-only countermodel survives specific repairs, but the real proof-sensitive endpoint still requires a model satisfying all authentic universal theorem conclusions or a proof of all such ground rank separations. The new OK PIND witness demonstrates precisely another missing invariant, not a solution to fixed L₂. No novelty claim, no bare PV model, no machine checked complete logical proof. The exact ordinary PI218 and higher conditional E661 results are unaffected.

