# Z1678 — Fixed feasible scan, bit extensionality and clock primitive proofs for ordinary native simulation

This closes an important part of Z1670's textbook PV primitive gap at the level of explicit bounded-recursion definitions and fixed OPEN PIND proofs. We check a semantic Lean proof over an arbitrary carrier for the exact scan invariant, plus standard notation-recursive arithmetic. Not a fully assembled textbook PV derivation of entire native checker/circuit compiler. The repository's intrinsic Code proof objects were not freshly recompiled because compiled BinaryPVCompare/Mathlib dependencies are unavailable in the restored executor. No transfer of arbitrary specialized calculus theorems to textbook PV claimed.

## 1. Actual fixed first-difference definition

Use ordinary PV limited recursion on notation with explicit output bound, actual bit function (low bit of msp), conditional on nonzero, addition/length. Repository BinaryPVGrammarBits.bitCode, BinaryPVSelect.chooseT/eqBitT, BinaryPVIteration.iterCode, BinaryPVDefiningAxioms provide the same concrete formed-symbol syntax. For explicit clock y of j=|y| bits, define fd(y,x,z) with output one-based first differing index in [0,j], 0 meaning all scanned bits equal. Actual formed-code expression in repository notation:

    h := Code.compose
           (chooseT (.var 0) (.var 0)
             (chooseT (eqBitT (bitT (.var 2) (.var 1))
                                (bitT (.var 3) (.var 1)))
                      z (succ (.var 1))))
    firstDiffCode := iterCode (.compose z) h (.compose (len (.var 0)))

h receives (oldResult, previousClockLength, x, z); z inside term constructor means constant zero, not argument .var 3. iterCode is exactly notation recursion with same step both parity cases, replacing clock parent by its length. No unbounded numeric-time loop. This expression is specified using actual library definitions, not claimed freshly imported/compiled. Acc.lean independently checks standard recurrence.

Ordinary defining equations:
- fd(0,x,z)=0.
- for y≠0 let u=floor(y/2), j=|u|, r=fd(u,x,z). If r≠0 retain r; else if bit(x,j)=bit(z,j) return 0; else return j+1.

Guarded recursion equations become unconditional in each case because declared bound |y|, official bound axiom r≤|u| and length-half |y|=|u|+1 imply each proposed step fits. Base bound 0≤0. bit(x,j)=lsb(msp(x,j)), lsb notation code even output0, odd output1, Boolean range immediate. Conditional on nonzero is fixed notation code bounded by sum of alternatives (return branch b at zero, a otherwise); Boolean equality on two bits is product of both or their complements, range/equality by four cases. These are ordinary elementary defining equations, not reflection for arbitrary code.

### Fixed open PIND derivation

With x,z and arbitrary extra numeric index i as FREE parameters, take the single OPEN formula I(y;x,z,i). Write r=fd(y,x,z), pred truncated predecessor (fixed notation recursion BinaryPVSelect.predCode):

    (r=0 -> (i<|y| -> bit(x,i)=bit(z,i))) AND
    (r≠0 -> [r≤|y| AND bit(x,pred(r))≠bit(z,pred(r))
                          AND (i<pred(r) -> bit(x,i)=bit(z,i))]).

Every atom is fixed LPV equality/inequality. No quantifier inside induction formula. Base y=0: first implication vacuous (i<0 impossible), second vacuous r=0. Parent u and j=|u|, split actual defining branches:
1. Previous r≠0: unchanged; recorded mismatch and all earlier comparisons persist by IH, bound increases.
2. Previous r=0, new comparison equal: output0. For i<j+1 either i<j or i=j. First by IH at SAME arbitrary i, second actual branch guard.
3. Previous r=0, comparison different: output j+1; pred(j+1)=j, actual mismatch guard; every i<j by IH, bound exact.

Apply OPEN PIND and only THEN universally generalize i. Thus fd=0 iff all scanned bits agree (reverse using nonzero mismatch witness); otherwise fd is first actual differing bit and every earlier bit agrees. ScanModel.lean formally checks this proof over arbitrary carrier with the stated local equations and exactly this PIND instance as hypothesis, not merely standard Nat. Does not implement complete textbook PV checker. The proof uses this fixed induction, not quantified correctness or unbounded search. Acc.lean checks standard capped bound and prefix properties.

For fixed-width packed rows, first differing bit−1 divided by row width gives first differing row, all prior rows equal once bit extensionality below supplied. Avoid quotient altogether by using same notation first-hit iterator on row INDEX i with actual extracted packed-word equality as fixed open comparison; identical bound/PIND. This directly supplies Z1670 first mismatch scan for native record comparison, rank row mismatch, and packed prefix decision tests.

## 2. Prefix reconstruction and bit extensionality from base equations

Define actual second notation recursion Low(y,x), collecting first |y| low bits as value. Base 0. For nonzero y, parent u and j=|u|,

    Low(y,x)=Low(u,x)+sh(u,1)*bit(x,j).

Bound sh(y,1) (strict). This is Code.notation with both steps same (receiving r,u,x), bound receives y,x; not iterCode default step because need actual parent u for sh. Powers are feasible sh given explicit clock word, not arbitrary exponential of binary j.

Base12 actual msp parity and lsb equations give msp(x,j)=2*msp(x,j+1)+bit(x,j); sh(y,1)=2sh(u,1) for nonzero y. First follows parity disjunction and unique parity of 2a+b, bit defined lsb. Use open PIND invariant

    Low(y,x)<sh(y,1) AND
    x=Low(y,x)+sh(y,1)*msp(x,|y|).

Base Low0, sh(0,1)=1, msp(x,0)=x. Step distribute multiplication and substitute both actual identities. Strict bound preserved since bit≤1 and Low(parent)<sh(parent,1); proposed step <2sh(parent,1)=sh(y,1), so recursion guard met. No high-prefix axiom. Separate open PIND invariant fd(y,x,z)=0→Low(y,x)=Low(y,z): at step output zero implies older output zero and current bits equal; use IH and Low recurrence. Thus agreeing actual scanned bits imply equal numeric low words. Acc.lean checks standard decomposition and no-diff→prefix equality.

For entire explicit words of length≤|y| need msp(x,|y|)=0. Use fixed open PIND invariant

    |y|≤|x| -> |msp(x,|y|)|+|y|=|x|;
    |x|≤|y| -> msp(x,|y|)=0.

Base length0, msp(x,0)=x. Parent j=|u|; if j≥|x|, IH old shifted value0, parity equation/nonnegativity force next0. If j<|x|, IH yields positive old shifted length hence positive value. By same parity equation msp(x,j+1) is unique half of msp(x,j), so length-half axiom decreases length by one. If j+1=|x| length0 implies value0 (length-zero iff zero from actual length-half and length(0)=0). Else first equality preserved. Ordinary arithmetic uniqueness of half and discrete order used; no unbounded exponentiation. Consequently exact bit extensionality of bounded slices/whole words follows by fixed open PIND and actual reconstruction formula, not induction on universally quantified bit equality. This supplies Z1670's primitive row normalization and rank compare proof at mathematical ordinary-PV level.

## 3. Actual length clocks

Existing BinaryPVIteration.clockAdd/clockMul actual formed codes:

    clockAdd(a,b)=msp(sh(a,1)*sh(b,1),1);
    clockMul(a,b)=msp(sh(a,b),1).

Produce correct length, not necessarily all-ones. Direct proof from base12 and open PIND:
- sh(a,1)>0 and len(sh(a,1))=len(a)+1 by PIND a: base sh(0,1)=1; nonzero step doubles previous positive value. len(2v)=len(v)+1 for v>0 follows length-half and unique half of 2v.
- sh(a,0)=1 via sh(a,1)=sh(a,1)*sh(a,0), applying second-arg recursion to 1 (msp(1,1)=0); cancel positive factor.
- For v>0, len(sh(a,1)*v)=len(a)+len(v) by PIND a: base product v, step doubles positive product.
- PIND b gives sh(a,b)>0 and len(sh(a,b))=len(a)*len(b)+1: base sh(a,0)=1; second-arg recursion sh(a,b)=sh(a,1)*sh(a,half(b)) and product-length theorem; len(b)=len(half(b))+1.
- Apply length-half to positive products to get exact encoded length sum/product including zero-length cases. Truncate clock to smaller length by feasible right shift of length difference (arithmetic shift length identity above). Actual numeric variables only depend on representative length, so no all-ones requirement. Alternate predecessor-smash all-ones construction works too.

This supplies ordinary fixed length closure used in direct old +,* bound representative normalization, with genuine formed code and open-PIND proof schema, not unbounded power or external cut-model truth.

## 4. Exact remaining scope

The fixed feasible definitions and explicit OPEN induction invariants above give mathematical textbook-PV proofs of first-hit scan, bit extensionality and length clock normalization through ordinary primitive laws. ScanModel checks arbitrary-carrier fixed open PIND instance; Acc checks standard arithmetic and notation scan. They do not generate a full textbook PV proof file for every order/cancellation/half uniqueness lemma or import repository Code due unavailable compiled dependencies, nor compile actual full native verifier + circuit unroll to a kernel-checked textbook PV proof. Remaining interface is reduced: implement actual row slicing/decoding, rank-carry, proof of local update, and circuit unroll using these fixed primitives and verify their ordinary proof objects. Z1670 gives field-by-field mathematical source schema. The comparison/representative primitives themselves no longer require a generic unproved correctness induction or model-theoretic reflection. No claim that specialized Lean binary object calculus automatically equals all textbook proof systems.

## 5. Both truth branches

After completing ordinary-native proof interface, C1139/Z1670 D proof -> whole-window U and C1142 -> T2(PV) collapse. Standard P=NP plus T2≠PV suffices for independence. This alone does not exclude ¬D proof when P≠NP. NP≠coNP, PH noncollapse, ordinary OWF and global no-p-optimal proof system are incompatible with standard P=NP. Truth-neutral independently studied non-simulation of a fixed T2-sound proof fragment by EF may exclude D proofs on either truth branch via reflection collapse, but P≠NP case still needs separate nonproof of ¬D. No known common noncollapse premise found that supplies both directions. No new conjecture introduced.

## 6. Validation scope

Checked ScanModel.lean and Acc.lean, plus Python finite clock/scan/field controls. No fresh compiled BinaryPVCompare proof, full textbook LPV or actual native proof generator. No commit/push.

Completed fresh: nine Lean 4.26.0 theorems (none depend on sorryAx; standard propext/Classical.choice/Quot.sound only, inv_base axiom-free). Four arbitrary-carrier fixed open-PIND probes in ScanModel; five actual binary-notation/accumulator standard-semantic probes in Acc. Python: 2,000 notation scan cases, 100,377 bit invariants, 4,000 prefix decomposition checks, 2,400 exact length-clock comparisons, 500 packed first-row mismatch controls covering 4,878 rows. These do not constitute new end-to-end ordinary PV proof objects for the native checker; exact formed combinator definitions are specified but not imported/compiled against absent Mathlib dependencies.
